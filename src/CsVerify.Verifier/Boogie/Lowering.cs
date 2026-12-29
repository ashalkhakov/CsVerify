using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Pass 1: a method's control-flow graph (Roslyn's lowering of C#) to a kernel procedure. Each block is a block, its
    /// operations kernel statements; what C# means is kept in typed nodes (arithmetic in its context, conversions,
    /// array reads and lengths, functions' calls in specifications) for Checks to make obligations of. Specifications
    /// are read whole from the operations the source has, and what the graph lowers their arguments to is left out:
    /// they never run. Throws <see cref="NotTranslated"/> at anything outside the subset.
    /// <para>
    /// This file: the pass's state, its entry points (Lower, Signature's helpers) and Run, which walks the graph. The rest,
    /// by construct: Modes (how the method is encoded, decided first), Contracts, Statements, Expressions, Specs,
    /// Patterns, Data (records, structs, tuples, nullable values), Floats, Calls, Refs, Delegates, Loops, ForEach,
    /// Exceptions, Tasks, Locks, Atomics, Ownership, MemLive (Mem's views), Spans, Ifc (collection interfaces), Linq,
    /// Ef and EfTracker, Races, Causes (the library report).
    /// </para>
    /// </summary>
    internal sealed partial class Lowering
    {
        private readonly IMethodSymbol _m;
        private readonly Contract _contract;
        private readonly SyntaxNode _decl;
        private SemanticModel _model;
        private readonly Func<IMethodSymbol, bool> _isProcedure, _isFunction;
        private readonly Func<string, string> _literal;
        private readonly Func<IMethodSymbol, Contract> _contractOf;
        private readonly KProcedure _p;
        private KBlock _block;
        private int _temps;
        private bool _contractOnly;

        private Lowering(IMethodSymbol m, Contract contract, SyntaxNode decl, SemanticModel model, MethodResult result,
                         Func<IMethodSymbol, bool> isProcedure, Func<IMethodSymbol, bool> isFunction, Func<string, string> literal, Func<IMethodSymbol, Contract> contractOf)
        {
            _m = m;
            _contract = contract;
            _decl = decl;
            _model = model;
            _isProcedure = isProcedure;
            _isFunction = isFunction;
            _literal = literal;
            _contractOf = contractOf;
            _p = new KProcedure
            {
                Method = PerConstruction(m) ? m : m.OriginalDefinition,
                Contract = contract,
                Result = result,
                Name = Name(m),
                Params = m.Parameters.ToList(),
                Ghost = SpecSymbols.IsGhostFunction(m) || contract.IsLemma,
                HasThis = !StaticContext(m) && !(IsCollection(m.ContainingType) && m.MethodKind == MethodKind.Constructor) && !MakesLibraryObject(m) && !(IsStruct(m.ContainingType) && m.MethodKind == MethodKind.Constructor),
                IsCtor = m.MethodKind == MethodKind.Constructor && !IsCollection(m.ContainingType) && !MakesLibraryObject(m) && !IsStruct(m.ContainingType),
                StructThis = m.MethodKind == MethodKind.Constructor && !m.IsStatic && IsStruct(m.ContainingType) || WritesStructThis(m),
                StructRefThis = WritesStructThis(m),
                ListCtor = m.MethodKind == MethodKind.Constructor && IsCollection(m.ContainingType) || MakesLibraryObject(m),
                ThisIsView = !m.IsStatic && SpecSymbols.IsOwned(m.ContainingType) && (m.MethodKind == MethodKind.Constructor || !contract.IsPure),
            };
            _p.TypeInputs.AddRange(TypeInputs(m, contract));
            // (nor names a method of its object without calling it: a delegate of it keeps this)
            _p.OwnTillHanded = _p.IsCtor && m.ContainingType.BaseType?.SpecialType == SpecialType.System_Object && model != null &&
                               decl is ConstructorDeclarationSyntax { Initializer: null } own &&
                               !own.DescendantNodes().Any(n => n is AnonymousFunctionExpressionSyntax || n is LocalFunctionStatementSyntax ||
                                   n is SimpleNameSyntax name && !(name.Parent is InvocationExpressionSyntax called && called.Expression == name) &&
                                   !(name.Parent is MemberAccessExpressionSyntax of && of.Name == name && of.Parent is InvocationExpressionSyntax) &&
                                   model.GetSymbolInfo(name).Symbol is IMethodSymbol { IsStatic: false });
            // (a constructor knows its object's fields are their defaults: their maps are declared)
            if (_p.IsCtor)
            {
                foreach (var f in InstanceFields(m.ContainingType))
                {
                    _p.AddField(f);
                }
            }
            // (of its contract; Run decides again with its body)
            DecideModes(null);
        }

        public static KProcedure Lower(IMethodSymbol m, Contract contract, SyntaxNode decl, SemanticModel model, MethodResult result,
                                       Func<IMethodSymbol, bool> isProcedure, Func<IMethodSymbol, bool> isFunction, Func<string, string> literal = null, Func<IMethodSymbol, Contract> contractOf = null,
                                       bool contractOnly = false, ControlFlowGraph graph = null, IReadOnlyCollection<int> stepped = null)
        {
            AssumedAt.Of = result;
            return new Lowering(m, contract, decl, model, result, isProcedure, isFunction, literal, contractOf)
            {
                _contractOnly = contractOnly,
                _graph = graph,
                _stepped = stepped ?? new int[0],
            }.Run();
        }

        /// <summary>A lambda's or a local function's flow graph (its enclosing method's gives it).</summary>
        private ControlFlowGraph _graph;

        /// <summary>
        /// The enclosing methods' parameters a lambda or a local function captures: locals of it, of any value (it may
        /// run at any time).
        /// </summary>
        private readonly HashSet<IParameterSymbol> _capturedParams = new HashSet<IParameterSymbol>(SymbolEqualityComparer.Default);

        /// <summary>
        /// A library member (not a collection's) whose stub contract the library gives, which writes nothing and runs
        /// none of the program's code (no Spec.Modifies, nothing CsVerify's effects analysis says it may write): a
        /// procedure of its contract, which its calls call. Of the subset's types, not generic.
        /// </summary>
        /// <summary>
        /// The values of what a local function captures, as they are where it's called: this method's variables, or
        /// what this lambda or local function captures in turn.
        /// </summary>
        private List<KExpr> LocalFunctionCaptures(IMethodSymbol lf)
        {
            var sig = Signature(lf, _contractOf(lf), _isFunction, _literal, _contractOf);
            var values = new List<KExpr>();
            foreach (var sym in sig.CapturedSymbols)
            {
                bool own = SymbolEqualityComparer.Default.Equals(sym.ContainingSymbol, _m);
                // (a shared variable's: its cell)
                if (Shared(sym) != Closures.Sharing.None && (own || _captures.Contains(sym)))
                {
                    values.Add(new KVar(_p.Cells[Declare(sym, Closures.TypeOf(sym))].cell));
                    continue;
                }
                if (!own && !_capturedIn.ContainsKey(sym))
                {
                    throw new NotTranslated("a call of a local function that captures what this doesn't");
                }
                if (sym is IParameterSymbol p)
                {
                    values.Add(new KVar(_assigned.TryGetValue(p, out var pv) ? pv : Local(p)));
                }
                else
                {
                    values.Add(new KVar(Declare(sym, ((ILocalSymbol)sym).Type)));
                }
            }
            return values;
        }

        /// <summary>
        /// A lambda's or a local function's captured variables, of the methods it is in: inputs of its procedure (its
        /// contract may name them), each some value of its type (it may run at any time).
        /// </summary>
        private void Captures(ControlFlowGraph cfg)
        {
            var decl = _decl ?? _m.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax();
            var model = decl == null ? _model : ModelAt(decl);
            var ops = cfg.Blocks.SelectMany(b => b.Operations.Concat(b.BranchValue == null ? new IOperation[0] : new[] { b.BranchValue })).SelectMany(o => o.DescendantsAndSelf()).ToList();
            // (and what its contract names)
            var named = _contract.Requires.Concat(_contract.Ensures.Select(e => e.Expr)).Concat(new[] { _contract.Reads, _contract.Modifies })
                // (and the lambdas of the stages before it, which say what its element is: SourceFacts)
                .Concat(StagesBefore().Select(x => x.lambda)).Where(x => x != null).SelectMany(x => x.DescendantsAndSelf());
            var syms = ops.Concat(named).Select(o => o is IParameterReferenceOperation pr ? (ISymbol)pr.Parameter : o is ILocalReferenceOperation lr ? lr.Local : null)
                .Where(x => x != null && Encloses(x.ContainingSymbol)).Distinct(SymbolEqualityComparer.Default).ToList();
            foreach (var sym in syms)
            {
                var type = sym is IParameterSymbol ps ? ps.Type : ((ILocalSymbol)sym).Type;
                if (!InSubset(type) || sym is ILocalSymbol { RefKind: not RefKind.None } || sym is IParameterSymbol { RefKind: not RefKind.None })
                {
                    continue;
                }
                if (Shared(sym) != Closures.Sharing.None)
                {
                    var variable = Declare(sym, type);
                    var cell = _p.Cells[variable].cell;
                    _p.Locals.RemoveAll(l => l.Name == cell);
                    _p.AddCaptured((cell, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Object), true));
                    _p.AddCapturedSymbol(sym);
                    _captures.Add(sym);
                    if (sym is IParameterSymbol shared)
                    {
                        _capturedParams.Add(shared);
                        _assigned[shared] = variable;
                    }
                    continue;
                }
                var input = Local(sym) + "$c";
                _capturedIn[sym] = input;
                if (sym is IParameterSymbol cp)
                {
                    _capturedParams.Add(cp);
                }
                // (one with one value all along, a foreach's or one assigned only where it's declared, that the
                // compiler's flow analysis has as not null: not null)
                bool notNull = sym is ILocalSymbol && IsNullable(type) && model != null && NeverWritten(sym) &&
                               ops.OfType<ILocalReferenceOperation>().Any(r => SymbolEqualityComparer.Default.Equals(r.Local, sym) && r.Syntax.SyntaxTree == model.SyntaxTree &&
                                                                              model.GetTypeInfo(r.Syntax).Nullability.FlowState == NullableFlowState.NotNull);
                _p.AddCaptured((input, type, notNull));
                _p.AddCapturedSymbol(sym);
            }
        }

        private bool Encloses(ISymbol owner)
        {
            for (var up = _m.ContainingSymbol; up != null; up = up.ContainingSymbol)
            {
                if (SymbolEqualityComparer.Default.Equals(up, owner))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>The captured variables: each one's input.</summary>
        private readonly Dictionary<ISymbol, string> _capturedIn = new Dictionary<ISymbol, string>(SymbolEqualityComparer.Default);

        private KExpr CapturedInSpec(ISymbol s) => new KVar(_capturedIn[s]);

        private KProcedure Run()
        {
            if (IsNested(_m) && _graph != null)
            {
                Captures(_graph);
            }
            RefuseStaticDispatch();
            RefuseUnsaid();
            // (a data type's member: this is one of its cases, which the program declares)
            if (_p.HasThis && IsData(_m.ContainingType))
            {
                Data(_m.ContainingType);
            }
            if (SpecSymbols.IsPredicate(_m))
            {
                return Predicate();
            }
            // (a data type's constructor that does nothing, or only stores its parameters: a procedure of no statements, and no object)
            if (BoogieTranslator.DataConstructor(_m))
            {
                _p.AddBlock(KBlock.Of("b0", 0, jump: KReturn.Of(_decl)));
                return _p;
            }
            // (an [Owned] class's objects change through their views, not by Spec.Modifies: CSV1017)
            if (_contract.Modifies != null && SpecSymbols.IsOwned(_m.ContainingType))
            {
                _ownedModifies = true;
            }
            Framed(_contract);
            ContractOf(this, _contract);
            LibraryCalls();
            if (KernelTypes.Trees && !_m.IsStatic && SpecSymbols.IsOwned(_m.ContainingType) && _contract.Reads == null && (_contract.IsPure || _isFunction(_m)))
            {
                _p.TreeReads = true;
            }
            // (an abstract member: its contract alone)
            if (_m.IsAbstract || _m.MethodKind == MethodKind.DelegateInvoke)
            {
                _p.Abstract = true;
                // (a library's, whose stub has a frame, Stream.Read's: it writes what the effects analysis says, within it)
                _p.Opaque = (_contract.Modifies != null || _contract.Header != null) && LibraryStub(_m);
                return _p;
            }
            // (a body that doesn't translate: its contract alone, which its callers call)
            if (_contractOnly)
            {
                _p.Abstract = true;
                _p.Opaque = true;
                return _p;
            }
            // (a collection's member: its stub's contract alone; what it may change is its own collection's models, and $Alloc where it makes
            // a new object: a constructor, or a stub whose result is fresh)
            if (IsCollection(_m.ContainingType))
            {
                if (!_contract.IsStub)
                {
                    throw new NotTranslated("a collection's member without a stub contract: " + _m.Name);
                }
                _p.Abstract = true;
                foreach (var model in ModelsOf((INamedTypeSymbol)_m.ContainingType))
                {
                    _p.Models[model.Name] = model;
                    if (_contract.Modifies != null)
                    {
                        _p.AddModifies(model.Name);
                        // (a constructor's own collection is new: no collection a caller had is written)
                        if (!_p.ListCtor)
                        {
                            _p.AddAnyWrite(model.Name);
                        }
                    }
                }
                if (_p.ListCtor || _contract.StubFreshResult)
                {
                    _p.AddModifies("$Alloc");
                    _p.AddAnyWrite("$Alloc");
                }
                return _p;
            }
            // (a library object's constructor, by its stub: its contract alone. What it says of models is of the new object,
            // or of one there already, which it changes only where its Spec.Modifies says so)
            if (_p.ListCtor && LibraryStub(_m))
            {
                _p.Abstract = true;
                _p.Opaque = _contract.Modifies != null || _contract.Header != null;
                foreach (var model in _p.Models.Values.Where(x => x.Kind == MapKind.Model && !IsLibraryState(x.Name)).ToList())
                {
                    _p.AddModifies(model.Name);
                }
                if (!_m.ContainingType.IsValueType)
                {
                    _p.AddModifies("$Alloc");
                    _p.AddAnyWrite("$Alloc");
                }
                return _p;
            }
            // (a library member's stub: its contract alone)
            // (what it may change is what CsVerify's effects analysis says: the arrays it's handed, anything where it runs the
            // program's code, its delegates; as a body not translated is framed, Opaque)
            if (_decl == null && LibraryStub(_m))
            {
                _p.Abstract = true;
                _p.Opaque = true;
                return _p;
            }
            EfNotYet();
            // (an iterator's postconditions would be of the enumerable, made before its body runs)
            if (_m.IsIterator && _contract.Ensures.Count > 0)
            {
                throw new NotTranslated("an iterator's postcondition");
            }
            if (_decl is TypeDeclarationSyntax type)
            {
                return InitializersAlone(type);
            }
            var cfg = _graph ?? OperationAt(_decl) switch
            {
                IMethodBodyOperation body => ControlFlowGraph.Create(body),
                IConstructorBodyOperation body => ControlFlowGraph.Create(body),
                // (an accessor, an expression-bodied property's getter)
                IBlockOperation block => ControlFlowGraph.Create(block),
                _ => throw new NotTranslated("no body"),
            };
            DecideModes(cfg);
            // (foreach over an array or a string: a loop over an index, its enumerator's try/finally gone)
            ForEachLoops(cfg);
            // (try and catch: each catch of an exception type the kernel has, with its filter or not; finally)
            foreach (var r in cfg.Root.NestedRegions.SelectMany(AllRegions).Concat(cfg.Root.NestedRegions))
            {
                if (_erased.Contains(r) || _erased.Contains(r.EnclosingRegion))
                {
                    continue;
                }
                else if (!(r.Kind is ControlFlowRegionKind.LocalLifetime or ControlFlowRegionKind.TryAndCatch or ControlFlowRegionKind.Try or ControlFlowRegionKind.TryAndFinally or ControlFlowRegionKind.Finally or ControlFlowRegionKind.Filter ||
                      r.Kind is ControlFlowRegionKind.Catch or ControlFlowRegionKind.FilterAndHandler && (r.ExceptionType == null || IsException(r.ExceptionType))))
                {
                    throw new NotTranslated(r.Kind == ControlFlowRegionKind.Catch ? "a catch of " + r.ExceptionType : r.Kind.ToString());
                }
            }
            _cfg = cfg;
            // (a capture written on more than one path, a ?? b, c ? a : b: a variable, and no name for what one path gave it)
            ReadCaptures(cfg);
            if (SpecSymbols.IsOpaque(_m) && !_isFunction(_m))
            {
                throw new NotTranslated("[Opaque] on other than a [Pure] or [GhostFunction] function");
            }
            // (a function's definition is its body: not one an override may answer, which is of its contract alone)
            bool ofContractAlone = false;
            if (_isFunction(_m) && _contract.PureBody != null && !Engine.IsOverridable(_m))
            {
                // (an expression no specification reads, a query's say: the function is of its contract alone, as its
                // callers have it (Signature), and its body is verified as the code it is)
                try
                {
                    DefinedBy(Spec(_contract.PureBody, null));
                }
                catch (NotTranslated) when (!SpecSymbols.IsPredicate(_m))
                {
                    ofContractAlone = true;
                }
            }
            else if (_isFunction(_m) && _contract.PureStatements != null && !Engine.IsOverridable(_m))
            {
                DefinedBy(PureStatements(_contract.PureStatements, 0));
            }
            var heads = LoopHeads(cfg);
            foreach (var h in heads)
            {
                var hb = cfg.Blocks[h];
                var loop = (hb.BranchValue?.Syntax ?? hb.Operations.FirstOrDefault()?.Syntax)?.AncestorsAndSelf()
                    .FirstOrDefault(n => n is ForStatementSyntax || n is WhileStatementSyntax || n is DoStatementSyntax || n is CommonForEachStatementSyntax);
                if (loop != null)
                {
                    _p.LoopSyntax[h] = loop;
                }
            }
            // (a parameter the body assigns is a local of it, which starts as the parameter: Boogie's parameters are
            // constants; the contract was read of the parameter already, and a postcondition is checked of the local)
            foreach (var ap in AssignedParameters())
            {
                if (IsPrimaryParameter(ap) && !_p.IsCtor)
                {
                    throw new NotTranslated($"'{ap.Name}', a primary constructor's parameter assigned after construction");
                }
                var v = _assigned[ap] = Declare(ap, ap.Type);
                if (!_capturedParams.Contains(ap))
                {
                    _p.AssignedParams[Local(ap)] = v;
                }
            }
            // (what it captures: a variable of it, which starts as what came in)
            foreach (var (sym, input) in _capturedIn)
            {
                if (sym is IParameterSymbol cp)
                {
                    _assigned[cp] = Declare(input + "$v", cp.Type, cp);
                }
                else
                {
                    Declare(sym, ((ILocalSymbol)sym).Type);
                }
            }
            ReadLoopSpecs(cfg, heads);
            LoopFacts(heads);
            ForEachInvariants();
            TrackedForEachFacts();
            BuiltListFacts();
            if (_p.IsCtor)
            {
                BuiltLoopFacts(heads);
            }
            if (_p.IsCtor || _m.MethodKind == MethodKind.StaticConstructor)
            {
                Initializers();
            }
            // (a view that comes in says what its cells hold)
            else if (_m.Parameters.Any(x => IsMemView(x.Type) && x.RefKind != RefKind.Out))
            {
                _block = KBlock.Of("mem", -1, jump: new KGoto("b0"));
                _p.AddBlock(_block);
                foreach (var x in _m.Parameters.Where(x => IsMemView(x.Type) && x.RefKind != RefKind.Out))
                {
                    Emit(KAssume.Of(MemTie(new KVar(Local(x)), x.Type), Why.Contract));
                }
            }
            foreach (var b in cfg.Blocks)
            {
                _block = KBlock.Of(KBlock.Start(b.Ordinal), b.Ordinal);
                _p.AddBlock(_block);
                _cfgBlock = b;
                NewCells(b);
                if (b.Ordinal == 0)
                {
                    foreach (var (param, local) in _assigned.Where(a => !_captures.Contains(a.Key)))
                    {
                        Emit(KAssign.Of(local, new KVar(_capturedIn.TryGetValue(param, out var cin) ? cin : Local(param))));
                    }
                    foreach (var (sym, input) in _capturedIn.Where(x => x.Key is ILocalSymbol))
                    {
                        Emit(KAssign.Of(Local(sym), new KVar(input)));
                    }
                    if (_unshared != null)
                    {
                        Emit(KAssign.Of(_unshared, MapLambda("r$", "Ref", KLit.False)));
                    }
                    TrackerEntry();
                    TrackedListEntry();
                    MemLiveEntry();
                    SourceFacts();
                    // (a struct's constructor: its value begins as the default)
                    if (_p.StructThis && !_p.StructRefThis)
                    {
                        Emit(KAssign.Of("this", StructDefault(_m.ContainingType)));
                    }
                    // (an iterator's body runs at the first MoveNext, after the call: the state may have changed since; what
                    // the call gave, the enumerable C# makes, isn't null)
                    if (_m.IsIterator)
                    {
                        CallersRun();
                        Emit(KHavoc.Of("result"));
                        Emit(KAssume.Of(NotNull(new KVar("result")), Why.Made));
                    }
                    // (an [Atomic] field's step: a step after a step is a step, so what other threads do between two reads is one; CSV1030)
                    if (KernelTypes.SteppedBy?.Invoke(_m)?.FirstOrDefault() is IFieldSymbol stepped && _m.IsStatic && _m.Parameters.Length == 2 && _isFunction(_m))
                    {
                        var ft = stepped.Type;
                        KExpr body = Implies(AndAlso(SelfCall("q$a", "q$b"), SelfCall("q$b", "q$c")), SelfCall("q$a", "q$c"));
                        foreach (var v in new[] { "q$c", "q$b", "q$a" })
                        {
                            body = KQuant.ForAll(v, TypeOf(ft), Implies(InRangeOf(v, ft), body));
                        }
                        Emit(KCheck.Of(
                            body,
                            "CSV1030",
                            _decl,
                            notAssumedAfter: true,
                            message: $"step '{_m.Name}' of [Atomic] '{stepped.Name}' might not be transitive: two steps of other threads in a row must make one"));
                    }
                    if (_ownedModifies)
                    {
                        Emit(KCheck.Of(
                            KLit.False,
                            "CSV1017",
                            _decl,
                            notAssumedAfter: true,
                            message: $"{_m.ContainingType.Name} is [Owned]: its objects are changed through their views, not by Spec.Modifies"));
                    }
                    foreach (var own in Unreached())
                    {
                        Emit(KAssign.Of(own, KLit.Null));
                    }
                }
                // (the delegates it takes to be steady are: its callers prove it)
                if (b.Ordinal == 0)
                {
                    foreach (var sp in SteadyParams(_m).Where(x => IsFunc(x.Type)))
                    {
                        _p.AddDelegateKey(FuncKey(sp.Type));
                        Emit(KAssume.Of(new KOp("$steady", new KVar(Local(_m.Parameters[sp.Ordinal]))), Why.Contract));
                    }
                }
                if (b.Ordinal == 0)
                {
                    EnclosingFacts();
                }
                if (b.Kind == BasicBlockKind.Exit)
                {
                    _block.Jump = new KStop();
                    continue;
                }
                // (an erased finally: nothing goes there)
                if (b.EnclosingRegion.Kind == ControlFlowRegionKind.Finally && _erased.Contains(b.EnclosingRegion.EnclosingRegion))
                {
                    _block.Jump = new KStop();
                    continue;
                }
                // (at a loop's head, every atomic field went by steps since entry)
                if (heads.Contains(b.Ordinal) && _p.Fields.Any(Atomics.IsAtomic))
                {
                    Emit(new KAtomicSteps());
                }
                // (a proof's loop must be shown to end: CSV1011 without Spec.Decreases)
                if (heads.Contains(b.Ordinal) && (_p.Ghost || _contract.IsPure || _contract.IsLemma) && !_p.Measures.ContainsKey(b.Ordinal) && !_forEachAt.ContainsKey(b.Ordinal))
                {
                    Emit(KCheck.Of(
                        KLit.False,
                        "CSV1011",
                        _p.LoopSyntax.TryGetValue(b.Ordinal, out var ls0) ? ls0 : b.Operations.FirstOrDefault()?.Syntax ?? b.BranchValue?.Syntax ?? _decl,
                        notAssumedAfter: true,
                        message: "a loop in a lemma or [Pure] function needs Spec.Decreases"));
                }
                foreach (var op in b.Operations)
                {
                    // (a tracked database query's facts, guarded where it is read: Lowering.Ef's _known, for its statement)
                    _known = null;
                    ReadsOnlySet(op);
                    Statement(op);
                    AllStarted(op);
                    SetBy(op);
                    // (while a task it started runs alongside, what the method doesn't hold is forgotten from each statement to the next)
                    if (AllTasks().Any() && !InSpec(op.Syntax))
                    {
                        Alongside();
                    }
                }
                ReadsOnlySet(b.BranchValue);
                Branch(b);
                AllStarted(b.BranchValue);
            }
            // (the confined locals, for the loops' frames: none once code of its own was started, which may reach anything)
            if (!_opaque)
            {
                _p.Confined = Unreached().ToList();
                _p.LoopCopies = LoopCopies().ToList();
            }
            if (_exitUsed)
            {
                _p.AddBlock(new KBlock
                {
                    Label = "x$exit",
                    Ordinal = cfg.Blocks.Length,
                    Stmts = { new KThrowExit() },
                    Jump = new KStop(),
                });
            }
            FilterEnds();
            FinallyEnds();
            Loops(cfg, heads);
            NewCellsOnEntry();
            SharedAtHeads();
            NoNullsAtHeads();
            VersionsAtHeads();
            // (a loop fact's value on the loop's entry, taken on each way in)
            foreach (var (h, var, value) in _entryValues)
            {
                AtLoopEntry(h, var, value);
            }
            // (no task started in a loop is running at the method's entry)
            // (each loop it's started in: the one of the last round was awaited on every way back, so at the head none is running)
            foreach (var (aw, block, awAt, awName) in _startedIn.Where(t => _p.LoopBodies.Values.Any(l => l.Contains(t.block))))
            {
                _p.Blocks[0].InsertStmt(0, KAssign.Of(aw, KLit.True));
                foreach (var (h, body) in _p.LoopBodies.Where(l => l.Value.Contains(block)))
                {
                    _p.Blocks.FirstOrDefault(x => x.Label == KBlock.Start(h))?.Stmts.Insert(0, KAssume.Of(new KVar(aw), Why.Proved));
                    foreach (var back in _p.Blocks.Where(x => body.Contains(x.Ordinal) && x.Jump is KGoto g && g.Targets.Contains(KBlock.Start(h))))
                    {
                        back.AddStmt(KCheck.Of(
                            new KVar(aw),
                            "CSV1026",
                            awAt,
                            notAssumedAfter: true,
                            message: $"the task of '{awName}' might not be awaited on every path: a failure in it would be lost"));
                    }
                }
            }
            ValidAtReturn();
            NoRecordUnread();
            LoopCauses();
            // (a function is of the memory it takes: where it reads a collection through an interface or a state
            // function, whose value is of whatever is behind it, that must be the whole state)
            bool readsState = ofContractAlone && _p.UsesState || _p.FunctionBody != null && OfWholeState(_p.FunctionBody);
            readsState |= _isFunction(_m) && _m.DeclaringSyntaxReferences.Length > 0 && _p.Requires.Concat(_p.Ensures).Any(s => OfWholeState(s.Expr));
            if (readsState && KernelTypes.WholeStateFunction?.Invoke(_m) != true)
            {
                throw new NotTranslated("a [Pure] member that reads through an interface, a value of the whole state, which this function doesn't take");
            }
            return _p;
        }

        private KExpr InRangeOf(string x, ITypeSymbol ft) => IsIntegral(ft) ? InRange(new KVar(x), ft) : KLit.True;

        private KExpr SelfCall(string x, string y) => new KFnCall
        {
            Callee = _m.OriginalDefinition,
            Args = new KExpr[] { new KVar(x), new KVar(y) },
            At = _decl,
        };

        /// <summary>
        /// A Spec statement's argument as written: the control-flow graph lowers &amp;&amp; and ?: in it into blocks, but a
        /// specification is one formula.
        /// </summary>
        private IOperation SpecArgument(IInvocationOperation inv) =>
            (OperationAt(inv.Syntax) as IInvocationOperation)?.Arguments[0].Value ?? throw new NotTranslated("a specification without its operation");

        private static IInvocationOperation SpecCall(IOperation op, string name) =>
            (op is IExpressionStatementOperation es ? es.Operation : op) is IInvocationOperation inv &&
            SpecSymbols.IsSpecClass(inv.TargetMethod.ContainingType) && inv.TargetMethod.Name == name ? inv : null;

        /// <summary>
        /// Is this syntax inside a Spec statement's argument? What the graph lowers it to is left out (a specification
        /// argument never runs), and each branch of it is a choice of either way, which meet again at the Spec call.
        /// </summary>
        private bool InSpec(SyntaxNode at) =>
            at != null && at.AncestorsAndSelf().OfType<ArgumentSyntax>().Any(arg => arg.Parent?.Parent is InvocationExpressionSyntax call &&
                SymbolAt(call).Symbol is IMethodSymbol m && SpecSymbols.IsSpecClass(m.ContainingType));

        /// <summary>
        /// The semantic model of a node's tree. A method's own syntax is in its model's tree; a contract class's, a
        /// field's initializer's and a callee's may be in another, of this compilation or of a referenced project's,
        /// and a model answers only for its own tree. (Syntax of no tree of the program, parsed here to be bound
        /// speculatively, is asked of the model it was bound with, not of this.)
        /// </summary>
        private SemanticModel ModelAt(SyntaxNode at)
        {
            if (_model != null && at.SyntaxTree == _model.SyntaxTree)
            {
                return _model;
            }
            var program = KernelTypes.Compilation ?? _model?.Compilation;
            return program != null && program.HoldsTree(at.SyntaxTree) ? KernelTypes.TreeModel?.Invoke(at.SyntaxTree) ?? program.ModelOf(at.SyntaxTree) : _model;
        }

        private IOperation OperationAt(SyntaxNode at) => ModelAt(at).GetOperation(at);

        private SymbolInfo SymbolAt(SyntaxNode at) => ModelAt(at).GetSymbolInfo(at);

        private TypeInfo TypeAt(SyntaxNode at) => ModelAt(at).GetTypeInfo(at);

        private ISymbol DeclaredAt(SyntaxNode at) => ModelAt(at).GetDeclaredSymbol(at);

        /// <summary>The method a call in the source calls, by its symbol; null where it calls none (nameof).</summary>
        internal static IMethodSymbol Called(InvocationExpressionSyntax call) =>
            KernelTypes.Compilation != null && KernelTypes.Compilation.HoldsTree(call.SyntaxTree)
                ? KernelTypes.Compilation.ModelOf(call.SyntaxTree).GetSymbolInfo(call).Symbol as IMethodSymbol : null;

        /// <summary>A call of a member of Spec: of one of these, where any are named.</summary>
        internal static bool IsSpecCall(InvocationExpressionSyntax call, params string[] members) =>
            Called(call) is IMethodSymbol m && SpecSymbols.IsSpecClass(m.ContainingType) && (members.Length == 0 || members.Contains(m.Name));

        /// <summary>Is the node within a call of Spec.Assert or Spec.Assume?</summary>
        private static bool InAssertion(SyntaxNode at) => at.Ancestors().OfType<InvocationExpressionSyntax>().Any(i => IsSpecCall(i, "Assert", "Assume"));

        /// <summary>nameof(x), which calls nothing.</summary>
        private static bool IsNameOf(InvocationExpressionSyntax call) =>
            KernelTypes.Compilation != null && KernelTypes.Compilation.HoldsTree(call.SyntaxTree) &&
            KernelTypes.Compilation.ModelOf(call.SyntaxTree).GetOperation(call) is Microsoft.CodeAnalysis.Operations.INameOfOperation;

        private static bool IsWhenAll(InvocationExpressionSyntax call) =>
            Called(call) is IMethodSymbol { Name: "WhenAll" } m && m.ContainingType?.ToDisplayString() == "System.Threading.Tasks.Task";

        // ------------------------------------------------------------------ statements

        private void Emit(KStmt s)
        {
            var at = s switch { KCall c => c.At, KInvoke iv => iv.At, KHavocAll h => h.At, _ => null };
            if (s is KCall or KInvoke or KHavocAll or KAwait &&
                _forEachAt.Values.Where(f => s is KCall { Callee: { } callee, Receiver: var on } && ChangesNone(callee, on, f) || OutOfReach(f, at)).ToList() is { Count: > 0 } around)
            {
                KeepingVersions(around, () => EmitOne(s));
                return;
            }
            EmitOne(s);
        }

        private void EmitOne(KStmt s)
        {
            // (under a comprehension's bound index, Lowering.Linq's _lift: only what is said of every such index)
            if (_lift.Count > 0 && !(s is KHavoc or KSpecStmt or KCheck))
            {
                throw new NotTranslated("LINQ: a statement of each element of a comprehension");
            }
            if (s is KCall call)
            {
                OtherCollections(call);
            }
            // (code that isn't known can't reach what only this method has, as other code can't at an await)
            var own = s is KHavocAll { Callers: false } or KInvoke && !_opaque ? Unreached().ToList() : new List<string>();
            int keep = own.Count > 0 ? _keeps++ : 0;
            if (own.Count > 0)
            {
                _block.AddStmt(new KKeep { Id = keep, Keep = own });
            }
            var known = _p.Cells.Count > 0 && RunsOtherCode(s) ? StillKnown().Select(c => (c.variable, c.same, was: Kept(c.variable, c.type))).ToList() : null;
            if (s is KHavocAll { Callers: false } or KInvoke)
            {
                KeepsValid(() => _block.AddStmt(s), s is KHavocAll h ? h.At : ((KInvoke)s).At);
            }
            else
            {
                _block.AddStmt(s);
            }
            Track(s);
            if (own.Count > 0)
            {
                _block.AddStmt(new KKeep { Id = keep, Keep = own, After = true });
            }
            foreach (var (variable, same, was) in known ?? Enumerable.Empty<(string, bool, KVar)>().ToList())
            {
                _block.AddStmt(KAssume.Of(Still(variable, was, same), Why.Unchanged));
            }
            // (code that isn't known, called from here, may throw; an iterator's caller isn't)
            if (s is KHavocAll { Callers: false })
            {
                MayThrow();
            }
        }

        private string Declare(string name, ITypeSymbol type, ISymbol of = null)
        {
            if (!_p.Locals.Any(l => l.Name == name))
            {
                _p.AddLocal(new KLocal
                {
                    Name = name,
                    Type = type,
                    Symbol = of,
                });
            }
            return name;
        }

        /// <summary>A variable of the program's.</summary>
        private string Declare(ISymbol variable, ITypeSymbol type)
        {
            var name = variable is IParameterSymbol p ? AssignedName(p) : Local(variable);
            if (Shared(variable) != Closures.Sharing.None && !_p.Cells.ContainsKey(name))
            {
                if (!InSubset(type) || IsView(type) || IsShare(type) || IsPackage(type) || IsMemView(type))
                {
                    throw new NotTranslated("a lambda that shares a variable of " + type);
                }
                _p.Cells[name] = (variable, name + "$cell");
                _p.Models[CellMap(variable).Name] = CellMap(variable);
                Declare(name + "$cell", KernelTypes.Compilation.GetSpecialType(SpecialType.System_Object));
            }
            // (what it holds is valid, as every data value is)
            if (HasInvariants(type))
            {
                Valid(new KVar(name), type);
            }
            return Declare(name, type, variable);
        }

        /// <summary>The variable a parameter the body writes is in: the same in the method and in what captures it, where they share it.</summary>
        private string AssignedName(IParameterSymbol p) => Local(p) + "$v" + (Shared(p) == Closures.Sharing.None ? "" : Closures.Position(p));

        private readonly Dictionary<ISymbol, Closures.Sharing> _shared = new Dictionary<ISymbol, Closures.Sharing>(SymbolEqualityComparer.Default);

        private Closures.Sharing Shared(ISymbol variable) => _shared.TryGetValue(variable, out var s) ? s : _shared[variable] = Closures.Of(variable);

        private KVar Kept(string variable, ITypeSymbol type)
        {
            var t = Declare("t$" + _temps++, type);
            _block.AddStmt(KAssign.Of(t, new KVar(variable)));
            Track(KAssign.Of(t, new KVar(variable)));
            return new KVar(t);
        }

        /// <summary>A cell for each shared variable of the scopes this block enters (and, at the method's entry, its parameters).</summary>
        private void NewCells(BasicBlock b)
        {
            void New(ISymbol variable, ITypeSymbol type) => Emit(KNewCollection.Of(_p.Cells[Declare(variable, type)].cell));
            if (b.Ordinal == 0)
            {
                foreach (var p in _assigned.Keys.Where(p => Shared(p) != Closures.Sharing.None && !_capturedParams.Contains(p)).ToList())
                {
                    New(p, p.Type);
                }
            }
            for (var r = b.EnclosingRegion; r != null && r.FirstBlockOrdinal == b.Ordinal; r = r.EnclosingRegion)
            {
                foreach (var l in r.Locals.Where(l => Shared(l) != Closures.Sharing.None && InSubset(l.Type)))
                {
                    // (a first block jumped to from within the scope, a loop's head: made on each way into the scope instead)
                    if (b.Predecessors.Any(p => p.Source.Ordinal >= r.FirstBlockOrdinal && p.Source.Ordinal <= r.LastBlockOrdinal))
                    {
                        _madeOnEntry.Add((r, _p.Cells[Declare(l, l.Type)].cell));
                        continue;
                    }
                    New(l, l.Type);
                }
            }
        }

        private readonly List<(ControlFlowRegion scope, string cell)> _madeOnEntry = new List<(ControlFlowRegion, string)>();

        private void NewCellsOnEntry()
        {
            foreach (var (r, cell) in _madeOnEntry)
            {
                foreach (var into in _p.Blocks.Where(x => (x.Ordinal < r.FirstBlockOrdinal || x.Ordinal > r.LastBlockOrdinal) && x.Jump is KGoto g && g.Targets.Contains(KBlock.Start(r.FirstBlockOrdinal))))
                {
                    into.AddStmt(KNewCollection.Of(cell));
                }
            }
        }

        /// <summary>
        /// What still holds of the shared variables after other code ran, given what each was before: one only its own
        /// method writes is as it was, for that method (another activation's is another cell); one of a type that isn't
        /// nullable isn't null, as each write of it is checked, unless it had no value yet.
        /// </summary>
        private IEnumerable<(string variable, ITypeSymbol type, bool same)> StillKnown() =>
            _p.Cells.Select(c => (c.Key, Closures.TypeOf(c.Value.variable), Shared(c.Value.variable) == Closures.Sharing.OwnersWrites && !_captures.Contains(c.Value.variable)))
                .Where(c => c.Item3 || IsNullable(c.Item2) && NotNullable(c.Item2)).ToList();

        private static KExpr Still(string variable, KExpr was, bool same) =>
            same ? Eq(new KVar(variable), was) : OrElse(NotNull(new KVar(variable)), Eq(new KVar(variable), was));

        /// <summary>
        /// At each loop's head, of each struct or tuple the loop writes: that it holds no null where its type says so
        /// (MathTypes.NotNullParts), as Houdini's candidate. (A reference's writes are each checked; a struct may be its
        /// default.) And of each reference it writes that may be null by its type, as a var's always is, and is given only
        /// values that aren't (NeverGivenNull): that it isn't null.
        /// </summary>
        private void NoNullsAtHeads()
        {
            foreach (var (h, body) in _p.LoopBodies)
            {
                var written = _p.Blocks.Where(b => body.Contains(b.Ordinal)).SelectMany(b => b.Stmts).OfType<KAssign>().Select(a => a.Var).ToHashSet();
                foreach (var l in _p.Locals.Where(l => l.Symbol != null && l.Type is { IsValueType: true } or ITypeParameterSymbol && written.Contains(l.Name) && MathTypes.SaysHeld(l.Type)).ToList())
                {
                    if (!_p.Candidates.TryGetValue(h, out var facts))
                    {
                        _p.Candidates[h] = facts = new List<KSpec>();
                    }
                    facts.Add(KSpec.Of(Held(new KVar(l.Name), l.Type), _p.LoopSyntax.TryGetValue(h, out var loop) ? loop : _decl));
                }
                if (!_p.LoopSyntax.TryGetValue(h, out var at))
                {
                    continue;
                }
                foreach (var l in _p.Locals.Where(l => l.Symbol is ILocalSymbol && l.Type is { IsReferenceType: true } && IsNullable(l.Type) && !NotNullable(l.Type) &&
                                                       written.Contains(l.Name) && NeverGivenNull((ILocalSymbol)l.Symbol, at)).ToList())
                {
                    if (!_p.Candidates.TryGetValue(h, out var facts))
                    {
                        _p.Candidates[h] = facts = new List<KSpec>();
                    }
                    facts.Add(KSpec.Of(NotNull(new KVar(l.Name)), at));
                }
            }
        }

        /// <summary>
        /// A local declared outside a loop, which each assignment of it gives a value C#'s flow analysis says isn't null.
        /// (Only which facts are worth trying: each is proved.)
        /// </summary>
        private bool NeverGivenNull(ILocalSymbol local, SyntaxNode loop)
        {
            if (!(local.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is VariableDeclaratorSyntax declared) || loop.Span.Contains(declared.Span) || !_decl.Span.Contains(declared.Span))
            {
                return false;
            }
            var given = _decl.DescendantNodes().OfType<AssignmentExpressionSyntax>()
                .Where(a => a.Left is IdentifierNameSyntax i && i.Identifier.ValueText == local.Name && SymbolEqualityComparer.Default.Equals(ModelAt(i).GetSymbolInfo(i).Symbol, local))
                .Select(a => a.Right).ToList();
            if (declared.Initializer != null)
            {
                given.Add(declared.Initializer.Value);
            }
            return given.All(v => ModelAt(v).GetTypeInfo(v).Nullability.FlowState == NullableFlowState.NotNull);
        }

        /// <summary>The same at each loop's head, given what each was where the loop was entered: of one the loop doesn't write, for the first.</summary>
        private void SharedAtHeads()
        {
            foreach (var (h, body) in _p.LoopBodies)
            {
                var head = _p.Blocks.FirstOrDefault(b => b.Label == KBlock.Start(h));
                var written = _p.Blocks.Where(b => body.Contains(b.Ordinal)).SelectMany(b => b.Stmts)
                    .Select(s => s is KAssign a ? a.Var : s is KHavoc v ? v.Var : s is KNewCollection n ? n.Var : null).Where(v => v != null).ToHashSet();
                foreach (var (variable, type, same) in StillKnown().Where(c => head != null && !written.Contains(_p.Cells[c.variable].cell)))
                {
                    if (same && written.Contains(variable) && !(IsNullable(type) && NotNullable(type)))
                    {
                        continue;
                    }
                    var was = Declare($"lf${h}${variable}", type);
                    _entryValues.Add((h, was, new KVar(variable)));
                    head.InsertStmt(0, KAssume.Of(Still(variable, new KVar(was), same && !written.Contains(variable)), Why.Unchanged));
                }
            }
        }

        /// <summary>The shared variables this lambda or local function captures (the others are its own).</summary>
        private readonly HashSet<ISymbol> _captures = new HashSet<ISymbol>(SymbolEqualityComparer.Default);

        private static IOperation Unconverted(IOperation op)
        {
            while (true)
            {
                switch (op)
                {
                    case IConversionOperation c when c.IsImplicit && !UserConversion(c.OperatorMethod):
                        op = c.Operand;
                        continue;
                    // (query syntax: the calls it is)
                    case ITranslatedQueryOperation query:
                        op = query.Operation;
                        continue;
                    // (a query's AsQueryable: that query)
                    case IInvocationOperation { TargetMethod: { Name: "AsQueryable", IsGenericMethod: var extension } } q when KernelTypes.Ef != null &&
                                                                                                                        (extension && IsQueryableMethod(q.TargetMethod) || !extension && IsQueryHandle(q.Instance?.Type)) &&
                                                                                                                        (q.Instance ?? q.Arguments[0].Value) is var of && IsQueryHandle(Unconverted(of).Type):
                        op = of;
                        continue;
                    default:
                        return op;
                }
            }
        }
    }
}
