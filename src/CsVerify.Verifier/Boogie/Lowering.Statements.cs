using System;
using System.Collections.Generic;
using System.Collections.Immutable;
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
    /// <summary>Statements and assignment: each operation of a block, writes to locals, parameters, fields, cells and struct members.</summary>
    internal sealed partial class Lowering
    {
        private readonly Dictionary<IParameterSymbol, string> _assigned = new Dictionary<IParameterSymbol, string>(SymbolEqualityComparer.Default);

        /// <summary>
        /// The by-value parameters the body writes (not views, shares or packages): its own, and those it captures. (One a
        /// lambda or local function in it writes too: it is forgotten after each call that may run it, as a local it writes
        /// is; a lambda that reads one reads its own input, the value when it runs.)
        /// </summary>
        private List<IParameterSymbol> AssignedParameters()
        {
            var found = new List<IParameterSymbol>();
            foreach (var id in _decl?.DescendantNodes().OfType<IdentifierNameSyntax>() ?? Enumerable.Empty<IdentifierNameSyntax>())
            {
                var model = KernelTypes.Compilation.ModelOf(id.SyntaxTree);
                if (Writes.At(id, model) && model.GetSymbolInfo(id).Symbol is IParameterSymbol { RefKind: RefKind.None } p && !found.Contains(p, SymbolEqualityComparer.Default) &&
                    (SymbolEqualityComparer.Default.Equals(p.ContainingSymbol, _m) || Encloses(p.ContainingSymbol) || IsPrimaryParameter(p)))
                {
                    if (!InSubset(p.Type) || IsView(p.Type) || IsShare(p.Type) || IsPackage(p.Type))
                    {
                        throw new NotTranslated("an assignment to a parameter of " + p.Type);
                    }
                    found.Add(p);
                }
            }
            return found;
        }

        /// <summary>The locals a deconstruction declares or writes, in order (null for a discard); null if it is anything else.</summary>
        private static ITypeSymbol dc_Type(IDeconstructionAssignmentOperation d) => Unconverted(d.Value) is ITupleOperation t && t.Type == null ? d.Target.Type : d.Value.Type;

        /// <summary>The places a tuple's deconstruction writes: its target's elements, a declared variable's as the variable.</summary>
        private static List<IOperation> DeconstructedPlaces(IOperation target) =>
            (target is IDeclarationExpressionOperation declared ? declared.Expression : target) is ITupleOperation tuple
                ? tuple.Elements.Select(e => e is IDeclarationExpressionOperation d ? d.Expression : e).ToList() : null;

        private static List<ILocalSymbol> DeconstructedLocals(IOperation target)
        {
            if (target is IDeclarationExpressionOperation de)
            {
                target = de.Expression;
            }
            if (!(target is ITupleOperation tuple))
            {
                return null;
            }
            var parts = new List<ILocalSymbol>();
            foreach (var e in tuple.Elements)
            {
                switch (e)
                {
                    case ILocalReferenceOperation l:
                        parts.Add(l.Local);
                        break;
                    case IDeclarationExpressionOperation { Expression: ILocalReferenceOperation dl }:
                        parts.Add(dl.Local);
                        break;
                    case IDiscardOperation:
                        parts.Add(null);
                        break;
                    default: return null;
                }
            }
            return parts;
        }

        /// <summary>
        /// A constructor's start: the field initializers of its class, in order (its fields are their defaults before,
        /// as the caller makes them). One that chains to another (this(...), or base(...) of a class not object) isn't
        /// translated yet.
        /// </summary>
        private void Initializers()
        {
            if (_decl is ConstructorDeclarationSyntax { Initializer: { } chained } && chained.ThisOrBaseKeyword.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.ThisKeyword))
            {
                return; // (this(...): the constructor it calls runs them, called on this as base(...) is)
            } // (this(...): the constructor it calls runs them, called on this as base(...) is)
            _block = KBlock.Of("init", -1, jump: new KGoto("b0"));
            _p.AddBlock(_block);
            NothingSet();
            int n = 0;
            foreach (var (member, init) in FieldEffects.Initializers(_m.ContainingType, _m.IsStatic))
            {
                // (a constant's value is a term's; a lock's object: no state of the kernel's)
                if (member is IFieldSymbol { IsConst: true } || IsLockObject(member))
                {
                    SetNow(member, init);
                    continue;
                }
                var model = _model;
                try
                {
                    // (a partial class's, in another of its files)
                    _model = init.SyntaxTree == model.SyntaxTree ? model : KernelTypes.TreeModel?.Invoke(init.SyntaxTree) ?? model.Compilation.GetSemanticModel(init.SyntaxTree);
                    InitializerCode(OperationAt(init) switch
                    {
                        IFieldInitializerOperation f => ControlFlowGraph.Create(f),
                        IPropertyInitializerOperation p => ControlFlowGraph.Create(p),
                        _ => throw new NotTranslated("the initializer of " + member.Name),
                    }, member, $"init{n++}$");
                    SetNow(member, init);
                }
                finally
                {
                    _model = model;
                }
            }
        }

        /// <summary>What the names of the flow graph's captures begin with: nothing, but in an initializer's graph.</summary>
        private string _graphName = "";

        /// <summary>
        /// An initializer's flow graph, run here: its blocks between the block that is current and the one that is after,
        /// under names of their own (a graph numbers its blocks and its captures from 0).
        /// </summary>
        private void InitializerCode(ControlFlowGraph graph, ISymbol member, string name)
        {
            foreach (var r in graph.Root.NestedRegions.SelectMany(AllRegions).Concat(graph.Root.NestedRegions))
            {
                if (r.Kind != ControlFlowRegionKind.LocalLifetime)
                {
                    throw new NotTranslated(r.Kind.ToString());
                }
            }
            var next = _block.Jump;
            _block.Jump = new KGoto(name + KBlock.Start(0));
            int first = _p.Blocks.Count;
            var (branched, places) = (_branched, _places);
            _graphName = name;
            ReadCaptures(graph);
            KBlock last = null;
            foreach (var b in graph.Blocks)
            {
                _block = KBlock.Of(KBlock.Start(b.Ordinal), b.Ordinal);
                _p.AddBlock(_block);
                _cfgBlock = b;
                if (b.Kind == BasicBlockKind.Exit)
                {
                    last = _block;
                    continue;
                }
                foreach (var op in b.Operations)
                {
                    // (a member the kernel keeps nothing of, a struct's static one: its value evaluated all the same)
                    if (!IsField(member) && op is ISimpleAssignmentOperation { Target: IMemberReferenceOperation { Member: var to } } set && SymbolEqualityComparer.Default.Equals(to, member))
                    {
                        ReadsOnlySet(op);
                        NotNullSet(member, Once(Expr(set.Value), set.Value.Type), set.Value.Syntax);
                        AllStarted(op);
                        continue;
                    }
                    ReadsOnlySet(op);
                    Statement(op);
                    AllStarted(op);
                }
                ReadsOnlySet(b.BranchValue);
                Branch(b);
                AllStarted(b.BranchValue);
            }
            foreach (var b in _p.Blocks.Skip(first))
            {
                b.Label = name + b.Label;
                b.Ordinal = -1;
                if (b.Jump is KGoto g)
                {
                    b.Jump = new KGoto(g.Targets.Select(t => name + t).ToArray());
                }
                // (the graph's end, which every way out of it goes to)
                else if (b.Jump is KReturn)
                {
                    b.Jump = new KGoto(last.Label.StartsWith(name) ? last.Label : name + last.Label);
                }
            }
            last.Jump = next;
            _block = last;
            _cfgBlock = null;
            _graphName = "";
            (_branched, _places) = (branched, places);
            _captured.Clear();
            _lvalues.Clear();
            _initializing.Clear();
        }

        /// <summary>
        /// A constructor with no body to read (one nobody wrote, static or not; a primary one): its class's initializers,
        /// then its base's constructor, for what they check. What it makes of the object is said where one is made.
        /// </summary>
        private KProcedure InitializersAlone(TypeDeclarationSyntax type)
        {
            Initializers();
            if (!_m.IsStatic)
            {
                PositionalProperties();
                var written = type.BaseList?.Types.OfType<PrimaryConstructorBaseTypeSyntax>().FirstOrDefault();
                if (written != null)
                {
                    var chain = OperationAt(written) as IInvocationOperation ?? throw new NotTranslated("the call of its base's constructor");
                    if (chain.TargetMethod.ContainingType.DeclaringSyntaxReferences.Length > 0 || IsReferencedBase(chain.TargetMethod.ContainingType))
                    {
                        ConstructorChain(chain);
                    }
                    else
                    {
                        // (a library's base, DbContext(options): what it is given; its state isn't the kernel's)
                        foreach (var a in chain.Arguments.OrderBy(a => a.Parameter.Ordinal).Where(a => InSubset(a.Value.Type)))
                        {
                            Evaluate(a.Value);
                        }
                    }
                }
                else if (FieldEffects.ImplicitBase(_m.ContainingType) is { } referenced && IsReferencedBase(referenced.ContainingType))
                {
                    ReferencedConstructor(referenced, ImmutableArray<IArgumentOperation>.Empty, _decl, _m.ContainingType);
                }
                else if (FieldEffects.ImplicitBase(_m.ContainingType)?.OriginalDefinition is { } next && next.ContainingType.DeclaringSyntaxReferences.Length > 0)
                {
                    if (next.IsImplicitlyDeclared)
                    {
                        ImplicitConstructor(new KVar("this"), next.ContainingType, _decl, made: false);
                    }
                    else
                    {
                        CallBase(new KVar("this"), next, _decl);
                    }
                }
            }
            LockInvariantsEstablished();
            AllSet();
            _p.AddBlock(KBlock.Of("b0", 0, jump: KReturn.Of(_decl)));
            return _p;
        }

        /// <summary>A record's properties its primary constructor's parameters declare: each set to its parameter.</summary>
        private void PositionalProperties()
        {
            foreach (var p in _m.ContainingType.IsRecord ? _m.Parameters : ImmutableArray<IParameterSymbol>.Empty)
            {
                if (!(PositionalField(p) is IPropertySymbol property))
                {
                    continue;
                }
                _p.AddField(property.OriginalDefinition);
                Emit(new KFieldStore
                {
                    Field = property.OriginalDefinition,
                    Instance = new KVar("this"),
                    Value = new KVar(Local(p)),
                    OnThis = true,
                    At = _decl,
                    InstanceAt = _decl,
                });
            }
        }

        /// <summary>
        /// The constructor of a referenced library's class, run on an object of a class that derives from it: as it makes
        /// an object of its own, whose contract and writes are those (what it makes of this one isn't known). Where its
        /// library says that it runs no code of others: one that calls a virtual member runs the program's override.
        /// </summary>
        private void ReferencedConstructor(IMethodSymbol ctor, IReadOnlyList<IArgumentOperation> arguments, SyntaxNode at, INamedTypeSymbol made)
        {
            if (_contractOf?.Invoke(ctor.OriginalDefinition) is not Contract { Header.WritesAnything: false } || ctor.Parameters.Length != arguments.Count)
            {
                foreach (var a in arguments.OrderBy(a => a.Parameter.Ordinal))
                {
                    if (!InSubset(a.Value.Type))
                    {
                        throw new NotTranslated($"the constructor of {ctor.ContainingType.Name}, its base, given a {a.Value.Type}");
                    }
                    var v = Once(Expr(a.Value), a.Value.Type);
                    if (IsNullable(a.Value.Type) && StaticChecks.IsNonNullable(a.Parameter))
                    {
                        Emit(KCheck.Of(NotNull(v), "CSV1014", a.Syntax, $"'{a.Value.Syntax}' might be null, but parameter '{a.Parameter.Name}' of '{ctor.ContainingType.Name}' is not nullable"));
                    }
                }
                // (it may run an override, or what it is given: code that may do anything, on this object too)
                if (KernelTypes.HandsOver?.Invoke(made) != false || ctor.Parameters.Any(p => KernelTypes.HandsOver(p.Type)))
                {
                    _p.HavocsAll = true;
                    _p.CallsDelegates = true;
                    Emit(new KHavocAll { At = at });
                }
                MayThrow();
                return;
            }
            Invoke(ctor, null, arguments, at, null);
        }

        /// <summary>A constructor that takes no argument, called on an object as the base of its class.</summary>
        private void CallBase(KExpr target, IMethodSymbol ctor, SyntaxNode at)
        {
            if (ctor.Parameters.Length > 0 || !_isProcedure(ctor))
            {
                throw new NotTranslated("a call of " + ctor.ContainingType.Name + "'s constructor");
            }
            _p.AddCall(ctor);
            Emit(new KCall
            {
                Callee = ctor,
                Receiver = target,
                ReceiverIsThis = true,
                Args = new KExpr[0],
                ArgsAt = new SyntaxNode[0],
                At = at,
            });
        }

        private void Statement(IOperation op)
        {
            if (op is IExpressionStatementOperation es)
            {
                op = es.Operation;
            }
            if (op is IFlowCaptureOperation spec && InSpec(spec.Value.Syntax))
            {
                return;
            }
            if (IsDynamicOperation(op))
            {
                DynamicValue(op);
                return;
            }
            switch (op)
            {
                case IReturnOperation:
                    StatementOfReturn(op);
                    return;
                case IInvocationOperation:
                    StatementOfInvocation(op);
                    return;
                case IDeconstructionAssignmentOperation:
                    StatementOfDeconstructionAssignment(op);
                    return;
                case IAwaitOperation:
                    StatementOfAwait(op);
                    return;
                case ISimpleAssignmentOperation:
                    StatementOfSimpleAssignment(op);
                    return;
                case ICompoundAssignmentOperation:
                    StatementOfCompoundAssignment(op);
                    return;
                case IIncrementOrDecrementOperation:
                    StatementOfIncrementOrDecrement(op);
                    return;
                case IFlowCaptureOperation:
                    StatementOfFlowCapture(op);
                    return;
                case IObjectCreationOperation:
                    StatementOfObjectCreation(op);
                    return;
                default:
                {
                    StatementOther(op);
                    return;
                }
            }
        }

        /// <summary>Statement of a return: its forms, in order; any other as StatementOther.</summary>
        private void StatementOfReturn(IOperation op)
        {
            switch (op)
            {
                // (an iterator's yield return: its value evaluated, then the caller's code runs until the next MoveNext,
                // which may change anything)
                case IReturnOperation { Kind: OperationKind.YieldReturn } yr:
                    if (yr.ReturnedValue != null)
                    {
                        var given = Hoisted(Expr(yr.ReturnedValue), yr.ReturnedValue.Type);
                        // (whoever enumerates it takes each element to be what the sequence's type says)
                        if (_m.ReturnType is INamedTypeSymbol { TypeArguments: { Length: 1 } of } && MathTypes.SaysHeld(of[0]))
                        {
                            Emit(KCheck.Of(Held(given, of[0]), "CSV1014", yr.Syntax, $"'{yr.ReturnedValue.Syntax}' might be null, but '{_m.Name}' gives a sequence of {of[0].ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)}, which is not nullable"));
                        }
                    }
                    CallersRun();
                    OrDisposed();
                    return;
                default:
                {
                    StatementOther(op);
                    return;
                }
            }
        }

        /// <summary>Statement of a invocation: its forms, in order; any other as StatementOther.</summary>
        private void StatementOfInvocation(IOperation op)
        {
            switch (op)
            {
                // (an interface's task as a statement: it runs on, alongside the rest of this method, never awaited)
                case IInvocationOperation bareTask when IsTaskMethod(bareTask.TargetMethod) && bareTask.TargetMethod.IsAbstract && !_awaiting:
                {
                    InterfaceTaskStatement(bareTask);
                    return;
                }
                // (Task.Run(...) as a statement: it runs on, alongside the rest of this method, never awaited)
                case IInvocationOperation bare when IsTaskRun(bare, out var brun, out var blam):
                    Detach(brun, blam, kept: false);
                    return;
                case IInvocationOperation baseCall when baseCall.TargetMethod.MethodKind == MethodKind.Constructor &&
                                                        baseCall.TargetMethod.ContainingType.SpecialType == SpecialType.System_Object:
                    return; // (object's constructor does nothing)
                // (a context's base, DbContext(options): nothing the kernel keeps; a new context is new where it's made)
                case IInvocationOperation efBase when _p.IsCtor && IsLibraryContextsConstructor(efBase):
                    return;
                // (a library exception's base(...): its arguments evaluated; its state isn't the kernel's)
                case IInvocationOperation excBase when excBase.TargetMethod.MethodKind == MethodKind.Constructor && _p.IsCtor &&
                                                       IsLibraryException(excBase.TargetMethod.ContainingType) && excBase.Instance is IInstanceReferenceOperation:
                    foreach (var a in excBase.Arguments.Where(a => InSubset(a.Value.Type) && !(a.Value is IInterpolatedStringOperation)))
                    {
                        Evaluate(a.Value);
                    }
                    return;
                case IInvocationOperation chain when chain.TargetMethod.MethodKind == MethodKind.Constructor && _p.IsCtor &&
                                                     (chain.Instance is IInstanceReferenceOperation ||
                                                      chain.Instance is IFlowCaptureReferenceOperation cr && _captured.TryGetValue(cr.Id, out var cv) && cv is IInstanceReferenceOperation):
                {
                    ConstructorChain(chain);
                    return;
                }
                case IInvocationOperation own when SpecSymbols.IsCsVerifyType(own.TargetMethod.ContainingType, "Own"):
                    Own(own);
                    return;
                case IInvocationOperation inv when SpecSymbols.IsSpecClass(inv.TargetMethod.ContainingType):
                {
                    SpecStatement(inv);
                    return;
                }
                case IInvocationOperation { TargetMethod.Name: "Start", Instance: ILocalReferenceOperation sl, Arguments.Length: 0 } when _threads.TryGetValue(sl.Local, out var startedLambda):
                    Start(sl.Local, StartedCall(startedLambda), thread: true, at: op.Syntax, lambda: startedLambda);
                    return;
                case IInvocationOperation { TargetMethod.Name: "Join", Instance: ILocalReferenceOperation jl, Arguments.Length: 0 } when _tasks.TryGetValue(jl.Local, out Task joined):
                {
                    ThreadJoin(joined);
                    return;
                }
                // (a function's value, dropped: what it requires is checked where a statement holds its term)
                // (a loop's enumerator the kernel doesn't look into, disposed of on every way out: an iterator's finally blocks run)
                case IInvocationOperation { TargetMethod.Name: "Dispose" } od when EnumeratorOf(od.Instance) is IFlowCaptureReferenceOperation eo && _forEach.TryGetValue(eo.Id, out var fo) && fo.Opaque:
                    CodeOfAnyEnumerable(od.Syntax, fo);
                    return;
                case IInvocationOperation call:
                    if (Call(call) is KFnCall dropped)
                    {
                        Emit(new KEval { Value = dropped });
                    }
                    return;
                default:
                {
                    StatementOther(op);
                    return;
                }
            }
        }

        private void ThreadJoin(Task joined)
        {
            JoinOf(joined);
            Emit(KAssign.Of(joined.Awaited, KLit.True));
            var jk = new KAwait();
            if (!_opaque)
            {
                foreach (var own in Unreached())
                {
                    jk.AddKeep(own);
                }
            }
            _p.Awaits = true;
            _p.CallsDelegates = true;
            Emit(jk);
            return;
        }

        private void SpecStatement(IInvocationOperation inv)
        {
            switch (inv.TargetMethod.Name)
            {
                case "Requires": case "Ensures": case "Invariant": case "Decreases": case "Modifies": case "EnsuresOnThrow": case "Reads": return; // (the contract; the loop heads)
                case "Fold": case "Unfold":
                {
                    var whole = SpecArgument(inv);
                    if (!(Spec(whole, null) is KInst instance))
                    {
                        throw new NotTranslated("Spec." + inv.TargetMethod.Name + " of what isn't a predicate instance");
                    }
                    Emit(new KFold
                    {
                        Inst = instance,
                        Unfold = inv.TargetMethod.Name == "Unfold",
                        At = inv.Syntax,
                        InstAt = whole.Syntax,
                    });
                    return;
                }
                case "Assert": case "Assume":
                    Emit(new KSpecStmt
                    {
                        Spec = Spec(SpecArgument(inv), null),
                        Assume = inv.TargetMethod.Name == "Assume",
                        At = inv.Syntax,
                        ArgumentAt = inv.Arguments[0].Syntax,
                    });
                    return;
                // (Dafny's reveal, an assumed constant: from here on, the function's applications have the fuel its definition unfolds at)
                case "Reveal":
                {
                    var named = Unconverted(inv.Arguments[0].Value) is IDelegateCreationOperation { Target: IMethodReferenceOperation { Method: var f } } ? f.OriginalDefinition : null;
                    if (named == null || !SpecSymbols.IsOpaque(named) || !_isFunction(named))
                    {
                        throw new NotTranslated("Spec.Reveal of other than an [Opaque] function by its name, Spec.Reveal(F)");
                    }
                    Emit(KSpecStmt.AssumedFree(new KLit(KernelTypes.Revealed(named)), inv.Syntax, argumentAt: inv.Arguments[0].Syntax));
                    return;
                }
                default: throw new NotTranslated("Spec." + inv.TargetMethod.Name);
            }
        }

        /// <summary>Statement of a deconstruction assignment: its forms, in order; any other as StatementOther.</summary>
        private void StatementOfDeconstructionAssignment(IOperation op)
        {
            switch (op)
            {
                // (var (a, b) = t, (a[i], o.P) = (o.P, a[i]), of a tuple: what finds each target first, then each value, then
                // each target written, as C# does)
                case IDeconstructionAssignmentOperation tdc when IsTuple(dc_Type(tdc)) && DeconstructedPlaces(tdc.Target) is List<IOperation> places:
                {
                    TupleDeconstruction(tdc, places);
                    return;
                }
                // (var (a, b) = p: a package taken apart, or a data value's fields; the views that come out are in hand)
                case IDeconstructionAssignmentOperation dc when IsData(dc.Value.Type) && DeconstructedLocals(dc.Target) is List<ILocalSymbol> parts:
                {
                    DataDeconstruction(dc, parts);
                    return;
                }
                default:
                {
                    StatementOther(op);
                    return;
                }
            }
        }

        /// <summary>Statement of a await: its forms, in order; any other as StatementOther.</summary>
        private void StatementOfAwait(IOperation op)
        {
            switch (op)
            {
                case IAwaitOperation aw:
                    Await(aw);
                    return;
                default:
                {
                    StatementOther(op);
                    return;
                }
            }
        }

        /// <summary>Statement of a simple assignment: its forms, in order; any other as StatementOther.</summary>
        private void StatementOfSimpleAssignment(IOperation op)
        {
            switch (op)
            {
                case ISimpleAssignmentOperation st when st.Target is ILocalReferenceOperation { Local: var tl } && IsTaskLike(tl.Type) &&
                                                        Unconverted(st.Value) is IInvocationOperation started && started.TargetMethod.IsAsync && started.TargetMethod.DeclaringSyntaxReferences.Length > 0:
                    Start(tl, started);
                    return;
                // (a task from code that isn't an async method here, a delegate's, an interface's or a method's of the program
                // that isn't async: its call, then a task of code of its own, running alongside until it's awaited)
                case ISimpleAssignmentOperation other when other.Target is ILocalReferenceOperation { Local: var ol } && IsTaskLike(ol.Type) && !_tasks.ContainsKey(ol) &&
                                                           Unconverted(other.Value) is IInvocationOperation oc && !oc.TargetMethod.IsAsync &&
                                                           (oc.TargetMethod.MethodKind == MethodKind.DelegateInvoke || oc.TargetMethod.DeclaringSyntaxReferences.Length > 0):
                    if (IsTaskMethod(oc.TargetMethod))
                    {
                        StartedTaskCall(oc);
                    }
                    else
                    {
                        Evaluate(oc);
                    }
                    Start(ol, null, at: oc.Syntax);
                    return;
                // (an enumerator of a collection, var e = l.GetEnumerator(): its collection and version, as a foreach's)
                case ISimpleAssignmentOperation en when en.Target is ILocalReferenceOperation { Local: ILocalSymbol enl } && Unconverted(en.Value) is IInvocationOperation { TargetMethod.Name: "GetEnumerator", Instance: IOperation ec } &&
                                                        IsCollection(ec.Type) && ((INamedTypeSymbol)ec.Type).TypeArguments.Length >= 1 && !_enumerators.ContainsKey(enl):
                {
                    EnumeratorAssigned(en, enl, ec);
                    return;
                }
                // (a query kept in a local: read where it's enumerated)
                case ISimpleAssignmentOperation lq when lq.Target is ILocalReferenceOperation { Local: var lql } && LazyQuery(lql, lq.Value):
                    // (a database's: a value too, given on as it is)
                    if (IsQueryHandle(lql.Type))
                    {
                        _lazyValue = Unconverted(lq.Value);
                        Emit(KAssign.Of(Declare(lql, lql.Type), Expr(_lazyValue)));
                        _lazyValue = null;
                    }
                    return;
                // (tasks started in a batch, ts = xs.Select(x => F(x)).ToArray(): they run alongside until Task.WhenAll(ts))
                case ISimpleAssignmentOperation bt when bt.Target is ILocalReferenceOperation { Local: var btl } && TaskBatch(bt.Value) is (IInvocationOperation bsel, IOperation bsrc, AnonymousFunctionExpressionSyntax blam):
                    StartBatch(btl, bsel, bsrc, blam);
                    return;
                // (a task local stored in a field: reported where it's started, CSV1901; the field is the library's)
                case ISimpleAssignmentOperation ts when ts.Target is IFieldReferenceOperation && IsTaskLike(ts.Target.Type) && Unconverted(ts.Value) is ILocalReferenceOperation { Local: var tsl } && _misused.Contains(tsl):
                    return;
                // (a thread made background: nothing the kernel keeps)
                case ISimpleAssignmentOperation bg when bg.Target is IPropertyReferenceOperation { Property.Name: "IsBackground", Instance: ILocalReferenceOperation { Local: var bgl } } && _threads.ContainsKey(bgl):
                    Evaluate(bg.Value);
                    return;
                // (Task.Run(...) kept in a field or discarded: it runs on, alongside the rest of this method)
                case ISimpleAssignmentOperation kr when kr.Target is IDiscardOperation or IFieldReferenceOperation && IsTaskLike(kr.Target.Type) && IsTaskRun(kr.Value, out var krun, out var klam):
                    if (kr.Target is IFieldReferenceOperation { Instance: { } ki } && !(ki is IInstanceReferenceOperation))
                    {
                        Evaluate(ki);
                    }
                    Detach(krun, klam, kept: true);
                    return;
                // (Task.Run(() => F(...)): a task of the call, proved where it starts; of any other lambda, a task of code verified on its own)
                case ISimpleAssignmentOperation run when run.Target is ILocalReferenceOperation { Local: var rl } && IsTaskLike(rl.Type) &&
                                                         Unconverted(run.Value) is IInvocationOperation tr && tr.TargetMethod.ContainingType?.ToDisplayString() == "System.Threading.Tasks.Task" &&
                                                         tr.TargetMethod.Name == "Run" && tr.Arguments.Length == 1 && LambdaSyntax(tr.Arguments[0]) is AnonymousFunctionExpressionSyntax runLambda:
                    Start(rl, StartedCall(runLambda), at: tr.Syntax, lambda: runLambda);
                    return;
                // (new Thread(() => F(...)): started by Start, finished by Join)
                case ISimpleAssignmentOperation th when th.Target is ILocalReferenceOperation { Local: var thl } && thl.Type.OriginalDefinition.ToDisplayString(SymbolDisplayFormat.FullyQualifiedFormat) == "global::System.Threading.Thread" &&
                                                        Unconverted(th.Value) is IObjectCreationOperation tc && tc.Arguments.Length == 1 && LambdaSyntax(tc.Arguments[0]) is AnonymousFunctionExpressionSyntax thLambda:
                    if (_threads.ContainsKey(thl))
                    {
                        throw new NotTranslated("a thread local assigned again");
                    }
                    _threads[thl] = thLambda;
                    return;
                // (a lock's object made in a constructor, new object() or a library semaphore: no state of the kernel's; its arguments read)
                case ISimpleAssignmentOperation lk when lk.Target is IFieldReferenceOperation { Field: var lkf, Instance: IInstanceReferenceOperation } && IsLockObject(lkf) && _p.IsCtor &&
                                                        Unconverted(lk.Value) is IObjectCreationOperation { Initializer: null } lc && lc.Arguments.All(x => Scalar(x.Value.Type) && x.Parameter.RefKind == RefKind.None):
                    foreach (var x in lc.Arguments.OrderBy(x => x.Parameter.Ordinal))
                    {
                        Evaluate(x.Value);
                    }
                    return;
                // (a lock's object given to a constructor, a lock wrapper's releaser's: kept, no state of the kernel's)
                case ISimpleAssignmentOperation lg when lg.Target is IFieldReferenceOperation { Field: var lgf, Instance: IInstanceReferenceOperation } && IsLockObject(lgf) && _p.IsCtor &&
                                                        Unconverted(lg.Value) is IParameterReferenceOperation or ILocalReferenceOperation:
                    Evaluate(lg.Value);
                    return;
                // (EF's Entry(o).State = s, of a state known here: no value to read)
                case ISimpleAssignmentOperation efs when efs.Value.ConstantValue.HasValue && efs.Value.ConstantValue.Value is int && TrackerAssign(efs.Target, null):
                    return;
                // (EF's Entry(o).CurrentValues["P"] = v: v as it is, before it is boxed)
                case ISimpleAssignmentOperation named when _failed != null && NamedValueAssign(named):
                    return;
                case ISimpleAssignmentOperation rb when rb.IsRef && rb.Target is ILocalReferenceOperation { Local: { RefKind: not RefKind.None } rbl }:
                    BindRef(rbl, rb.Value, rb.Syntax);
                    return;
                case ISimpleAssignmentOperation a:
                    AssignTo(a.Target, () => Expr(a.Value));
                    return;
                default:
                {
                    StatementOther(op);
                    return;
                }
            }
        }

        private void EnumeratorAssigned(ISimpleAssignmentOperation en, ILocalSymbol enl, IOperation ec)
        {
            var coll = Expr(Unconverted(ec));
            Emit(KCheck.Of(NotNull(coll), "CSV1013", ec.Syntax, $"'{ec.Syntax}' might be null in '{en.Value.Syntax}'"));
            foreach (var model in ModelsOf((INamedTypeSymbol)ec.Type))
            {
                _p.Models[model.Name] = model;
            }
            var held = Declare("en$" + _enumerators.Count + "$c", ec.Type);
            var version = Declare("en$" + _enumerators.Count + "$v", _model.Compilation.GetSpecialType(SpecialType.System_Int32));
            Emit(KAssign.Of(held, coll));
            Emit(KAssign.Of(version, Sel(VersionMap, coll)));
            _enumerators[enl] = (held, version, (INamedTypeSymbol)ec.Type);
            return;
        }

        /// <summary>Statement of a compound assignment: its forms, in order; any other as StatementOther.</summary>
        private void StatementOfCompoundAssignment(IOperation op)
        {
            switch (op)
            {
                case ICompoundAssignmentOperation ca:
                {
                    AssignTo(ca.Target, () => Application(ca));
                    return;
                }
                default:
                {
                    StatementOther(op);
                    return;
                }
            }
        }

        /// <summary>Statement of a increment or decrement: its forms, in order; any other as StatementOther.</summary>
        private void StatementOfIncrementOrDecrement(IOperation op)
        {
            switch (op)
            {
                case IIncrementOrDecrementOperation id:
                    AssignTo(id.Target, () => Arith(id.Kind == OperationKind.Increment ? "+" : "-", Expr(id.Target), KLit.One, id.Type, id.Syntax, id.IsChecked));
                    return;
                default:
                {
                    StatementOther(op);
                    return;
                }
            }
        }

        /// <summary>Statement of a flow capture: its forms, in order; any other as StatementOther.</summary>
        private void StatementOfFlowCapture(IOperation op)
        {
            switch (op)
            {
                case IFlowCaptureOperation qe when _forEach.TryGetValue(qe.Id, out var qf) && (qf.Query != null || qf.GroupOf != null):
                    StartQueryLoop(qf);
                    return;
                case IFlowCaptureOperation { Value: IConversionOperation } di when EnumeratorOf(di.Value) is IFlowCaptureReferenceOperation es && _forEach.TryGetValue(es.Id, out var ef) && ef.Opaque:
                    _asDisposable[di.Id] = es;
                    return;
                case IFlowCaptureOperation ae when _asyncEach.ContainsKey(ae.Id):
                    AsyncStream((IInvocationOperation)ae.Value);
                    return;
                case IFlowCaptureOperation en when _forEach.TryGetValue(en.Id, out ForEach fe):
                {
                    ForEachCapture(en, fe);
                    return;
                }
                case IFlowCaptureOperation lk when Unconverted(lk.Value) is IFieldReferenceOperation { Field: var lf } lkf && IsLockObject(lf):
                    _captured[lk.Id] = Unconverted(lk.Value);
                    // (a lock's object: no value of the kernel's; another object's lock field is read of it, which mustn't be null)
                    if (!lf.IsStatic && !(lkf.Instance is IInstanceReferenceOperation) && lkf.Instance != null && InSubset(lkf.Instance.Type))
                    {
                        Emit(KCheck.Of(
                            NotNull(Expr(lkf.Instance)),
                            "CSV1013",
                            lkf.Syntax,
                            $"'{lkf.Instance.Syntax}' might be null in '{lkf.Syntax}'"));
                    }
                    return;
                case IFlowCaptureOperation wa when Unconverted(wa.Value) is IInvocationOperation wc && wc.TargetMethod.IsAsync && wc.TargetMethod.DeclaringSyntaxReferences.Length > 0 &&
                                                   wc.Syntax.Parent is ArgumentSyntax { Parent.Parent: InvocationExpressionSyntax { Parent: AwaitExpressionSyntax } wi } &&
                                                   IsWhenAll(wi):
                    StartCaptured(wa.Id, wc);
                    return;
                // (this, captured as the receiver of a call whose arguments branch, M(a ?? b), this(...), base(...): nothing to
                // evaluate; it is this where it is read, CapturedThis)
                case IFlowCaptureOperation ft when ft.Value is IInstanceReferenceOperation { ReferenceKind: InstanceReferenceKind.ContainingTypeInstance } && !_branched.Contains(ft.Id):
                    _captured[ft.Id] = ft.Value;
                    return;
                // (an entry's values, Entry(o).CurrentValues: the entry they are of)
                case IFlowCaptureOperation ev when KernelTypes.Ef != null && !_branched.Contains(ev.Id) && EntryValues(ev.Value) is var (entry, _):
                    _captured[ev.Id] = ev.Value;
                    Emit(KAssign.Of(Capture(ev.Id, ev.Value.Type), EntryTerm(entry, null, spec: false)));
                    return;
                case IFlowCaptureOperation fc:
                {
                    FlowCapture(fc);
                    return;
                }
                default:
                {
                    StatementOther(op);
                    return;
                }
            }
        }

        private void ForEachCapture(IFlowCaptureOperation en, ForEach fe)
        {
            // the collection, evaluated once (a null one throws), and the index at its start
            // (as the control flow graph has it, where its expression branches: xs ?? none)
            var coll = Expr(fe.Of ?? Unconverted(((IInvocationOperation)en.Value).Instance ?? ((IInvocationOperation)en.Value).Arguments[0].Value));
            Emit(KAssign.Of(fe.Array, coll));
            Emit(KAssign.Of(fe.Index, KLit.Zero));
            // (its length, read once: where a null one throws)
            if (fe.Collection != null || fe.Opaque)
            {
                Emit(KCheck.Of(NotNull(new KVar(fe.Array)), "CSV1013", fe.At, $"'{fe.At}' might be null in '{fe.At}'"));
            }
            if (fe.Opaque)
            {
                _enumerating = fe.Collections;
                Enumerates(new KVar(fe.Array), fe.Type, fe.Sequence, fe);
                _enumerating = null;
                return;
            }
            if (fe.Version != null)
            {
                Emit(KAssign.Of(fe.Version, Sel(VersionMap, new KVar(fe.Array))));
            }
            if (fe.Size0 != null)
            {
                Emit(KAssign.Of(fe.Size0, LengthOf(fe)));
                // (its Count, an int)
                Emit(KAssume.Of(Le(new KVar(fe.Size0), KLit.Of(int.MaxValue)), Why.Typed));
            }
            else if (fe.Collection == null)
            {
                var count = Declare(fe.Length, _model.Compilation.GetSpecialType(SpecialType.System_Int32));
                var length = new KLen
                {
                    String = fe.String,
                    Array = new KVar(fe.Array),
                    At = fe.At,
                    ArrayAt = fe.At,
                };
                Emit(KAssign.Of(count, length));
            }
            return;
        }

        /// <summary>The captures the flow graph writes on more than one path: none of them stands for one expression.</summary>
        private HashSet<CaptureId> _branched = new HashSet<CaptureId>();

        /// <summary>The captures of places (what an assignment writes, or a call has by reference), and whether any is read too.</summary>
        private Dictionary<CaptureId, bool> _places = new Dictionary<CaptureId, bool>();

        /// <summary>What a flow graph's captures are used as.</summary>
        private void ReadCaptures(ControlFlowGraph graph)
        {
            var all = graph.Blocks.SelectMany(b => b.BranchValue == null ? b.Operations : b.Operations.Append(b.BranchValue)).SelectMany(o => o.DescendantsAndSelf()).ToList();
            _branched = all.OfType<IFlowCaptureOperation>().GroupBy(c => c.Id).Where(g => g.Count() > 1).Select(g => g.Key).ToHashSet();
            _places = all.OfType<IFlowCaptureReferenceOperation>().GroupBy(r => r.Id).Where(g => g.Any(AsPlace)).ToDictionary(g => g.Key, g => !g.All(r => r.Parent is ISimpleAssignmentOperation a && a.Target == r));
        }

        private static bool AsPlace(IFlowCaptureReferenceOperation r) => r.Parent switch
        {
            IAssignmentOperation a => a.Target == r,
            IIncrementOrDecrementOperation => true,
            IArgumentOperation a => a.Parameter?.RefKind is not (null or RefKind.None),
            IInvocationOperation call => call.Instance == r && r.Type?.IsValueType == true,
            IMemberReferenceOperation member => member.Instance == r && r.Type?.IsValueType == true,
            ITupleOperation tuple => tuple.Parent is IDeconstructionAssignmentOperation d && d.Target == tuple,
            _ => false,
        };

        private void FlowCapture(IFlowCaptureOperation fc)
        {
            if (_branched.Contains(fc.Id))
            {
                _captured.Remove(fc.Id);
            }
            else
            {
                _captured[fc.Id] = fc.Value;
            }
            // (a place, captured as what an assignment writes or a call has by reference, x.f = c ? a : b, F(ref a[i], c ? 1 : 2):
            // its operands' values, and the place itself where the capture is written or lent)
            if (!_branched.Contains(fc.Id) && _places.TryGetValue(fc.Id, out bool read) &&
                fc.Value is ILocalReferenceOperation or IParameterReferenceOperation or IInstanceReferenceOperation or IMemberReferenceOperation or IArrayElementReferenceOperation or IDiscardOperation)
            {
                Found(fc.Value);
                _lvalues[fc.Id] = fc.Value;
                if (!read)
                {
                    return;
                }
            }
            var value = Expr(fc.Value);
            Emit(KAssign.Of(Capture(fc.Id, fc.Value.Type), value));
            return;
        }

        /// <summary>Statement of a object creation: its forms, in order; any other as StatementOther.</summary>
        private void StatementOfObjectCreation(IOperation op)
        {
            switch (op)
            {
                // (new C(...); as a statement: made, its constructor run, the object not kept)
                case IObjectCreationOperation made when InSubset(made.Type):
                    Evaluate(made);
                    return;
                default:
                {
                    StatementOther(op);
                    return;
                }
            }
        }

        /// <summary>Statement of an operation none of the forms above is.</summary>
        private void StatementOther(IOperation op)
        {
            throw new NotTranslated(op.Kind.ToString());
        }

        private void InterfaceTaskStatement(IInvocationOperation bareTask)
        {
            StartedTaskCall(bareTask);
            _opaque = true;
            var t = new Task
            {
                Method = bareTask.TargetMethod,
                At = bareTask.Syntax,
                Thread = true,
                RunAt = bareTask.Syntax,
                Awaited = Declare($"aw$d{_detached.Count}", _model.Compilation.GetSpecialType(SpecialType.System_Boolean)),
            };
            Emit(KAssign.Of(t.Awaited, KLit.False));
            _detached.Add(t);
            return;
        }

        private void ConstructorChain(IInvocationOperation chain)
        {
            // base(...): the base class's constructor, on this object
            var ctor = chain.TargetMethod.OriginalDefinition;
            // (a data type's: the value built is that constructor's, of these arguments, wherever it is built (NewData);
            // here they are evaluated, for what they check)
            if (IsData(ctor.ContainingType))
            {
                var handed = chain.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
                var values = Operands(handed.Select(a => a.Value).ToArray());
                for (int k = 0; k < handed.Count; k++)
                {
                    // (each kept in a variable: a value nothing reads is checked of nothing)
                    if (InSubset(handed[k].Value.Type) && !(values[k] is KLit || values[k] is KVar))
                    {
                        var kept = Declare("t$" + _temps++, handed[k].Value.Type);
                        Emit(KAssign.Of(kept, values[k]));
                        values[k] = new KVar(kept);
                    }
                    NotNullTypeArgument(values[k], handed[k].Parameter, handed[k].Value.Syntax);
                    if (MathTypes.SaysNotNull(handed[k].Parameter.Type))
                    {
                        Emit(KCheck.Of(
                            NoNulls(values[k], handed[k].Parameter.Type),
                            "CSV1014",
                            handed[k].Value.Syntax,
                            $"'{handed[k].Value.Syntax}' might be null, but parameter '{handed[k].Parameter.Name}' of '{ctor.ContainingType.Name}' is not nullable"));
                    }
                }
                return;
            }
            // (one nobody wrote: what it does, here)
            if (ctor.IsImplicitlyDeclared && ctor.ContainingType.DeclaringSyntaxReferences.Length > 0)
            {
                ImplicitConstructor(new KVar("this"), ctor.ContainingType, chain.Syntax, made: false);
                return;
            }
            if (ctor.IsImplicitlyDeclared)
            {
                return; // (a library's class: nothing of the program's)
            }
            if (IsReferencedBase(ctor.ContainingType))
            {
                ReferencedConstructor(chain.TargetMethod, chain.Arguments, chain.Syntax, _m.ContainingType);
                return;
            }
            if (!_isProcedure(ctor))
            {
                throw new NotTranslated("a call of " + ctor.ContainingType.Name + "'s constructor");
            }
            _p.AddCall(ctor);
            var ordered = chain.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            var args = Operands(ordered.Select(a => a.Value).ToArray());
            Emit(new KCall
            {
                Callee = ctor,
                Receiver = new KVar("this"),
                ReceiverIsThis = true,
                Args = args,
                ArgsAt = ordered.Select(a => a.Value.Syntax).ToArray(),
                At = chain.Syntax,
                Passes = OwnGuard(chain.Syntax),
            });
            return;
        }

        /// <summary>
        /// A constructor nobody wrote, run on an object whose members are their defaults: its class's initializers in
        /// order, then its base's constructor (called where it is written, the same again where it isn't; a library's
        /// does nothing of the program's). Where it is all that makes the object, a non-nullable member without an
        /// initializer is unknown: whoever makes the object sets it.
        /// </summary>
        private void ImplicitConstructor(KExpr target, INamedTypeSymbol type, SyntaxNode at, bool made)
        {
            // (an initializer that makes an object of its own class, directly or not: it never ends; its value unknown)
            if (!_constructing.Add(type.OriginalDefinition))
            {
                throw new NotTranslated("a constructor of " + type.Name + ", whose initializers make another " + type.Name);
            }
            try
            {
                ImplicitConstructorOf(target, type, at, made);
            }
            finally
            {
                _constructing.Remove(type.OriginalDefinition);
            }
        }

        /// <summary>The classes whose constructor nobody wrote is being run in place (ImplicitConstructor).</summary>
        private readonly HashSet<ISymbol> _constructing = new HashSet<ISymbol>(SymbolEqualityComparer.Default);

        private void ImplicitConstructorOf(KExpr target, INamedTypeSymbol type, SyntaxNode at, bool made)
        {
            // (the class as the object has it, Keyed<long>, and its definition, whose fields and code they are)
            for (var (own, t) = (type, type.OriginalDefinition); ;)
            {
                var initialized = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
                foreach (var (member, init) in FieldEffects.Initializers(t))
                {
                    if (IsLockObject(member) || !IsField(member))
                    {
                        continue;
                    }
                    initialized.Add(member);
                    Store(member, IsDefault(init) && DefaultHeld(own, member) is KExpr none
                        ? none : InitializerValue(member, init));
                }
                foreach (var member in t.GetMembers().Where(x => made && !x.IsStatic && IsField(x) && !initialized.Contains(x)))
                {
                    if (DefaultHeld(own, member) is KExpr none)
                    {
                        Store(member, none);
                    }
                }
                foreach (var member in t.GetMembers().Where(x => made && !x.IsStatic && IsField(x) && !initialized.Contains(x) && !IsLockObject(x) && MathTypes.SaysNotNull(FieldType(x))))
                {
                    Store(member, Unknown(FieldType(member)));
                }
                if (FieldEffects.ImplicitBase(own) is { } referenced && IsReferencedBase(referenced.ContainingType))
                {
                    ReferencedConstructor(referenced, ImmutableArray<IArgumentOperation>.Empty, at, type);
                    return;
                }
                var next = FieldEffects.ImplicitBase(t)?.OriginalDefinition;
                if (next == null || next.ContainingType.DeclaringSyntaxReferences.Length == 0)
                {
                    return;
                }
                if (next.IsImplicitlyDeclared)
                {
                    (own, t) = (own.BaseType, next.ContainingType);
                    continue;
                }
                CallBase(target, next, at);
                return;
            }

            void Store(ISymbol member, KExpr value)
            {
                _p.AddField(member.OriginalDefinition);
                Emit(new KFieldStore
                {
                    Field = member.OriginalDefinition,
                    Instance = target,
                    Value = value,
                    OnThis = !made,
                    Initial = true,
                    At = at,
                    InstanceAt = at,
                });
            }
        }

        /// <summary>
        /// What a member of a type parameter's type holds where nothing set it, of an object whose class has a type for
        /// the parameter: that type's default. Null (nothing known) where the member's type is no parameter, or the class
        /// has none for it; and where the default is the null its type says it never is.
        /// </summary>
        private static KExpr DefaultHeld(INamedTypeSymbol own, ISymbol member)
        {
            var held = FieldType(member);
            var actual = own.GetMembers(member.Name).FirstOrDefault(x => x.Kind == member.Kind) switch
            {
                IFieldSymbol f => f.Type,
                IPropertySymbol p => p.Type,
                _ => null,
            };
            return !IsTypeParameter(held) || actual == null || IsGenericParameter(actual) || !InSubset(actual) || IsNullable(actual) && NotNullable(actual) ? null
                : Box(Default(actual), held, actual);
        }

        /// <summary>Is an initializer's value its type's default (default, default!, default(T))?</summary>
        private static bool IsDefault(EqualsValueClauseSyntax init)
        {
            var value = init.Value;
            while (value is PostfixUnaryExpressionSyntax { RawKind: (int)Microsoft.CodeAnalysis.CSharp.SyntaxKind.SuppressNullableWarningExpression } sure)
            {
                value = sure.Operand;
            }
            return value is DefaultExpressionSyntax || value.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.DefaultLiteralExpression);
        }

        private KExpr Unknown(ITypeSymbol type)
        {
            var u = Declare("t$" + _temps++, type);
            Emit(KHavoc.Of(u));
            return new KVar(u);
        }

        /// <summary>An initializer's value, where it is run by a constructor nobody wrote: unknown where it doesn't translate.</summary>
        private KExpr InitializerValue(ISymbol member, EqualsValueClauseSyntax init)
        {
            var (model, block, count) = (_model, _block, _block.Stmts.Count);
            try
            {
                _model = init.SyntaxTree == model.SyntaxTree ? model : KernelTypes.TreeModel?.Invoke(init.SyntaxTree) ?? model.Compilation.GetSemanticModel(init.SyntaxTree);
                if (OperationAt(init) is ISymbolInitializerOperation op)
                {
                    return Expr(op.Value);
                }
            }
            catch (NotTranslated) when (_block == block)
            {
                _block.Stmts.RemoveRange(count, _block.Stmts.Count - count);
            }
            finally
            {
                _model = model;
            }
            return Unknown(FieldType(member));
        }

        private void TupleDeconstruction(IDeconstructionAssignmentOperation d, List<IOperation> places)
        {
            var target = d.Target is IDeclarationExpressionOperation declared ? declared.Expression : d.Target;
            var temps = new List<string>();
            AssignTo(
                target,
                () =>
                {
                    var items = Unconverted(d.Value) is ITupleOperation lit && lit.Elements.Length == places.Count ? Operands(lit.Elements.ToArray()) : null;
                    KExpr whole = items == null ? Once(Declare("t$" + _temps++, d.Value.Type), Expr(d.Value)) : null;
                    var types = items != null ? ((ITupleOperation)Unconverted(d.Value)).Elements.Select(e => e.Type).ToList()
                        : ((INamedTypeSymbol)d.Value.Type).TupleElements.Select(f => f.Type).ToList();
                    // (all read before any is assigned: (a, b) = (b, a))
                    for (int k = 0; k < places.Count; k++)
                    {
                        temps.Add(places[k] is IDiscardOperation ? null : Declare("t$" + _temps++, places[k].Type));
                        if (temps[k] != null)
                        {
                            Emit(KAssign.Of(temps[k], AsPlace(items != null ? items[k] : Read(TupleItem(whole, d.Value.Type, k), types[k]), types[k], places[k].Type)));
                        }
                    }
                    return whole;
                },
                _ =>
                {
                    for (int k = 0; k < places.Count; k++)
                    {
                        if (temps[k] != null)
                        {
                            Assign(places[k], new KVar(temps[k]));
                        }
                    }
                });
        }

        /// <summary>An element's value as the type of the place it is written to: the implicit conversion C# makes of it there.</summary>
        private KExpr AsPlace(KExpr v, ITypeSymbol from, ITypeSymbol to)
        {
            if (from == null)
            {
                return KLit.Null;
            }
            var c = Microsoft.CodeAnalysis.CSharp.CSharpExtensions.ClassifyConversion(_model.Compilation, from, to);
            if (c.IsIdentity || c.IsImplicit && !c.IsUserDefined && (IsIntegral(from) && IsIntegral(to) || c.IsReference && IsRef(from) && IsRef(to) && !IsCollectionInterface(to)))
            {
                return v;
            }
            if (c.IsImplicit && !c.IsUserDefined && IsNullableValue(to))
            {
                bool Fits(ITypeSymbol t) => SymbolEqualityComparer.Default.Equals(t, Underlying(to)) || IsIntegral(t) && IsIntegral(Underlying(to));
                if (!IsNullableValue(from) && Fits(from))
                {
                    return NullableOf(v, to);
                }
                if (IsNullableValue(from) && Fits(Underlying(from)))
                {
                    return Ite(IsNull(v), KLit.Null, NullableOf(NullableValue(v, from), to));
                }
            }
            throw new NotTranslated("a conversion of " + from + " to " + to + " in a deconstruction");
        }

        private void DataDeconstruction(IDeconstructionAssignmentOperation dc, List<ILocalSymbol> parts)
        {
            // (the synthesized Deconstruct: the property of each of the primary constructor's parameters, in their order)
            var fields = DataTypes.PrimaryConstructor((INamedTypeSymbol)dc.Value.Type)?.Parameters
                .Select(p => DataTypes.PositionalProperty((INamedTypeSymbol)dc.Value.Type, p.Ordinal)).ToList();
            if (fields == null || fields.Count != parts.Count || fields.Any(f => f == null))
            {
                throw new NotTranslated("a deconstruction of another shape");
            }
            if (IsPackage(dc.Value.Type))
            {
                CheckPackage(dc.Value.Type);
            }
            Data(dc.Value.Type);
            var whole = Declare("t$" + _temps++, dc.Value.Type);
            Emit(KAssign.Of(whole, Expr(dc.Value)));
            for (int k = 0; k < parts.Count; k++)
            {
                if (parts[k] == null)
                {
                    continue;
                }
                var field = fields[k];
                KExpr read = new KDataField
                {
                    Function = FieldFunction(field),
                    Value = new KVar(whole),
                    At = dc.Value.Syntax,
                    ValueAt = dc.Value.Syntax,
                    Struct = dc.Value.Type.IsValueType,
                };
                read = Unbox(read, field.OriginalDefinition.Type, parts[k].Type);
                var local = Declare(parts[k], parts[k].Type);
                Emit(KAssign.Of(local, read));
                if (IsView(parts[k].Type))
                {
                    Emit(new KOwn
                    {
                        Kind = "unpack",
                        Obj = new KVar(local),
                        Type = ViewOf(parts[k].Type),
                        At = dc.Syntax,
                    });
                }
                else if (MathTypes.SaysNotNull(field.Type))
                {
                    Emit(KAssume.Of(NoNulls(new KVar(local), field.Type), Why.Invariant));
                }
                if (HasInvariants(parts[k].Type))
                {
                    AssumeValid(new KVar(local), parts[k].Type);
                }
            }
            return;
        }

        /// <summary>A value defined where cond holds: in code, checked there (id); in a specification, needed for it to be well-defined.</summary>
        private KExpr Defined(KExpr cond, KExpr value, string id, SyntaxNode at, string message, bool inSpec)
        {
            if (inSpec)
            {
                return new KOp("$need", cond, value);
            }
            Emit(KCheck.Of(cond, id, at, message));
            return value;
        }

        /// <summary>A rectangular array's cell: each index within its dimension (CSV1003).</summary>
        private KExpr MultiIndices(KExpr a, List<KExpr> ix, SyntaxNode at, KExpr cell, bool inSpec)
        {
            KExpr all = KLit.True;
            for (int d = 0; d < ix.Count; d++)
            {
                var within = AndAlso(Le(KLit.Zero, ix[d]), Lt(ix[d], new KOp("$dim", a, KLit.Of(d))));
                // (null first: a null array's check is its own)
                var cond = OrElse(IsNull(a), within);
                if (inSpec)
                {
                    all = AndAlso(all, cond);
                }
                else
                {
                    Emit(KCheck.Of(cond, "CSV1003", at, $"index {d} in '{at}' might be out of range"));
                }
            }
            return inSpec ? new KOp("$need", all, cell) : cell;
        }

        /// <summary>A member of a struct value (a field, an auto-property): the value, and the member's element; else null.</summary>
        private static (IOperation, int)? StructMember(IOperation e) => e switch
        {
            IFieldReferenceOperation { Instance: { Type: var t } i } f when IsStruct(t) && StructIndex(t, f.Field) is int k && k >= 0 => (i, k),
            IPropertyReferenceOperation { Instance: { Type: var t } i, Arguments.Length: 0 } p when IsStruct(t) && StructIndex(t, p.Property) is int k && k >= 0 => (i, k),
            _ => null,
        };

        /// <summary>A struct's member written: the value it's in made anew, of the others and this one, and written where it is.</summary>
        private void StructWrite(IOperation whole, int k, KExpr value)
        {
            // (in an array's cell, which a sequence made of the array may be read through: what is written holds no null)
            var member = StructFields(whole.Type)[k].Type;
            if (MathTypes.SaysNotNull(member) && InCell(whole))
            {
                value = Hoisted(value, member);
                Emit(KCheck.Of(NoNulls(value, member), "CSV1014", whole.Syntax.Parent ?? whole.Syntax, $"'{whole.Syntax.Parent ?? whole.Syntax}' might store null, but its type is not nullable"));
            }
            var was = Expr(whole);
            var parts = StructFields(whole.Type).Select((f, j) => j == k ? value : TupleItem(was, whole.Type, j)).ToArray();
            StructWritten(whole, MakeTuple(whole.Type, parts));
        }

        private static bool InCell(IOperation place) => place is IArrayElementReferenceOperation || StructMember(place) is var (of, _) && InCell(of);

        /// <summary>The struct in a cell is being written for one member of it (StructWritten).</summary>
        private bool _member;

        /// <summary>A public field of a library's struct (Vector3's X), as its definition has it; null of any other field.</summary>
        private static IFieldSymbol LibraryStructField(IFieldReferenceOperation f) =>
            !f.Field.IsStatic && f.Instance != null && IsLibraryStruct(f.Field.ContainingType) && f.Field.RefKind == RefKind.None && InSubset(f.Field.Type) ? f.Field : null;

        /// <summary>
        /// A library struct's field of a value of it: a function of the value, as a [Model] of it is ($field.S.X), for all of
        /// its type arguments (a T's a box). A value of the field's type; of a reference, whether it is null isn't known,
        /// as default(S) has it null whatever the type says.
        /// </summary>
        private KExpr LibraryFieldOf(KExpr value, IFieldSymbol field)
        {
            var of = field.OriginalDefinition;
            var name = "$field." + Ident(of.ContainingType.ToDisplayString() + "." + of.Name);
            _p.AddFunction($"function {name}(x: Ref): {TypeOf(of.Type)};");
            if (RangeWithin(of.Type) is var (lo, hi))
            {
                _p.AddFunction($"axiom (forall x: Ref :: {{ {name}(x) }} {lo} <= {name}(x) && {name}(x) <= {hi});");
            }
            return Unbox(new KOp(name, value), of.Type, field.Type);
        }

        /// <summary>
        /// A library struct's field written: a value of the struct whose field is this and whose other public fields are as
        /// they were. What its models and its members say of it isn't known, as they may be of any of its fields.
        /// </summary>
        private void LibraryFieldWrite(IFieldReferenceOperation target, IFieldSymbol field, KExpr value)
        {
            var was = Declare("t$" + _temps++, target.Instance.Type);
            Emit(KAssign.Of(was, Expr(target.Instance)));
            var given = Declare("t$" + _temps++, field.Type);
            Emit(KAssign.Of(given, value));
            var now = Declare("t$" + _temps++, target.Instance.Type);
            Emit(KHavoc.Of(now));
            Emit(KAssume.Of(NotNull(new KVar(now)), Why.Library));
            foreach (var f in field.ContainingType.GetMembers().OfType<IFieldSymbol>().Where(f => !f.IsStatic && f.DeclaredAccessibility == Accessibility.Public && f.RefKind == RefKind.None && InSubset(f.Type)))
            {
                Emit(KAssume.Of(Eq(LibraryFieldOf(new KVar(now), f), SymbolEqualityComparer.Default.Equals(f, field) ? new KVar(given) : LibraryFieldOf(new KVar(was), f)), Why.Library));
            }
            StructWritten(target.Instance, new KVar(now));
        }

        /// <summary>A struct's new value, written where the value it is made of was: a variable, an array's cell, a struct around it.</summary>
        private void StructWritten(IOperation whole, KExpr now)
        {
            switch (whole)
            {
                case IInstanceReferenceOperation when _p.StructThis:
                    Emit(KAssign.Of("this", now));
                    return;
                case IInstanceReferenceOperation:
                    Emit(KCheck.Of(
                        KLit.False,
                        "CSV1901",
                        whole.Syntax.Parent ?? whole.Syntax,
                        notAssumedAfter: true,
                        message: $"a struct's method that writes its own members is not supported: make it return a new value"));
                    return;
                case IFlowCaptureReferenceOperation c:
                    Emit(KAssign.Of(Capture(c.Id, c.Type), now));
                    return;
                // (a struct in a class's field isn't written in place)
                case IFieldReferenceOperation or IPropertyReferenceOperation when StructMember(whole) is null && !(whole is IFieldReferenceOperation lib && LibraryStructField(lib) != null):
                    Emit(KCheck.Of(
                        KLit.False,
                        "CSV1901",
                        whole.Syntax.Parent ?? whole.Syntax,
                        notAssumedAfter: true,
                        message: $"writing a member of the struct in '{whole.Syntax}' in place is not supported: assign the whole struct"));
                    return;
                case IParameterReferenceOperation { Parameter.RefKind: RefKind.None } p when !_assigned.ContainsKey(p.Parameter): throw new NotTranslated("a struct parameter written");
                default:
                    _member = true;
                    try
                    {
                        Assign(whole, now);
                    }
                    finally
                    {
                        _member = false;
                    }
                    return;
            }
        }

        private void Assign(IOperation target, KExpr value)
        {
            if (IsDynamicOperation(target))
            {
                DynamicAssign(target);
                return;
            }
            if (StructMember(target) is (IOperation sw, int sk))
            {
                StructWrite(sw, sk, value);
                return;
            }
            if (target is IFieldReferenceOperation lf && LibraryStructField(lf) is IFieldSymbol lff)
            {
                LibraryFieldWrite(lf, lff, value);
                return;
            }
            if (SpanAssign(target, value))
            {
                return;
            }
            // (EF's Entry(o).State = s)
            if (TrackerAssign(target, value))
            {
                return;
            }
            // (l[i] = v through IList: by what the object is)
            if (IfcIndexerWrite(target, value))
            {
                return;
            }
            if (target is ILocalReferenceOperation { Local: var rw } && _refAlias.TryGetValue(rw, out var wa))
            {
                if (wa.Var != null)
                {
                    Emit(KAssign.Of(wa.Var, value));
                }
                else
                {
                    HeldCell(wa.Array, target.Syntax, write: true);
                    Emit(wa.Write(value, target.Syntax));
                }
                return;
            }
            switch (target)
            {
                // (a view moved from one variable to another: its permission is its object's, so it goes along; the
                // linearity analyzer sees that the variable it overwrites held none)
                case ILocalReferenceOperation l when IsView(l.Local.Type) && l.Local.RefKind == RefKind.None:
                    Emit(KAssign.Of(Declare(l.Local, l.Local.Type), value));
                    return;
                case ILocalReferenceOperation l when IsView(l.Local.Type) || IsShare(l.Local.Type):
                    throw new NotTranslated("a view moved from one variable to another");
                case ILocalReferenceOperation l when InSubset(l.Local.Type) && l.Local.RefKind == RefKind.None:
                {
                    // (a local of non-nullable type: each write is checked, so it stays not null)
                    bool nonNull = IsNullable(l.Local.Type) && NotNullable(l.Local.Type);
                    Emit(KAssign.Of(
                        Declare(l.Local, l.Local.Type),
                        value,
                        notNullAt: nonNull ? l.Syntax.Parent ?? l.Syntax : null,
                        notNullName: l.Local.Name));
                    return;
                }
                // (a list's indexer: its stub's setter)
                case IPropertyReferenceOperation ls when IsCollection(ls.Instance?.Type) && ls.Property.SetMethod != null:
                    Invoke(ls.Property.SetMethod, ls.Instance, ls.Arguments, ls.Syntax, value);
                    return;
                // (a library object's property with a stub for its setter: a call of it)
                case IPropertyReferenceOperation sls when sls.Property.DeclaringSyntaxReferences.Length == 0 && sls.Property.SetMethod != null && sls.Instance != null && LibraryStub(sls.Property.SetMethod.OriginalDefinition):
                    Invoke(sls.Property.SetMethod, sls.Instance, sls.Arguments, sls.Syntax, value);
                    return;
                // (a library object's indexer or property set, ConcurrentDictionary's d[k] = v: its receiver not null; what it
                // changes isn't the program's, so nothing known changes; reading it back is a library's read, not known)
                case IPropertyReferenceOperation lps when lps.Property.DeclaringSyntaxReferences.Length == 0 && lps.Property.SetMethod != null && lps.Instance != null &&
                                                         IsLibraryObject(lps.Instance.Type) && !IsCollection(lps.Instance.Type) && InSubset(lps.Instance.Type) &&
                                                         !(_contractOf?.Invoke(lps.Property.SetMethod) is Contract lpc && (lpc.IsStub || lpc.Header != null)) && KernelTypes.MayWriteHeap != null && !KernelTypes.MayWriteHeap(lps.Property.SetMethod) &&
                                                         lps.Arguments.All(a => InSubset(a.Value.Type)):
                {
                    var recv = Expr(Unconverted(lps.Instance));
                    Emit(KCheck.Of(NotNull(recv), "CSV1013", lps.Instance.Syntax, $"'{lps.Instance.Syntax}' might be null in '{lps.Syntax}'"));
                    foreach (var a in lps.Arguments.OrderBy(a => a.Parameter.Ordinal))
                    {
                        Evaluate(a.Value);
                    }
                    return;
                }
                // (a library struct's property: the struct is another value after)
                case IPropertyReferenceOperation lsp when lsp.Property.DeclaringSyntaxReferences.Length == 0 && lsp.Property.SetMethod != null && lsp.Instance != null && IsLibraryStruct(lsp.Instance.Type) &&
                                                         KernelTypes.HandsOver?.Invoke(lsp.Property.Type) == false && lsp.Arguments.Length == 0:
                    MayThrow();
                    Assign(lsp.Instance, Unknown(lsp.Instance.Type));
                    return;
                case IFlowCaptureReferenceOperation made when IsLibraryStruct(made.Type):
                    Emit(KAssign.Of(Capture(made.Id, made.Type), value));
                    return;
                // (a library's property whose setter may run code of the program's, an interface's: a call of it)
                case IPropertyReferenceOperation lip when lip.Property.DeclaringSyntaxReferences.Length == 0 && lip.Property.SetMethod != null && lip.Instance != null &&
                                                         (IsLibraryObject(lip.Instance.Type) || IsLibraryInterface(lip.Instance.Type)) && InSubset(lip.Instance.Type) &&
                                                         _contractOf?.Invoke(lip.Property.SetMethod) is not ({ IsStub: true } or { Header: not null }) && lip.Arguments.All(a => InSubset(a.Value.Type)):
                {
                    var on = Expr(Unconverted(lip.Instance));
                    Emit(KCheck.Of(NotNull(on), "CSV1013", lip.Instance.Syntax, $"'{lip.Instance.Syntax}' might be null in '{lip.Syntax}'"));
                    foreach (var a in lip.Arguments.OrderBy(a => a.Parameter.Ordinal))
                    {
                        Evaluate(a.Value);
                    }
                    _p.HavocsAll = true;
                    _p.CallsDelegates = true;
                    Emit(new KHavocAll { At = lip.Syntax });
                    MayThrow();
                    return;
                }
                // (a data value's field set by an object initializer or a with expression, on the value it makes: that value
                // made again, the field replaced)
                case IPropertyReferenceOperation { Instance: IFlowCaptureReferenceOperation dcr } dfp when IsData(dcr.Type) && DataTypes.IsDataField(dfp.Property.OriginalDefinition):
                {
                    var made = Capture(dcr.Id, dcr.Type);
                    var prop = dfp.Property.OriginalDefinition;
                    if (MathTypes.SaysNotNull(prop.Type))
                    {
                        Emit(KCheck.Of(NoNulls(value, prop.Type), "CSV1014", dfp.Syntax.Parent ?? dfp.Syntax, $"'{dfp.Syntax.Parent ?? dfp.Syntax}' might be null, but property '{prop.Name}' is not nullable"));
                    }
                    // (its constructor's arguments, each read back from the field that holds it: a value of the case only
                    // where every field is such a one, else the copy is a value no construction gives)
                    var type = (INamedTypeSymbol)dcr.Type;
                    var holders = DataTypes.Constructor(type)?.Parameters.Select(p => KernelTypes.Data.Holder(type, p)).Concat(DataTypes.InitFields(type)).ToList();
                    if (holders == null || holders.Any(h => h == null) || holders.Count != KernelTypes.Data.Fields(type).Count)
                    {
                        throw new NotTranslated($"a copy of a {type.Name} with '{prop.Name}' set: a field of it isn't a parameter of its constructor as given");
                    }
                    var fields = holders.Select(f => SymbolEqualityComparer.Default.Equals(f, prop) ? Box(value, prop.Type, dfp.Property.Type) : (KExpr)new KOp(FieldFunction(f), new KVar(made)));
                    Emit(KAssign.Of(made, new KOp(CaseName(type), fields.ToArray())));
                    return;
                }
                // (a computed property: its setter, called with the value)
                case IPropertyReferenceOperation sp when IsComputed(sp.Property) && sp.Property.SetMethod != null:
                    Invoke(sp.Property.SetMethod, sp.Instance, sp.Arguments, sp.Syntax, value);
                    return;
                // (a static readonly field the kernel doesn't have, set where it's initialized: its value, not kept)
                case IFieldReferenceOperation { Field: { IsStatic: true, IsReadOnly: true } srw } sr when StaticReadonly(srw) != null:
                    NotNullSet(srw, value, sr.Syntax);
                    return;
                case IPropertyReferenceOperation { Property: { IsStatic: true } spw } sp1 when StaticReadonly(spw) != null:
                    NotNullSet(spw, value, sp1.Syntax);
                    return;
                case IFieldReferenceOperation _: case IPropertyReferenceOperation _:
                {
                    var (field, instance, onThis, instanceAt) = FieldOf(target);
                    if (SpecSymbols.IsOwnsField(field))
                    {
                        Emit(KCheck.Of(
                            KLit.False,
                            "CSV1016",
                            target.Syntax,
                            notAssumedAfter: true,
                            message: $"'{target.Syntax}': an [Owns] field changes hands only through Own.Take and Own.Give"));
                    }
                    if (Atomics.IsAtomic(field) && !(_p.IsCtor && onThis) && !(target.Syntax.Parent is InitializerExpressionSyntax))
                    {
                        value = AtomicWrite(field, instance, onThis, value, target.Syntax);
                    }
                    // (a generic class's field of T holds a box: Box<int>'s Item, written an int)
                    Emit(new KFieldStore
                    {
                        Field = field,
                        Instance = instance,
                        OnThis = onThis,
                        Value = Box(value, FieldType(field), target.Type),
                        At = target.Syntax,
                        InstanceAt = instanceAt,
                    });
                    // (an entity's column written: modified, for a context tracking it unchanged)
                    TrackerFieldWrite(field, instance, (target as IMemberReferenceOperation)?.Instance?.Type, target.Syntax, onThis && _p.IsCtor);
                    return;
                }
                case IArrayElementReferenceOperation me when IsMultiArray(me.ArrayReference.Type) && me.Indices.Length == ((IArrayTypeSymbol)me.ArrayReference.Type).Rank:
                {
                    var v = Operands(new[] { me.ArrayReference }.Concat(me.Indices).ToArray());
                    var ix = v.Skip(1).ToList();
                    MultiIndices(v[0], ix, me.Syntax, null, inSpec: false);
                    Emit(new KStore
                    {
                        Unchecked = true,
                        Array = v[0],
                        Index = CellOf(ix),
                        Value = value,
                        Member = _member,
                        ArrayType = me.ArrayReference.Type,
                        At = me.Syntax,
                        ArrayAt = me.ArrayReference.Syntax,
                    });
                    return;
                }
                case IArrayElementReferenceOperation e when IsArray(e.ArrayReference.Type) && e.Indices.Length == 1:
                {
                    var v = Operands(e.ArrayReference, e.Indices[0]);
                    HeldCell(v[0], e.Syntax, write: true);
                    Emit(new KStore
                    {
                        Array = v[0],
                        Index = v[1],
                        Value = value,
                        Member = _member,
                        ArrayType = e.ArrayReference.Type,
                        At = e.Syntax,
                        ArrayAt = e.ArrayReference.Syntax,
                    });
                    return;
                }
                case IParameterReferenceOperation p when p.Parameter.RefKind is RefKind.Ref or RefKind.Out && InSubset(p.Parameter.Type) && !IsShare(p.Parameter.Type):
                {
                    // (it may be an array's cell: no null is written there, even for a while)
                    if (p.Parameter.RefKind == RefKind.Ref && !_member && MathTypes.SaysNotNull(p.Parameter.Type))
                    {
                        value = Hoisted(value, p.Parameter.Type);
                        Emit(KCheck.Of(NoNulls(value, p.Parameter.Type), "CSV1014", p.Syntax.Parent ?? p.Syntax, $"'{p.Syntax.Parent ?? p.Syntax}' might store null, but '{p.Parameter.Name}' is not nullable"));
                    }
                    Emit(KAssign.Of(Local(p.Parameter), value));
                    return;
                }
                case IParameterReferenceOperation ap when _assigned.TryGetValue(ap.Parameter, out var apLocal):
                    Emit(KAssign.Of(apLocal, value));
                    return;
                case IParameterReferenceOperation: throw new NotTranslated("an assignment to a parameter");
                case IFlowCaptureReferenceOperation cr when _lvalues.TryGetValue(cr.Id, out var lv):
                    Assign(lv, value);
                    return;
                // (a part that is itself taken apart, (a, (b, c)) = t: each of its elements, of the value kept)
                case ITupleOperation nested when IsTuple(nested.Type) && value is KVar:
                    for (int k = 0; k < nested.Elements.Length; k++)
                    {
                        Assign(nested.Elements[k], Read(TupleItem(value, nested.Type, k), PartsOf(nested.Type)[k]));
                    }
                    return;
                case IDeclarationExpressionOperation declared:
                    Assign(declared.Expression, value);
                    return;
                // (_ = e: e evaluated, and dropped)
                case IDiscardOperation:
                    Emit(new KEval { Value = value });
                    return;
                default: throw new NotTranslated("an assignment to " + target.Kind + " '" + target.Syntax + "'");
            }
        }

        private void Branch(BasicBlock b)
        {
            var fall = b.FallThroughSuccessor;
            string then = KBlock.Start(b.Ordinal) + "$then", otherwise = KBlock.Start(b.Ordinal) + "$else";
            if (b.ConditionalSuccessor != null)
            {
                bool inSpec = InSpec(b.BranchValue?.Syntax);
                KExpr cond = null;
                if (!inSpec)
                {
                    // (evaluated once, here: each way assumes it, or its negation)
                    var c = Expr(b.BranchValue);
                    var name = Declare($"g${b.Ordinal}", _model.Compilation.GetSpecialType(SpecialType.System_Boolean));
                    Emit(KAssign.Of(name, c));
                    cond = b.ConditionKind == ControlFlowConditionKind.WhenTrue ? new KVar(name) : Not(new KVar(name));
                }
                _block.Jump = new KGoto(then, otherwise);
                var thenBlock = KBlock.Of(then, b.Ordinal);
                var elseBlock = KBlock.Of(otherwise, b.Ordinal);
                if (cond != null)
                {
                    thenBlock.AddStmt(KAssume.Of(cond, Why.Path));
                    elseBlock.AddStmt(KAssume.Of(Not(cond), Why.Path));
                }
                // (the C# condition is true on the then edge when it jumps on true)
                if (b.ConditionKind == ControlFlowConditionKind.WhenTrue)
                {
                    FlagTakenOn(b, thenBlock, elseBlock);
                }
                else
                {
                    FlagTakenOn(b, elseBlock, thenBlock);
                }
                _p.AddBlock(thenBlock);
                _p.AddBlock(elseBlock);
                _block = thenBlock;
                WayOut(b, b.ConditionalSuccessor, value: null);
                _block = elseBlock;
                WayOut(b, fall, value: null);
                return;
            }
            if (fall?.Semantics == ControlFlowBranchSemantics.Return && b.BranchValue != null)
            {
                Emit(KAssign.Of("result", Expr(b.BranchValue)));
                HelperCandidates(b.BranchValue);
                CountCandidates(b.BranchValue);
                KindCandidate(b.BranchValue);
                HeldCandidate(b.BranchValue);
                FilledCandidate(b.BranchValue);
            }
            WayOut(b, fall, b.BranchValue);
        }

        /// <summary>The way out of a block by one of its branches, from the code so far (a value: what the branch throws).</summary>
        private void WayOut(BasicBlock b, ControlFlowBranch branch, IOperation value)
        {
            if (branch?.Semantics == ControlFlowBranchSemantics.Throw || branch?.Semantics == ControlFlowBranchSemantics.Rethrow)
            {
                // (a path that throws need not meet the postcondition: it ends, or, where exceptions are seen, goes to the
                // handlers; a rethrow, past this try's)
                // (the throw the compiler adds to a switch expression, for a value no arm matches: the switch must cover
                // every value it gets, a failure the program didn't write)
                if (branch.Semantics == ControlFlowBranchSemantics.Throw && value?.Syntax is Microsoft.CodeAnalysis.CSharp.Syntax.SwitchExpressionSyntax missed &&
                    !InSpec(missed) && !(_p.Ghost || _contract.IsPure && !_contract.InferredPure || _contract.IsLemma))
                {
                    Emit(KCheck.Of(
                        KLit.False,
                        "CSV1022",
                        missed,
                        $"switch expression '{missed.GoverningExpression} switch' might not cover every value: it would throw SwitchExpressionException"));
                    _block.Jump = new KStop();
                    return;
                }
                var target = ThrowTarget(b.EnclosingRegion);
                // (throw; in a handler: what it caught, whatever was thrown and caught in it since)
                if (branch.Semantics == ControlFlowBranchSemantics.Rethrow && target != null)
                {
                    Rethrown(b.EnclosingRegion);
                }
                // (a proof may not escape its obligations by throwing; a function may, where its body is its definition:
                // there it isn't defined (Partial), and what it throws no try of its own catches)
                if ((_p.Ghost || _contract.IsPure || _contract.IsLemma) && !(_p.Partial && !_p.Ghost && TryOf(b.EnclosingRegion) == null))
                {
                    Emit(KCheck.Of(
                        KLit.False,
                        "CSV1011",
                        value?.Syntax ?? b.Operations.LastOrDefault()?.Syntax ?? _decl,
                        "a lemma or [Pure] function must not throw"));
                }
                if (branch.Semantics == ControlFlowBranchSemantics.Throw && value != null)
                {
                    Emit(new KThrow
                    {
                        Value = Expr(value),
                        Seen = target != null,
                        At = value.Syntax,
                    });
                }
                _block.Jump = target == null ? new KStop() : new KGoto(target);
                return;
            }
            // (a return: every task it started was awaited, else a failure in it would be lost; through a finally, once it's run)
            if (branch?.Destination?.Kind == BasicBlockKind.Exit && !branch.FinallyRegions.Any(f => !_erased.Contains(f.EnclosingRegion)))
            {
                TasksAwaited(_block);
            }
            // (a constructor's end: the invariants of its object's locks hold, before anyone can take them)
            // (a static constructor's: its type's static locks')
            // (not an initializer's: the constructor's body is yet to run)
            if (branch?.Destination?.Kind == BasicBlockKind.Exit && _graphName == "" && (_p.IsCtor || _m.MethodKind == MethodKind.StaticConstructor))
            {
                LockInvariantsEstablished();
                AllSet();
            }
            // (the end of a finally: on to where whatever ran it was going)
            if (branch?.Semantics == ControlFlowBranchSemantics.StructuredExceptionHandling && FinallyOf(b.EnclosingRegion) is ControlFlowRegion fin)
            {
                _finEnds.Add((fin, _block));
                return;
            }
            _block.Jump = Edge(b, branch);
            Next(b, branch?.Destination, _block);
        }

        /// <summary>A constructor's end: the invariants of its object's locks are proved (a static one's: its type's static locks').</summary>
        private void LockInvariantsEstablished()
        {
            foreach (var (lockField, invariant) in KernelTypes.Locks?.InvariantsIn(_m.ContainingType).Where(x => x.lockField.IsStatic == _m.IsStatic).ToArray() ?? new (ISymbol, IMethodSymbol)[0])
            {
                Emit(KCheck.Of(
                    InvariantCall(invariant, _m.IsStatic ? null : new KVar("this")),
                    "CSV1024",
                    _decl,
                    $"the constructor might not establish the invariant of lock '{lockField.Name}'"));
            }
        }

        /// <summary>An edge back to a foreach's head: the next element.</summary>
        private void Next(BasicBlock from, BasicBlock to, KBlock edge)
        {
            if (to != null && _forEachAt.TryGetValue(to.Ordinal, out var fe) && from.Ordinal >= fe.Head)
            {
                if (fe.Stepped || fe.Opaque)
                {
                    NotChanged(fe, edge);
                }
                edge.AddStmt(KAssign.Of(fe.Index, Plus(new KVar(fe.Index), KLit.One)));
            }
        }

        private readonly Dictionary<CaptureId, IOperation> _lvalues = new Dictionary<CaptureId, IOperation>();
    }
}
