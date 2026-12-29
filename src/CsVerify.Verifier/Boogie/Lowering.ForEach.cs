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
    /// <summary>foreach: over arrays and strings by index, collections by their models or enumerators, any IEnumerable; iterators.</summary>
    internal sealed partial class Lowering
    {
        /// <summary>An iterator's caller runs (before its first MoveNext, and between the next): anything may change.</summary>
        private void CallersRun()
        {
            _p.HavocsAll = true;
            _p.CallsDelegates = true;
            // (what the caller does to a collection this enumerates, it does while it enumerates this: its own loop answers for that)
            KeepingVersions(_forEachAt.Values.Where(f => f.Collection == null), () => Emit(new KHavocAll { Callers = true }));
        }

        // ------------------------------------------------------------------ foreach

        /// <summary>A foreach over an array or a string, as C# compiles it: an index from 0 to its length.</summary>
        private sealed class ForEach
        {
            public int Head;
            public string Array, Index;
            /// <summary>An array's or a string's: the variable its length is read into where the loop begins (declared there).</summary>
            public string Length;
            public ITypeSymbol Type, Element;
            public bool String;
            /// <summary>Over a collection (null: an array or a string).</summary>
            public INamedTypeSymbol Collection;
            /// <summary>What that collection is given by.</summary>
            public IOperation Source;
            /// <summary>A list its loop may change: through its enumerator, whose MoveNext checks the list's version (Version, as it was).</summary>
            public string Version;
            /// <summary>Through an enumerator: the collection's Count where the loop began.</summary>
            public string Size0;
            /// <summary>An IEnumerable the kernel doesn't look into: its MoveNext may change anything.</summary>
            public bool Opaque;
            /// <summary>A dictionary's Keys or Values (null: the collection itself), enumerated as the dictionary is; Of, the dictionary.</summary>
            public string View;
            public IOperation Of;
            /// <summary>A LINQ query's (or a group's): what's read where the loop starts (Query, or the group of GroupOf's
            /// variable), into the map Mat of Count elements.</summary>
            public IOperation Query;
            public ILocalSymbol GroupOf;
            public string Mat, Count;
            /// <summary>Its query is read step by step (Lowering.QueryLoops): Steps, what each step reads (null: not known);
            /// whether there is one element for each of the source's; the types of the collections its lambdas give, which it enumerates.</summary>
            public bool Stepped, OneEach;
            public readonly List<ITypeSymbol> InnerOf = new List<ITypeSymbol>();
            /// <summary>For each sequence enumerated that may be any (each gives InnerOf its type): the condition under which it runs no code and reads no other collection.</summary>
            public readonly List<KExpr> Views = new List<KExpr>();
            public Qry Steps;
            /// <summary>The collections it enumerates, which mustn't change while it does.</summary>
            public readonly List<Enumerated> Collections = new List<Enumerated>();
            public SyntaxNode At;
            /// <summary>Any IEnumerable: what is enumerated.</summary>
            public IOperation Sequence;
        }

        /// <summary>The loops whose enumerator's Current was reported as not modeled.</summary>
        private readonly HashSet<SyntaxNode> _currentUnknownAt = new HashSet<SyntaxNode>();
        private readonly Dictionary<CaptureId, ForEach> _forEach = new Dictionary<CaptureId, ForEach>();

        /// <summary>An enumerator as IDisposable, where its type doesn't say it is one (a non-generic IEnumerator): which it is.</summary>
        private readonly Dictionary<CaptureId, IOperation> _asDisposable = new Dictionary<CaptureId, IOperation>();
        private readonly Dictionary<int, ForEach> _forEachAt = new Dictionary<int, ForEach>();
        private readonly Dictionary<ILocalSymbol, ForEach> _forEachOf = new Dictionary<ILocalSymbol, ForEach>(SymbolEqualityComparer.Default);
        /// <summary>The try/finally regions of those loops' enumerators: C# emits neither.</summary>
        private readonly HashSet<ControlFlowRegion> _erased = new HashSet<ControlFlowRegion>();

        private void ForEachLoops(ControlFlowGraph cfg)
        {
            foreach (var fs in _decl.DescendantNodes().OfType<CommonForEachStatementSyntax>())
            {
                if (!(OperationAt(fs) is IForEachLoopOperation fo))
                {
                    continue;
                }
                if (fo.IsAsynchronous)
                {
                    AsyncForEach(fs, fo, cfg);
                    continue;
                }
                var collection = Unconverted(fo.Collection);
                // (a dictionary's Keys or Values: a view of it, enumerated through the dictionary's enumerator, its version checked)
                string view = null;
                if (collection is IPropertyReferenceOperation { Property.Name: "Keys" or "Values" } kv && kv.Instance != null && CollectionKind(kv.Instance.Type) == "Dictionary" && IsCollection(kv.Instance.Type))
                {
                    view = kv.Property.Name;
                    collection = Unconverted(kv.Instance);
                }
                bool isString = IsString(collection.Type);
                bool isCollection = IsCollection(collection.Type);
                // (a LINQ query, or one of its groups: read into a map where the loop starts, then indexed)
                if (!IsArray(collection.Type) && !isString && !isCollection && QueryForEach(fs, fo, cfg, collection))
                {
                    continue;
                }
                // (any other IEnumerable<T>, an iterator's say: an enumerator whose MoveNext may run the program's code,
                // whose contract (the library interface's) says nothing)
                if (!IsArray(collection.Type) && !isString && !isCollection && (IsSequence(collection.Type) || IsSomeArray(collection.Type) || IsArrayOfParameter(collection.Type) || IsSequenceOfParameter(collection.Type)))
                {
                    OpaqueForEach(fs, fo, cfg, collection);
                    continue;
                }
                if (!IsArray(collection.Type) && !isString && !isCollection)
                {
                    continue;
                }
                // (a list: over its model, where the loop changes no list; any other collection, or a list it may change,
                // through its enumerator, whose MoveNext checks the collection's version)
                bool enumerated = isCollection && !(IsList(collection.Type) && ChangesNoList(fs.Statement, QueryList(collection), fs));
                bool pairs = CollectionKind(collection.Type) == "Dictionary" && view == null;
                var element = view != null ? ((INamedTypeSymbol)collection.Type).TypeArguments[view == "Keys" ? 0 : 1]
                            : isString ? _model.Compilation.GetSpecialType(SpecialType.System_Char)
                            : pairs ? fo.Locals.FirstOrDefault()?.Type ?? throw new NotTranslated("a foreach over a dictionary without its variable")
                            : isCollection ? ((INamedTypeSymbol)collection.Type).TypeArguments[0] : ((IArrayTypeSymbol)collection.Type).ElementType;
                if (pairs && !IsPair(element))
                {
                    throw new NotTranslated("a foreach over a dictionary not by its pairs");
                }
                var conv = Microsoft.CodeAnalysis.CSharp.CSharpExtensions.GetForEachStatementInfo(ModelAt(fs), fs).ElementConversion;
                var target = fo.Locals.FirstOrDefault()?.Type;
                if (!(conv.IsIdentity || conv.IsImplicit && conv.IsNumeric && IsIntegral(element) && target != null && IsIntegral(target)))
                {
                    throw new NotTranslated("a foreach's conversion of its elements");
                }
                var capture = cfg.Blocks.SelectMany(b => b.Operations).OfType<IFlowCaptureOperation>()
                    .FirstOrDefault(c => c.Syntax == fs.Expression && c.Value is IInvocationOperation gi && gi.TargetMethod.Name == "GetEnumerator");
                var head = capture == null ? null : cfg.Blocks.FirstOrDefault(b => b.BranchValue is IInvocationOperation mn && mn.TargetMethod.Name == "MoveNext" &&
                                                                                   mn.Instance is IFlowCaptureReferenceOperation r && r.Id.Equals(capture.Id));
                if (head == null)
                {
                    throw new NotTranslated("a foreach without its enumerator");
                }
                var n = _forEachAt.Count;
                var fe = new ForEach
                {
                    Head = head.Ordinal,
                    Array = Declare($"fe${n}$a", collection.Type),
                    Length = $"fe${n}$n",
                    Index = Declare($"fe${n}$i", _model.Compilation.GetSpecialType(SpecialType.System_Int32)),
                    Type = collection.Type,
                    Element = element,
                    String = isString,
                    At = fs.Expression,
                    Collection = isCollection ? (INamedTypeSymbol)collection.Type : null,
                    Source = collection,
                    View = view,
                    Of = view != null ? collection : null,
                };
                if (isCollection)
                {
                    foreach (var model in ModelsOf(fe.Collection))
                    {
                        _p.Models[model.Name] = model;
                    }
                }
                if (enumerated)
                {
                    fe.Version = Declare($"fe${n}$v", _model.Compilation.GetSpecialType(SpecialType.System_Int32));
                }
                if (enumerated && ModelOf("Size", fe.Collection) != null)
                {
                    fe.Size0 = Declare($"fe${n}$c", _model.Compilation.GetSpecialType(SpecialType.System_Int32));
                }
                _forEach[capture.Id] = fe;
                _forEachAt[head.Ordinal] = fe;
                foreach (var l in fo.Locals)
                {
                    _forEachOf[l] = fe;
                }
                for (var region = head.EnclosingRegion; region != null; region = region.EnclosingRegion)
                {
                    if (region.Kind == ControlFlowRegionKind.Try && region.EnclosingRegion?.Kind == ControlFlowRegionKind.TryAndFinally)
                    {
                        _erased.Add(region.EnclosingRegion);
                        break;
                    }
                }
            }
        }

        /// <summary>
        /// foreach over an IEnumerable&lt;T&gt; the kernel doesn't look into (an iterator's): the sequence evaluated once (a
        /// null one throws), each MoveNext code that may change anything and whose answer isn't known, each element a
        /// value of its type; Spec.Index counts the edges back to the head.
        /// </summary>
        private void OpaqueForEach(CommonForEachStatementSyntax fs, IForEachLoopOperation fo, ControlFlowGraph cfg, IOperation collection)
        {
            // (of a System.Array: an object, of whatever type)
            var element = IsSomeArray(collection.Type) ? _model.Compilation.GetSpecialType(SpecialType.System_Object).WithNullableAnnotation(NullableAnnotation.Annotated) : collection.Type is IArrayTypeSymbol ofParameter ? ofParameter.ElementType : ((INamedTypeSymbol)collection.Type).TypeArguments[0];
            var target = fo.Locals.FirstOrDefault()?.Type;
            if (target is IDynamicTypeSymbol && element.SpecialType == SpecialType.System_Object)
            {
                target = element;
            }
            // (foreach (var (a, b) in xs): each element taken apart in the body)
            if (fs is ForEachStatementSyntax && target != null && !SymbolEqualityComparer.Default.Equals(target, element))
            {
                throw new NotTranslated("a foreach's conversion of its elements");
            }
            // (its expression, or within it: xs!'s is xs's)
            var capture = cfg.Blocks.SelectMany(b => b.Operations).OfType<IFlowCaptureOperation>()
                .FirstOrDefault(c => fs.Expression.DescendantNodesAndSelf().Contains(c.Syntax) && c.Value is IInvocationOperation gi && gi.TargetMethod.Name == "GetEnumerator");
            var head = capture == null ? null : cfg.Blocks.FirstOrDefault(b => b.BranchValue is IInvocationOperation mn && mn.TargetMethod.Name == "MoveNext" &&
                                                                               mn.Instance is IFlowCaptureReferenceOperation r && r.Id.Equals(capture.Id));
            if (head == null)
            {
                throw new NotTranslated("a foreach without its enumerator");
            }
            var n = _forEachAt.Count;
            var fe = new ForEach
            {
                Head = head.Ordinal,
                Array = Declare($"fe${n}$a", collection.Type),
                Length = $"fe${n}$n",
                Index = Declare($"fe${n}$i", _model.Compilation.GetSpecialType(SpecialType.System_Int32)),
                Type = collection.Type,
                Element = element,
                At = fs.Expression,
                Opaque = true,
                Sequence = collection,
            };
            _forEach[capture.Id] = fe;
            _forEachAt[head.Ordinal] = fe;
            foreach (var l in fo.Locals)
            {
                _forEachOf[l] = fe;
            }
            // (its finally stays: every way out of the loop disposes of the enumerator, which runs an iterator's own finally blocks)
        }

        /// <summary>
        /// At a yield return in a try with a finally: whoever enumerates may stop here, and disposing of the enumerator runs
        /// the finally blocks around it, innermost first, and nothing else of the body.
        /// </summary>
        private void OrDisposed()
        {
            var around = new List<ControlFlowRegion>();
            for (var t = FinallyTryOf(_cfgBlock.EnclosingRegion); t != null; t = FinallyTryOf(t.EnclosingRegion.EnclosingRegion))
            {
                around.Add(FinallyBeside(t));
            }
            if (around.Count == 0)
            {
                return;
            }
            var goesOn = Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Boolean));
            Emit(KHavoc.Of(goesOn));
            Declare("ex$", _model.Compilation.GetTypeByMetadataName("System.Exception"));
            Emit(new KFork { Overflow = new KVar(goesOn), Target = ((KGoto)Unwind(around, new KStop())).Targets[0], Exception = null });
            Emit(KAssume.Of(new KVar(goesOn), Why.Path));
        }

        /// <summary>Explicit enumerators of collections, by their locals: the collection, its version where it was made.</summary>
        private readonly Dictionary<ILocalSymbol, (string Of, string Version, INamedTypeSymbol Type)> _enumerators = new Dictionary<ILocalSymbol, (string, string, INamedTypeSymbol)>(SymbolEqualityComparer.Default);

        /// <summary>await foreach's enumerators, by their captures: the element type, and where the loop's collection is.</summary>
        private readonly Dictionary<CaptureId, (ITypeSymbol Element, SyntaxNode At)> _asyncEach = new Dictionary<CaptureId, (ITypeSymbol, SyntaxNode)>();

        /// <summary>
        /// await foreach over a library's async stream (a channel's ReadAllAsync): each round awaits, as any await does,
        /// and may throw; whether there is another, and what it is, isn't known (not null where its type says so).
        /// The enumerator's DisposeAsync, in the finally C# emits, is left out.
        /// </summary>
        private void AsyncForEach(CommonForEachStatementSyntax fs, IForEachLoopOperation fo, ControlFlowGraph cfg)
        {
            var capture = cfg.Blocks.SelectMany(b => b.Operations).OfType<IFlowCaptureOperation>()
                .FirstOrDefault(c => c.Syntax == fs.Expression && c.Value is IInvocationOperation gi && gi.TargetMethod.Name == "GetAsyncEnumerator");
            if (capture == null)
            {
                throw new NotTranslated("an await foreach without its enumerator");
            }
            var info = Microsoft.CodeAnalysis.CSharp.CSharpExtensions.GetForEachStatementInfo(ModelAt(fs), fs);
            if (!info.ElementConversion.IsIdentity || !InSubset(info.ElementType))
            {
                throw new NotTranslated("an await foreach of " + info.ElementType);
            }
            // (the element as the stream's type has it, nullability and all: a ConfigureAwait's view loses it)
            var element = info.ElementType;
            var src = Unconverted(((IInvocationOperation)capture.Value).Instance ?? ((IInvocationOperation)capture.Value).Arguments.FirstOrDefault()?.Value);
            while (src is IInvocationOperation c && c.TargetMethod.Name is "ConfigureAwait" or "WithCancellation")
            {
                src = Unconverted(c.Instance ?? c.Arguments.First(a => a.Parameter.Ordinal == 0).Value);
            }
            if (src?.Type is INamedTypeSymbol { Name: "IAsyncEnumerable", Arity: 1 } st && SymbolEqualityComparer.Default.Equals(st.TypeArguments[0], element))
            {
                element = st.TypeArguments[0];
            }
            _asyncEach[capture.Id] = (element, fs.Expression);
            var head = cfg.Blocks.FirstOrDefault(b => b.BranchValue != null && b.BranchValue.DescendantsAndSelf().OfType<IInvocationOperation>()
                .Any(mn => mn.TargetMethod.Name == "MoveNextAsync" && mn.Instance is IFlowCaptureReferenceOperation r && r.Id.Equals(capture.Id)));
            for (var region = head?.EnclosingRegion; region != null; region = region.EnclosingRegion)
            {
                if (region.Kind == ControlFlowRegionKind.Try && region.EnclosingRegion?.Kind == ControlFlowRegionKind.TryAndFinally)
                {
                    _erased.Add(region.EnclosingRegion);
                    break;
                }
            }
        }

        /// <summary>The async stream an await foreach enumerates, evaluated: a library's (its receiver not null, CSV1013), through ConfigureAwait and WithCancellation.</summary>
        private void AsyncStream(IInvocationOperation getEnumerator)
        {
            var op = Unconverted(getEnumerator.Instance ?? getEnumerator.Arguments.FirstOrDefault()?.Value);
            while (op is IInvocationOperation c && c.TargetMethod.Name is "ConfigureAwait" or "WithCancellation")
            {
                foreach (var a in c.Arguments.Where(a => a.Parameter.Ordinal > 0 || c.Instance != null))
                {
                    if (InSubset(a.Value.Type))
                    {
                        Evaluate(a.Value);
                    }
                }
                op = Unconverted(c.Instance ?? c.Arguments.First(a => a.Parameter.Ordinal == 0).Value);
            }
            if (op is IInvocationOperation src && src.TargetMethod.DeclaringSyntaxReferences.Length == 0 && !SpecSymbols.IsSpecClass(src.TargetMethod.ContainingType))
            {
                if (src.Instance != null)
                {
                    var recv = Expr(Unconverted(src.Instance));
                    if (!src.Instance.Type.IsValueType)
                    {
                        Emit(KCheck.Of(NotNull(recv), "CSV1013", src.Instance.Syntax, $"'{src.Instance.Syntax}' might be null in '{src.Syntax}'"));
                    }
                }
                foreach (var a in src.Arguments.OrderBy(a => a.Parameter.Ordinal))
                {
                    if (a.Parameter.RefKind != RefKind.None || !InSubset(a.Value.Type))
                    {
                        throw new NotTranslated("an argument of " + src.TargetMethod.Name);
                    }
                    else
                    {
                        Evaluate(a.Value);
                    }
                }
                return;
            }
            throw new NotTranslated("an await foreach over " + op?.Syntax);
        }

        /// <summary>The element a loop is at: a data value is valid, as every one is (not in what its invariant is made of).</summary>
        private KExpr Current(ForEach fe)
        {
            var current = CurrentHeld(fe);
            if (current == null || !HasInvariants(fe.Element) || UnderInvariant?.Invoke(_m) == true)
            {
                return current;
            }
            var e = Declare("t$" + _temps++, fe.Element);
            Emit(KAssign.Of(e, current));
            AssumeValid(new KVar(e), fe.Element);
            return new KVar(e);
        }

        private KExpr CurrentHeld(ForEach fe)
        {
            var current = CurrentCore(fe);
            // (an element of a collection (not an array's, which the heap has) of a non-nullable reference type isn't null, as
            // C#'s nullable analysis has it; the collection's element type says, as a var loop variable is nullable)
            var declared = fe.View == null && CollectionKind(fe.Type) != "Dictionary" ? ElementOf(fe.Type) : null;
            if (current != null && !fe.String && !IsArray(fe.Type) && MathTypes.SaysHeld(declared) && !(fe.Query != null && MayHoldNull(fe.Query)))
            {
                var e = Declare("t$" + _temps++, fe.Element);
                Emit(KAssign.Of(e, current));
                Emit(KAssume.Of(Held(new KVar(e), declared), Why.Stored));
                return new KVar(e);
            }
            return current;
        }

        private KExpr CurrentCore(ForEach fe)
        {
            if (fe.Stepped)
            {
                return CurrentOfQuery(fe);
            }
            if (fe.Mat != null)
            {
                return Sel(fe.Mat, new KVar(fe.Index));
            }
            // (an enumerator the kernel doesn't look into: a value of the element's type, not null where that says so)
            if (fe.Opaque)
            {
                MovedOn(fe);
                var e = Declare("t$" + _temps++, fe.Element);
                Emit(KHavoc.Of(e));
                if (MathTypes.SaysHeld(fe.Element))
                {
                    Emit(KAssume.Of(Held(new KVar(e), fe.Element), Why.Stored));
                }
                return new KVar(e);
            }
            // (an array's element, read where the loop is: as a[i] is, CSV1027 alongside other code)
            if (fe.Version == null && fe.Collection == null && !fe.String)
            {
                HeldCell(new KVar(fe.Array), fe.At, write: false);
            }
            if (fe.Version == null)
            {
                return Read(CurrentOf(fe), fe.Element);
            }
            // (a list's, through its enumerator: MoveNext, which has just returned true, took the element at its index
            // from the list as it is now)
            if (fe.View == null && IsList(fe.Collection))
            {
                return Read(CurrentOf(fe), fe.Element);
            }
            // (through the enumerator: what it gives isn't known; a dictionary's, a pair it has)
            if (_currentUnknownAt.Add(fe.At))
            {
                _p.AddWarning(new VerificationDiagnostic("CSV1900", false, "property 'Current' of Enumerator is not modeled; its value is unknown", fe.At.GetLocation().GetLineSpan()));
            }
            var v = Declare("t$" + _temps++, fe.Element);
            Emit(KHavoc.Of(v));
            if (fe.View == "Keys")
            {
                // (a key it has: never null)
                Emit(KAssume.Of(Sel(ModelOf("Domain", fe.Collection).Name, new KVar(fe.Array), Key(new KVar(v), fe.Element)), Why.Library));
                if (fe.Element.IsReferenceType)
                {
                    Emit(KAssume.Of(NotNull(new KVar(v)), Why.Library));
                }
            }
            // (a value it has: which isn't modeled; of a type not nullable, not null, as what the dictionary was given wasn't)
            else if (fe.View == "Values")
            {
                if (MathTypes.SaysHeld(fe.Element))
                {
                    Emit(KAssume.Of(Held(new KVar(v), fe.Element), Why.Stored));
                }
            }
            else if (CollectionKind(fe.Collection) == "Dictionary")
            {
                var key = Key(Pair(new KVar(v), fe.Element, "Key"), fe.Collection.TypeArguments[0]);
                var value = Pair(new KVar(v), fe.Element, "Value");
                Emit(KAssume.Of(
                AndAlso(Sel(ModelOf("Domain", fe.Collection).Name, new KVar(fe.Array), key),
                             Eq(FromItem(Sel(ModelOf("Entries", fe.Collection).Name, new KVar(fe.Array), key), fe.Collection.TypeArguments[1]), value)), Why.Library));
                // (each checked where it was put there)
                if (MathTypes.SaysHeld(fe.Element))
                {
                    Emit(KAssume.Of(Held(new KVar(v), fe.Element), Why.Stored));
                }
            }
            // (a set's: one of its members, as the version at the start has them, in some order)
            else if (CollectionKind(fe.Collection) == "HashSet")
            {
                Emit(KAssume.Of(Sel(ModelOf("Members", fe.Collection).Name, new KVar(fe.Array), Key(new KVar(v), fe.Element)), Why.Library));
            }
            return new KVar(v);
        }

        /// <summary>A dictionary's pair's Key or Value.</summary>
        private KExpr Pair(KExpr pair, ITypeSymbol type, string member)
        {
            var args = ((INamedTypeSymbol)type).TypeArguments;
            var (k, v) = (Kind(args[0]), Kind(args[1]));
            _p.AddPair((k, v));
            return new KOp(member == "Key" ? "$kvp.Key." + k : "$kvp.Value." + v, pair);
        }

        private static KExpr CurrentOf(ForEach fe) => fe.Collection != null ? ListItem(fe.Collection, new KVar(fe.Array), new KVar(fe.Index)) :
            new KElem
            {
                String = fe.String,
                Array = new KVar(fe.Array),
                Index = new KVar(fe.Index),
                ArrayType = fe.String ? null : fe.Type,
                At = fe.At,
                ArrayAt = fe.At,
            };

        /// <summary>
        /// A loop body that calls nothing that may change a list: only specifications, [Pure] members and lists' [Pure] stubs;
        /// and, over a list a database query made (trackerToo), EF's tracker calls, which change no list but navigations.
        /// </summary>
        private bool ChangesNoList(SyntaxNode body, bool trackerToo = false, CommonForEachStatementSyntax loop = null)
        {
            var ops = body.DescendantNodesAndSelf().Select(n => OperationAt(n)).Where(o => o != null && !InSpec(o.Syntax)).ToList();
            return ops.All(o => ChangesNoList(o, trackerToo, loop));
        }

        private bool ChangesNoList(IOperation o, bool trackerToo, CommonForEachStatementSyntax loop) => o switch
        {
            IInvocationOperation inv => SpecSymbols.IsSpecClass(inv.TargetMethod.ContainingType) || _contractOf?.Invoke(inv.TargetMethod) is Contract c && (c.IsPure || c.IsLemma) ||
                                        trackerToo && TracksOnly(inv) ||
                                        // (an Add to a list the loop builds, not its collection, #129)
                                        loop != null && inv.TargetMethod.Name == "Add" && inv.Instance is ILocalReferenceOperation { Local: var built } && BuiltList(built, loop, _decl) ||
                                        // (a library member of a number, a bool, a char or a string, of such arguments: it reaches no list, #129)
                                        inv.TargetMethod.DeclaringSyntaxReferences.Length == 0 && inv.Instance?.Type is ITypeSymbol it && it.SpecialType != SpecialType.None &&
                                        inv.Arguments.All(a => a.Value.Type is ITypeSymbol at && (Scalar(at) || IsString(at))),
            IObjectCreationOperation oc => !IsCollection(oc.Type) && (oc.Constructor == null || oc.Constructor.DeclaringSyntaxReferences.Length > 0 && _contractOf?.Invoke(oc.Constructor) is Contract cc && cc.IsPure || PositionalRecord(oc.Constructor)),
            IPropertyReferenceOperation pr => !IsCollection(pr.Instance?.Type) || !(pr.Parent is IAssignmentOperation a && a.Target == pr),
            // (the lambda naming an entry's column: an expression tree EF reads)
            IAnonymousFunctionOperation fn => trackerToo && ColumnLambda(fn),
            _ => true,
        };

        /// <summary>
        /// A list a loop builds: a local made a new List where it's declared (before the loop), used only as Add's
        /// receiver in the loop, and after it: not the loop's collection, nor anything another name reaches (#129).
        /// </summary>
        private bool BuiltList(ILocalSymbol l, CommonForEachStatementSyntax loop, SyntaxNode root)
        {
            if (!IsList(l.Type) || l.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is not VariableDeclaratorSyntax d ||
                d.Initializer?.Value is not BaseObjectCreationExpressionSyntax { Initializer: null } made || made.ArgumentList?.Arguments.Count > 0 ||
                d.SpanStart > loop.SpanStart || !root.Span.Contains(d.Span))
            {
                return false;
            }
            foreach (var id in root.DescendantNodes().OfType<IdentifierNameSyntax>().Where(i => i.Identifier.Text == l.Name && SymbolEqualityComparer.Default.Equals(SymbolAt(i).Symbol, l)))
            {
                bool inLoop = loop.Statement.Span.Contains(id.Span);
                bool after = id.SpanStart >= loop.Span.End;
                if (inLoop && !(id.Parent is MemberAccessExpressionSyntax { Name.Identifier.Text: "Add" } ma && ma.Expression == id && ma.Parent is InvocationExpressionSyntax) || !inLoop && !after)
                {
                    return false;
                }
            }
            return true;
        }

        /// <summary>The Adds to a list a loop builds, in its body: as many at most as it adds in a round.</summary>
        private static int AddsTo(ILocalSymbol l, SyntaxNode body, SemanticModel model) =>
            body.DescendantNodes().OfType<InvocationExpressionSyntax>().Count(i => i.Expression is MemberAccessExpressionSyntax { Name.Identifier.Text: "Add", Expression: IdentifierNameSyntax id } &&
                                                                                    SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(id).Symbol, l));

        /// <summary>A positional record's constructor (it sets its properties, and nothing else, where nothing else is declared with a value).</summary>
        private static bool PositionalRecord(IMethodSymbol ctor) =>
            ctor?.ContainingType is { IsRecord: true } r && ctor.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is RecordDeclarationSyntax { ParameterList: not null } rd &&
            !rd.Members.OfType<PropertyDeclarationSyntax>().Any(p => p.Initializer != null || p.ExpressionBody != null) && !rd.Members.OfType<FieldDeclarationSyntax>().Any() &&
            !rd.Members.OfType<ConstructorDeclarationSyntax>().Any();

        /// <summary>
        /// A foreach over a list by its model: each list it builds (BuiltList) has at most k more where it is, k its
        /// Adds in a round, than where it began, as Houdini's candidate (#129: a list made of a query's rows, one a row).
        /// </summary>
        private void BuiltListFacts()
        {
            foreach (var fe in _forEachAt.Values.Where(f => f.Collection != null && f.Mat == null && !f.Opaque && f.View == null))
            {
                if (fe.At.Parent is not CommonForEachStatementSyntax loop)
                {
                    continue;
                }
                var built = loop.Statement.DescendantNodes().OfType<IdentifierNameSyntax>().Select(i => SymbolAt(i).Symbol).OfType<ILocalSymbol>()
                    .Distinct<ILocalSymbol>(SymbolEqualityComparer.Default).Where(l => BuiltList(l, loop, _decl)).ToList();
                // (and the collection, which they aren't, as many as where it began)
                if (built.Count > 0)
                {
                    var was = Declare($"lf${fe.Head}${_entryValues.Count}", _model.Compilation.GetSpecialType(SpecialType.System_Int32));
                    _entryValues.Add((fe.Head, was, LengthOf(fe, true)));
                    if (!_p.Candidates.TryGetValue(fe.Head, out var same))
                    {
                        _p.Candidates[fe.Head] = same = new List<KSpec>();
                    }
                    same.Add(KSpec.Of(Eq(LengthOf(fe, true), new KVar(was)), fe.At));
                }
                foreach (var l in built)
                {
                    var list = new KVar(Declare(l, l.Type));
                    var entry = Declare($"lf${fe.Head}${_entryValues.Count}", _model.Compilation.GetSpecialType(SpecialType.System_Int32));
                    _entryValues.Add((fe.Head, entry, Sel(SizeMap, list)));
                    foreach (var m in ModelsOf((INamedTypeSymbol)l.Type))
                    {
                        _p.Models[m.Name] = m;
                    }
                    var k = AddsTo(l, loop.Statement, ModelAt(loop.Statement));
                    var fact = Le(Sel(SizeMap, list), Plus(new KVar(entry), k == 1 ? new KVar(fe.Index) : Times(KLit.Of(k), new KVar(fe.Index))));
                    if (!_p.Candidates.TryGetValue(fe.Head, out var cands))
                    {
                        _p.Candidates[fe.Head] = cands = new List<KSpec>();
                    }
                    cands.Add(KSpec.Of(fact, fe.At));
                }
            }
        }

        /// <summary>A context's or a set's Add, Attach, Update, Remove (and their Range forms) or Entry.</summary>
        private static bool TracksOnly(IInvocationOperation inv) =>
            KernelTypes.Ef != null && IsEfMethod(inv.TargetMethod) && inv.Instance != null && (KernelTypes.Ef.IsContextType(inv.Instance.Type) || DbSetEntity(inv.Instance.Type) != null) &&
            inv.TargetMethod.Name is "Add" or "AddRange" or "Attach" or "AttachRange" or "Update" or "UpdateRange" or "Remove" or "RemoveRange" or "Entry" ||
            // (an entry's: Property, Reload, a reference and its Load, its values and their SetValues)
            KernelTypes.Ef != null && inv.Instance != null && (IsEntryType(inv.Instance.Type) || IsEfMethod(inv.TargetMethod) && inv.Instance.Type is { Name: "ReferenceEntry" or "PropertyValues" });

        /// <summary>
        /// A list a database query made, which nothing else holds: ToList or ToArray of one (awaited, for the Async
        /// forms), or a local only its declaration sets to one.
        /// </summary>
        private bool QueryList(IOperation op) => QueryListIn(op, 0);

        private bool QueryListIn(IOperation op, int depth)
        {
            op = Unconverted(op);
            // (a private method's parameter it doesn't assign, that each of its calls, in its type, passes one for, #129)
            if (op is IParameterReferenceOperation pr && depth < 3 && pr.Parameter.RefKind == RefKind.None && pr.Parameter.ContainingSymbol is IMethodSymbol { MethodKind: MethodKind.Ordinary } pm &&
                pm.DeclaredAccessibility == Accessibility.Private && !pm.IsVirtual && !pm.IsAbstract && !pm.IsOverride)
            {
                var uses = new List<IInvocationOperation>();
                foreach (var r in pm.ContainingType.DeclaringSyntaxReferences)
                {
                    var node = r.GetSyntax();
                    var model = _model.Compilation.ModelOf(node.SyntaxTree);
                    foreach (var name in node.DescendantNodes().OfType<SimpleNameSyntax>().Where(n => n.Identifier.Text == pm.Name))
                    {
                        if (!SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(name).Symbol?.OriginalDefinition, pm.OriginalDefinition))
                        {
                            continue;
                        }
                        // (only called: not a method group, which could be called with anything)
                        var call = name.Parent is MemberAccessExpressionSyntax ma && ma.Name == name ? ma.Parent : name.Parent;
                        if (call is not InvocationExpressionSyntax || model.GetOperation(call) is not IInvocationOperation inv)
                        {
                            return false;
                        }
                        uses.Add(inv);
                    }
                    if (node.DescendantNodes().OfType<AssignmentExpressionSyntax>().Any(a => SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(a.Left).Symbol, pr.Parameter)))
                    {
                        return false;
                    }
                }
                return uses.Count > 0 && uses.All(u => u.Arguments.FirstOrDefault(a => SymbolEqualityComparer.Default.Equals(a.Parameter?.OriginalDefinition, pr.Parameter.OriginalDefinition)) is { ArgumentKind: ArgumentKind.Explicit } arg &&
                                                       QueryListIn(arg.Value, depth + 1));
            }
            if (op is ILocalReferenceOperation l && Initializer(l) is IOperation init)
            {
                op = Unconverted(init);
            }
            if (op is IAwaitOperation aw)
            {
                op = Unconverted(aw.Operation);
            }
            // (of a query, a helper's parameter's too: a new list, #130)
            return op is IInvocationOperation to && to.TargetMethod.Name is "ToList" or "ToListAsync" or "ToArray" or "ToArrayAsync" &&
                   (DatabaseRoot(to, out _) != null || (to.Instance ?? to.Arguments.OrderBy(a => a.Parameter.Ordinal).FirstOrDefault()?.Value) is IOperation src &&
                    Unconverted(src).Type is ITypeSymbol st && (st.Name == "IQueryable" || st.AllInterfaces.Any(i => i.Name == "IQueryable")));
        }

        /// <summary>The collection's length: an array's or a string's, or a list's Size.</summary>
        private KExpr LengthOf(ForEach fe, bool inSpec = false) => fe.Count != null ? new KVar(fe.Count) : fe.Collection != null
            ? Model("Size", fe.Collection, new KVar(fe.Array))
            : new KLen
            {
                String = fe.String,
                Array = new KVar(fe.Array),
                InSpec = inSpec,
                At = fe.At,
                ArrayAt = fe.At,
            };

        /// <summary>
        /// A foreach over a list of entities, where the method uses a change tracker: that each element not yet reached
        /// that a context tracked where the loop began it still tracks, as Houdini's candidate (#128: removing each row a
        /// tracked query listed changes only that one's state).
        /// </summary>
        private void TrackedForEachFacts()
        {
            if (KernelTypes.Ef == null || _failed == null || !_p.Models.ContainsKey(StateMap))
            {
                return;
            }
            foreach (var fe in _forEachAt.Values.Where(f => f.Collection != null && f.Version == null && f.Mat == null && !f.Opaque && f.View == null &&
                                                            KernelTypes.Ef.EntityOf(f.Element) != null))
            {
                var snap = "fe$st" + _temps++;
                _p.AddLocal(KLocal.Of(snap, _p.Models[StateMap].Type));
                _entryValues.Add((fe.Head, snap, new KVar(StateMap)));
                var c = new KVar("c$fe");
                var j = new KVar("j$fe");
                var elem = ListItem(fe.Collection, new KVar(fe.Array), j);
                var fact = KQuant.ForAll("c$fe", "Ref", KQuant.ForAll("j$fe", "int",
                    Implies(AndAll(new KExpr[] { Le(new KVar(fe.Index), j), Lt(j, LengthOf(fe, true)), Ne(Sel(snap, c, elem), I(EfDetached)) }), Ne(State(c, elem), I(EfDetached)))));
                if (!_p.Candidates.TryGetValue(fe.Head, out var list))
                {
                    _p.Candidates[fe.Head] = list = new List<KSpec>();
                }
                list.Add(KSpec.Of(fact, fe.At));
            }
        }

        /// <summary>A foreach's index stays within its collection: the loop's first invariant (it holds by itself).</summary>
        private void ForEachInvariants()
        {
            foreach (var fe in _forEachAt.Values)
            {
                if (!_p.Invariants.TryGetValue(fe.Head, out var list))
                {
                    _p.Invariants[fe.Head] = list = new List<KSpec>();
                }
                var i = new KVar(fe.Index);
                // (through an enumerator: at most as many as the collection had where the loop began)
                list.Insert(0, KSpec.Of(
                    fe.Opaque || fe.Stepped ? Le(KLit.Zero, i)
                  : fe.Version == null ? AndAlso(Le(KLit.Zero, i), Le(i, LengthOf(fe, true)))
                  : fe.Size0 != null ? AndAlso(Le(KLit.Zero, i), Le(i, new KVar(fe.Size0)))
                  : Le(KLit.Zero, i),
                    fe.At));
            }
        }
    }
}
