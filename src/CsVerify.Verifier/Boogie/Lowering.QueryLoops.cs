using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// A foreach over a query whose body may change what the query has yet to read (QueryLoops): the query read as C#
    /// runs it, a step at each MoveNext. Where the loop starts, its sources and arguments are evaluated, and what a
    /// definition reads before its first element ([Buffers]) is read. At each MoveNext the definitions are run again, in
    /// the state there, for one element: a source gives an element it has now, an If assumes its condition, a lambda is
    /// checked of what it is applied to. What a step doesn't read (an element of the step before, how many a filter has
    /// given) isn't known.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>The loops read step by step, by their heads.</summary>
        private IReadOnlyCollection<int> _stepped = new int[0];

        /// <summary>A program's call of a member with a definition, its arguments evaluated: run at each step.</summary>
        private sealed class QCall : Qry
        {
            public Func<Qry> Run;
            public bool Lags;
        }

        /// <summary>A collection a loop enumerates, where the loop began, and its version when the loop last moved on.</summary>
        private sealed class Enumerated
        {
            /// <summary>A variable: is this the one enumerated? Null: it is.</summary>
            public string Only;
            public KExpr Object;
            public ITypeSymbol Type;
            public string Version;
            /// <summary>The types it may be of (its own; of a lambda's, each it gives); null: any.</summary>
            public List<ITypeSymbol> Of;
        }

        /// <summary>One step's reading of a query.</summary>
        private sealed class QueryStep
        {
            public ForEach Loop;
            /// <summary>How many temporaries there were before it.</summary>
            public int From;
            /// <summary>No lambda is checked (its value is read); nothing is assumed (the length is read).</summary>
            public bool Quiet, Silent;
            /// <summary>A comprehension of an earlier step's element is being made: what it reads isn't read now.</summary>
            public bool Earlier;
            /// <summary>The variables that hold what an earlier step read.</summary>
            public readonly HashSet<string> Stale = new HashSet<string>(StringComparer.Ordinal);
            /// <summary>What was read: a condition, several elements of one, a collection a lambda gave; how many there are at the source.</summary>
            public bool Conditional, Many;
            /// <summary>The collections a lambda gave, by their types.</summary>
            public readonly List<ITypeSymbol> Inner = new List<ITypeSymbol>();
            public KExpr Length;
            public Dictionary<Qry, LSeq> Read = new Dictionary<Qry, LSeq>(ReferenceEqualityComparer.Instance);
            public Dictionary<Qry, KExpr> Counts = new Dictionary<Qry, KExpr>(ReferenceEqualityComparer.Instance);
            public Dictionary<(Qry, string), KExpr> Elements = new Dictionary<(Qry, string), KExpr>();
        }

        private QueryStep _step;

        /// <summary>A definition is being run for a step (not the program's code in a lambda it applies).</summary>
        private bool Stepping => _step != null && !TermOnly;

        /// <summary>The loop whose query's arguments are being evaluated, where it starts.</summary>
        private ForEach _loopStarting;

        /// <summary>The lambdas applied before the first element ([Buffers]), by their bodies.</summary>
        private readonly HashSet<IOperation> _buffered = new HashSet<IOperation>();

        /// <summary>The variables that stand for a sequence a lambda gave at an earlier step.</summary>
        private readonly Dictionary<string, ITypeSymbol> _earlierSequences = new Dictionary<string, ITypeSymbol>(StringComparer.Ordinal);

        /// <summary>The objects a source is of, by its expression: evaluated where the loop started, read again at each step.</summary>
        private Dictionary<SyntaxNode, KExpr> _evaluated;

        /// <summary>The collections being read are enumerated by this loop.</summary>
        private List<Enumerated> _enumerating;

        /// <summary>The source being read is a collection: its elements are its, in whatever state they are read.</summary>
        private bool _ofCollection;

        private static bool Buffers(ISymbol s) => SpecSymbols.HasAttribute(s, "BuffersAttribute");

        /// <summary>
        /// A sequence's object, evaluated into a variable and shown not null; the one evaluated where the loop started,
        /// where a step reads the sequence again.
        /// </summary>
        private KVar SourceObject(IOperation source, ITypeSymbol type, string message)
        {
            if (_evaluated != null && _evaluated.TryGetValue(source.Syntax, out var there))
            {
                return (KVar)there;
            }
            var t = new KVar(Declare("t$" + _temps++, type));
            Emit(KAssign.Of(t.Name, Expr(source)));
            Emit(KCheck.Of(NotNull(t), "CSV1013", source.Syntax, message));
            if (_evaluated != null)
            {
                _evaluated[source.Syntax] = t;
            }
            Enumerates(t, type, source);
            return t;
        }

        /// <summary>A collection the loop enumerates (or a sequence that may be one).</summary>
        private void Enumerates(KExpr source, ITypeSymbol type, IOperation of = null, ForEach fe = null)
        {
            if (_enumerating == null || IsArray(type) || IsSomeArray(type) || IsArrayOfParameter(type) || IsString(type) || IsLinqGroup(type) || IsQueryHandle(type))
            {
                return;
            }
            fe ??= _forEachAt.Values.First(f => f.Collections == _enumerating);
            // (a sequence the program's own code makes: the collections it reads or may be, followed to where it is made)
            if ((IsSequence(type) || IsCollectionInterface(type)) && Unconverted(of) is IInvocationOperation or IPropertyReferenceOperation or ILocalReferenceOperation && KernelTypes.Enumerated.ReadBy(of) is { } read)
            {
                fe.InnerOf.AddRange(read);
                // (an array, wherever it was made: what changes a list doesn't change it)
                if (read.Count == 0 && !IsArray(type) && KernelTypes.Enumerated.IsArray(of))
                {
                    Emit(KAssume.Of(OrElse(IsNull(source), new KOp("$arr", source)), Why.Made));
                }
                if (read.Count > 0)
                {
                    // (it reads collections, so QueryLoops.Changed asks whether the loop changes any)
                    Versioned();
                    Emit(KAssign.Of(Declare("fe$v" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Int32)), Sel(VersionMap, source)));
                }
                return;
            }
            // (given, by every caller of a private method, what reads none)
            if (Unconverted(of) is IParameterReferenceOperation && KernelTypes.Enumerated.ReadBy(of) is { Count: 0 })
            {
                return;
            }
            // (what is handed in, or else what reads none, Enumerable.Empty: checked only where it is what was handed in)
            string isHanded = null;
            if (Unconverted(of) is ICoalesceOperation { Value: var handed, WhenNull: var otherwise } && Unconverted(handed) is IParameterReferenceOperation or ILocalReferenceOperation &&
                KernelTypes.Enumerated.ReadBy(otherwise) is { Count: 0 })
            {
                isHanded = Declare("fe$h" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Boolean));
                Emit(KAssign.Of(isHanded, Eq(source, Expr(handed))));
            }
            // (one from elsewhere is a collection, or reads one: a query of any, a list's read-only view of one like it)
            if (!IsCollection(type))
            {
                fe.InnerOf.Add(type is INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Collections_Generic_IEnumerable_T } ? KernelTypes.Compilation.GetSpecialType(SpecialType.System_Object) : type);
                KExpr alone = OrElse(new KOp("$coll", source), new KOp("$arr", source));
                fe.Views.Add(isHanded == null ? alone : OrElse(Not(new KVar(isHanded)), alone));
            }
            var seen = new Enumerated { Object = source, Type = type, Of = new List<ITypeSymbol> { type }, Only = isHanded, Version = Declare("fe$v" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Int32)) };
            Versioned();
            _enumerating.Add(seen);
            Emit(KAssign.Of(seen.Version, Sel(VersionMap, source)));
        }

        /// <summary>A sequence a loop enumerates, in a variable where the loop is.</summary>
        private KExpr Enumerating(KExpr sequence, ITypeSymbol type, IOperation of = null)
        {
            if (_enumerating == null)
            {
                return sequence;
            }
            var kept = Hoisted(sequence, type);
            Enumerates(kept, type, of);
            return kept;
        }

        private void Versioned()
        {
            var list = (INamedTypeSymbol)KernelTypes.Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
            var version = ModelsOf(list).First(m => m.Name == VersionMap);
            _p.Models[version.Name] = version;
        }

        /// <summary>The loop has moved on: the version each of its collections has, until it moves on again.</summary>
        private void MovedOn(ForEach fe)
        {
            // (a collection a lambda gave: any, but one nothing else reaches)
            if (fe.InnerOf.Count > 0 && fe.Collections.All(c => c.Type != null))
            {
                var any = new KVar(Declare("fe$l" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Object)));
                Versioned();
                fe.Collections.Add(new Enumerated { Object = any, Of = fe.InnerOf, Version = Declare("fe$v" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Int32)) });
            }
            foreach (var c in fe.Collections)
            {
                if (c.Type == null)
                {
                    Emit(KHavoc.Of(((KVar)c.Object).Name));
                    var named = (fe.Query ?? fe.Sequence).DescendantsAndSelf().OfType<ILocalReferenceOperation>().Select(l => l.Local).ToHashSet<ISymbol>(SymbolEqualityComparer.Default);
                    foreach (var own in Confined().Where(l => !named.Contains(l)))
                    {
                        Emit(KAssume.Of(Ne(c.Object, new KVar(Declare(own, own.Type))), Why.Made));
                    }
                }
                // (what comes from elsewhere is no collection that never leaves this class)
                if (!IsCollection(c.Type) && _m is { IsStatic: false, ContainingType: { TypeKind: TypeKind.Class } })
                {
                    foreach (var f in KernelTypes.Enumerated.OwnFields(_m))
                    {
                        Emit(KAssume.Of(Ne(c.Object, new KField { Field = f, Instance = new KVar("this"), OnThis = true, At = fe.At, InstanceAt = fe.At }), Why.Made));
                    }
                }
                // (an object in hand is allocated: one made since is another)
                Emit(KAssume.Of(AndAlso(NotNull(c.Object), Sel(AllocMap, c.Object)), Why.Typed));
                Emit(KAssign.Of(c.Version, Sel(VersionMap, c.Object)));
            }
        }

        /// <summary>The loop goes round: a collection it enumerates that has changed since it moved on makes MoveNext throw.</summary>
        private void NotChanged(ForEach fe, KBlock edge)
        {
            foreach (var c in fe.Collections)
            {
                var same = Eq(Sel(VersionMap, c.Object), new KVar(c.Version));
                if (c.Only != null)
                {
                    same = Implies(new KVar(c.Only), same);
                }
                // (a list or an array reads itself alone: where each sequence is one, there is no other)
                if (c.Type == null && fe.Views.Count == fe.InnerOf.Count)
                {
                    same = Implies(Not(AndAll(fe.Views)), same);
                }
                edge.AddStmt(KCheck.Of(
                    IsCollection(c.Type) ? same : Implies(new KOp("$coll", c.Object), same),
                    "CSV1001",
                    fe.At,
                    c.Type == null ? "a collection the sequence is read from may have changed while it is enumerated: MoveNext would throw InvalidOperationException (collection was modified)"
                                   : "the collection may have changed while it is enumerated: MoveNext would throw InvalidOperationException (collection was modified)"));
            }
        }

        /// <summary>
        /// The collections these loops enumerate have the versions they had, whatever the statement does otherwise
        /// (what says so is where this is called).
        /// </summary>
        private void KeepingVersions(IEnumerable<ForEach> loops, Action statement)
        {
            var was = new List<(KExpr of, KVar version)>();
            foreach (var fe in _block == null || _cfgBlock == null ? Enumerable.Empty<ForEach>() : loops)
            {
                if (!(_p.LoopSyntax.TryGetValue(fe.Head, out var loop) ? loop : fe.At.Parent).Span.Contains(_cfgBlock.Operations.FirstOrDefault()?.Syntax.Span ?? _cfgBlock.BranchValue?.Syntax.Span ?? default))
                {
                    continue;
                }
                foreach (var of in fe.Collections.Select(c => c.Object).Concat(fe.Version != null ? new KExpr[] { new KVar(fe.Array) } : new KExpr[0]))
                {
                    Versioned();
                    var version = new KVar(Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Int32)));
                    Emit(KAssign.Of(version.Name, Sel(VersionMap, of)));
                    was.Add((of, version));
                }
            }
            statement();
            foreach (var (of, version) in was)
            {
                Emit(KAssume.Of(Eq(Sel(VersionMap, of), version), Why.Unchanged));
            }
        }

        /// <summary>A loop inside one that enumerates collections: at its head they have their versions, a candidate as LoopFacts' are.</summary>
        private void VersionsAtHeads()
        {
            foreach (var fe in _forEachAt.Values.Where(f => (f.Collections.Count > 0 || f.Version != null) && _p.LoopBodies.ContainsKey(f.Head)))
            {
                foreach (var h in _p.LoopBodies.Keys.Where(h => h != fe.Head && _p.LoopBodies[fe.Head].Contains(h)).ToList())
                {
                    if (!_p.Candidates.TryGetValue(h, out var facts))
                    {
                        _p.Candidates[h] = facts = new List<KSpec>();
                    }
                    facts.AddRange(fe.Collections.Select(c => (of: c.Object, c.Version)).Concat(fe.Version != null ? new[] { (of: (KExpr)new KVar(fe.Array), fe.Version) } : new (KExpr of, string Version)[0])
                        .Select(c => KSpec.Of(Eq(Sel(VersionMap, c.of), new KVar(c.Version)), fe.At)));
                }
            }
        }

        /// <summary>
        /// A call of a member without a frame, which may change any collection its calls say: where its code changes only
        /// those that never leave their class, or of types an enumerated one can't have, not that one.
        /// </summary>
        private bool ChangesNone(IMethodSymbol callee, KExpr on, ForEach fe) =>
            fe.Collections.Count > 0 && callee.DeclaringSyntaxReferences.Length > 0 && fe.Collections.All(c => !IsCollection(c.Type)) &&
            !KernelTypes.Enumerated.ChangesOthers(callee, t => fe.Collections.Any(c => c.Of == null || c.Of.Any(o => MayBeOne(t, o))), on is KVar { Name: "this" } && _m?.MethodKind == MethodKind.Constructor ? _m : null);

        /// <summary>
        /// Does the loop enumerate a collection the code called here can't reach: a new one, which only its enumerator
        /// holds, or a confined local's, where the statement (at, where known) doesn't name the local?
        /// </summary>
        private bool OutOfReach(ForEach fe, SyntaxNode at) =>
            fe.Version != null && fe.View == null && !_opaque &&
            (EnumeratedCollections.IsNew(fe.Source) ||
             at != null && Unconverted(fe.Source) is ILocalReferenceOperation { Local: var own } && Confined().Contains(own, SymbolEqualityComparer.Default) &&
             !(at.FirstAncestorOrSelf<StatementSyntax>() ?? at).DescendantNodesAndSelf().OfType<IdentifierNameSyntax>().Any(i => i.Identifier.ValueText == own.Name));

        /// <summary>
        /// In a loop that enumerates collections, a call given one: another object than those its type can't be (a
        /// List&lt;int&gt; is no IEnumerable&lt;string&gt;), so what the call does to it doesn't change them.
        /// </summary>
        private void OtherCollections(KCall call)
        {
            if (call.At == null || _forEachAt.Count == 0)
            {
                return;
            }
            var given = call.Callee.Parameters.Select((p, k) => (value: k < call.Args.Length ? call.Args[k] : null, p.Type)).Append((value: call.Receiver, Type: call.Callee.ContainingType))
                .Where(x => x.value != null && (IsCollection(x.Type) || IsCollectionInterface(x.Type))).ToList();
            foreach (var (collection, types) in EnumeratedAround(call.At))
            {
                foreach (var (value, type) in given.Where(g => types.All(t => !MayBeOne(g.Type, t))))
                {
                    Emit(KSpecStmt.AssumedFree(Ne(value, collection), call.At));
                }
            }
        }

        /// <summary>The collections the loops around some code enumerate, each with the types it may be of; not one that may be of any.</summary>
        private IEnumerable<(KExpr collection, List<ITypeSymbol> types)> EnumeratedAround(SyntaxNode at)
        {
            foreach (var fe in _forEachAt.Values.Where(f => f.At.SyntaxTree == at.SyntaxTree && f.At.Parent.Span.Contains(at.Span)))
            {
                if (fe.Version != null && fe.Collection != null && fe.View == null)
                {
                    yield return (new KVar(fe.Array), new List<ITypeSymbol> { fe.Collection });
                }
                foreach (var c in fe.Collections.Where(c => c.Of != null))
                {
                    yield return (c.Object, c.Of);
                }
            }
        }

        /// <summary>May an object be of both collection types?</summary>
        private static bool MayBeOne(ITypeSymbol a, ITypeSymbol b)
        {
            static bool Open(ITypeSymbol t) => t switch
            {
                ITypeParameterSymbol => true,
                IArrayTypeSymbol array => Open(array.ElementType),
                INamedTypeSymbol n => n.TypeArguments.Any(Open),
                _ => true,
            };
            if (Open(a) || Open(b))
            {
                return true;
            }
            if (IsCollection(a) && IsCollection(b))
            {
                return SymbolEqualityComparer.Default.Equals(a, b);
            }
            // (a class of the program's may be a List<T> and enumerate something else)
            if (new[] { a, b }.OfType<INamedTypeSymbol>().Any(t => t.TypeKind == TypeKind.Interface && ImplementedHere(t)))
            {
                return true;
            }
            bool Is(ITypeSymbol from, ITypeSymbol to) => Microsoft.CodeAnalysis.CSharp.CSharpExtensions.ClassifyConversion(KernelTypes.Compilation, from, to) is { IsImplicit: true } c && (c.IsReference || c.IsIdentity);
            return IsCollection(a) ? Is(a, b) : IsCollection(b) ? Is(b, a) : ElementOf(a) is not { } x || ElementOf(b) is not { } y || Is(x, y) || Is(y, x);
        }

        // ------------------------------------------------------------------ where the loop starts

        /// <summary>Is a loop's query one that reads as the loop goes: not a database's, whose rows it has read, nor one that buffers it all?</summary>
        private bool ReadAsItGoes(ForEach fe) =>
            fe.GroupOf == null && !OfDatabase(fe.Query) &&
            !(Unconverted(fe.Query) is IInvocationOperation call && DefinitionOf(call.TargetMethod) is IMethodSymbol definition && Buffers(definition));

        /// <summary>May a lambda of the query throw? Then MoveNext may, where the loop is.</summary>
        private bool StepThrows(ForEach fe) =>
            ReadAsItGoes(fe) && fe.Query.DescendantsAndSelf().Any(o => o is IAnonymousFunctionOperation fn && Throws(fn.Body) ||
                o is IInvocationOperation call && DefinitionOf(call.TargetMethod) is IMethodSymbol d && Readable(d) && Overflows(BodyOf(d), new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default)));

        /// <summary>A loop read step by step starts: its query's sources and arguments are evaluated, and what is read before the first element.</summary>
        private void StartStepped(ForEach fe)
        {
            Emit(KAssign.Of(fe.Index, KLit.Zero));
            var (block, written) = (_block, _block.Stmts.Count);
            var applied = new HashSet<IMethodSymbol>(_p.AppliedLambdas, SymbolEqualityComparer.Default);
            _enumerating = fe.Collections;
            _loopStarting = fe;
            try
            {
                var source = Unconverted(fe.Query);
                fe.Steps = source is IInvocationOperation call && DefinitionOf(call.TargetMethod) != null
                    ? DefinitionValue(call, sequence: true) is KExpr value ? QueryOf(value) : null
                    : AtEachStep(fe.Query);
            }
            catch (NotTranslated why) when (ReferenceEquals(block, _block))
            {
                TraceNotStepped(fe, why);
                fe.Steps = null;
            }
            finally
            {
                (_loopStarting, _enumerating) = (null, null);
            }
            if (fe.Steps != null)
            {
                return;
            }
            // (one that isn't read by definitions: what it checks where it is made, then elements not known)
            block.Stmts.RemoveRange(written, block.Stmts.Count - written);
            _p.AppliedLambdas.IntersectWith(applied);
            fe.Collections.Clear();
            _enumeratedByLoop = true;
            _enumerating = fe.Collections;
            try
            {
                Sequence(fe.Query);
            }
            finally
            {
                (_enumeratedByLoop, _enumerating) = (false, null);
            }
            NotStepped(fe);
        }

        /// <summary>CSVERIFY_TRACE=q: why a loop's query isn't read step by step.</summary>
        private static void TraceNotStepped(ForEach fe, NotTranslated why)
        {
            if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "q")
            {
                Console.Error.WriteLine($"[no steps] {fe.At}: {why.Message}");
            }
        }

        /// <summary>A query whose steps aren't read: its elements are unknown, its lambdas verified on their own, of any.</summary>
        private void NotStepped(ForEach fe)
        {
            fe.Steps = null;
            foreach (var op in fe.Query.DescendantsAndSelf())
            {
                if (op is IAnonymousFunctionOperation fn)
                {
                    _p.UncheckedLambdas.Add(fn.Symbol.OriginalDefinition);
                    if (fn.Body.Operations is [IReturnOperation { ReturnedValue: { } value }] && Unconverted(value).Type is { } gives && ElementOf(gives) != null && !IsArray(gives) && !IsString(gives))
                    {
                        fe.InnerOf.Add(gives);
                    }
                }
                // (a definition that requires something of each element says it where the element is read: nowhere, here)
                if (op is IInvocationOperation call && DefinitionOf(call.TargetMethod) is IMethodSymbol definition && Readable(definition) && BodyOf(definition).Operations.Any(OfEachElement))
                {
                    throw new NotTranslated($"a foreach that may change what '{call.Syntax}' reads as it goes");
                }
            }
        }

        /// <summary>A Spec.Requires of every element of a sequence: a sequence's definition says it of each as it is reached.</summary>
        private static bool OfEachElement(IOperation statement) =>
            statement is IExpressionStatementOperation { Operation: IInvocationOperation { TargetMethod.Name: "Requires" } requires } &&
            requires.Descendants().OfType<IInvocationOperation>().Any(i => i.TargetMethod.Name is "Forall" or "Exists" && SpecSymbols.IsSpecClass(i.TargetMethod.ContainingType));

        /// <summary>
        /// A source that is no definition's: a collection's elements, read of the same object at each step; a database's
        /// rows, read here; of any other sequence, elements not known.
        /// </summary>
        private Qry AtEachStep(IOperation source)
        {
            if (OfDatabase(source))
            {
                return Snapshot(() => Sequence(source));
            }
            var objects = _evaluated = new Dictionary<SyntaxNode, KExpr>();
            _ofCollection = false;
            LSeq first;
            try
            {
                first = Sequence(source);
            }
            finally
            {
                _evaluated = null;
            }
            if (!_ofCollection)
            {
                return new QSeq { Unknown = true, ElementType = first.Type };
            }
            return new QSeq
            {
                ElementType = first.Type,
                Again = () =>
                {
                    _evaluated = objects;
                    try
                    {
                        return Sequence(source);
                    }
                    finally
                    {
                        _evaluated = null;
                    }
                },
            };
        }

        /// <summary>What is read before the loop's first element: its elements as they are here, kept.</summary>
        private Qry Snapshot(Func<LSeq> read)
        {
            var (starting, enumerating) = (_loopStarting, _enumerating);
            (_loopStarting, _enumerating) = (null, null);
            try
            {
                if (read() is not LSeq now)
                {
                    return null;
                }
                var count = new KVar(Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32)));
                Emit(KAssign.Of(count.Name, now.Length));
                var kept = LinqMap("[int]" + (IsGrouping(now.Type) ? "int" : TypeOf(now.Type)));
                var i = Atom();
                LinqFact(Over(KLit.Zero, count, i, Eq(Sel(kept, i), now.Elem.At(i))), starting.At);
                var j = Atom();
                var all = new LSeq { Length = count, Elem = KAbs.Of(j, Sel(kept, j)), Type = now.Type };
                return new QSeq { ElementType = now.Type, Again = () => all };
            }
            finally
            {
                (_loopStarting, _enumerating) = (starting, enumerating);
            }
        }

        /// <summary>
        /// A call of a member with a definition, its arguments evaluated: what it requires of them is checked here (it
        /// throws where it is called), the lambdas applied before the first element are of what is read before it, and
        /// the definition is run at each step.
        /// </summary>
        private KExpr DefinedAtEachStep(IMethodSymbol definition, List<KExpr> values, Dictionary<int, (IOperation body, IParameterSymbol p1, IParameterSymbol p2)> lambdas, IInvocationOperation call)
        {
            var constructed = call.TargetMethod.ReducedFrom ?? call.TargetMethod;
            RunDefinition(definition, values, constructed, call.Syntax, called: true, requires: true);
            foreach (var (k, lambda) in lambdas.Where(l => Buffers(definition.Parameters[l.Key])))
            {
                _buffered.Add(lambda.body);
                var of = ((INamedTypeSymbol)definition.Parameters[k].Type).TypeArguments[0];
                foreach (var s in definition.Parameters.Where(p => Buffers(p) && p.Ordinal != k && SymbolEqualityComparer.Default.Equals(ElementOf(p.Type), of)))
                {
                    var source = ((QSeq)QueryOf(values[s.Ordinal])).Again();
                    OverBinder(source.Length, i =>
                    {
                        Applied(lambda, new List<KExpr> { source.Elem.At(i) });
                        return KLit.True;
                    }, call.Syntax);
                }
            }
            return QueryTerm(new QCall
            {
                Run = () => QueryOf(RunDefinition(definition, values, constructed, call.Syntax, called: true)) ?? throw new NotTranslated("LINQ: a definition's step"),
                Lags = SpecSymbols.HasAttribute(definition, "LagsAttribute"),
                ElementType = ElementOf(call.Type),
            });
        }

        // ------------------------------------------------------------------ a step

        /// <summary>Reads for one step, at an arbitrary element (as a comprehension is checked, CheckRest).</summary>
        private T InStep<T>(QueryStep step, Func<T> read)
        {
            var (outer, checking) = (_step, _checking);
            _step = step;
            step.From = _temps;
            _checking = 1;
            _inBinder++;
            _boundIndex.Push(new KVar(step.Loop.Index));
            try
            {
                return read();
            }
            finally
            {
                _boundIndex.Pop();
                _inBinder--;
                (_step, _checking) = (outer, checking);
            }
        }

        /// <summary>What a step of a query reads, found by reading one and taking back what was written.</summary>
        private (bool one, bool many) ShapeOf(Qry q, ForEach fe)
        {
            if (q.Shape is { } known)
            {
                return known;
            }
            var (block, written) = (_block, _block.Stmts.Count);
            var step = new QueryStep { Loop = fe, Quiet = true };
            InStep(step, () => StepOf(q, null, null));
            if (!ReferenceEquals(block, _block))
            {
                throw new NotTranslated("LINQ: a step that branches");
            }
            block.Stmts.RemoveRange(written, block.Stmts.Count - written);
            var shape = (!step.Conditional && !step.Many && step.Length != null, step.Many);
            q.Shape = shape;
            return shape;
        }

        /// <summary>How many elements a comprehension with one for each of its source's has now.</summary>
        private KExpr LengthNow(Qry q, ForEach fe)
        {
            var step = new QueryStep { Loop = fe, Quiet = true, Silent = true };
            InStep(step, () => StepOf(q, new KVar(fe.Index), null));
            return step.Length;
        }

        /// <summary>A stepped loop's MoveNext: what the query's lambdas must show, of what it may reach now; is there another?</summary>
        private KExpr MoveNextOfQuery(ForEach fe)
        {
            var (block, written, side, from) = (_block, _block.Stmts.Count, _side, _sideFrom.Count);
            var applied = new HashSet<IMethodSymbol>(_p.AppliedLambdas, SymbolEqualityComparer.Default);
            var index = new KVar(fe.Index);
            KExpr length = null;
            if (fe.Steps != null)
            {
                try
                {
                    bool many;
                    (fe.OneEach, many) = ShapeOf(fe.Steps, fe);
                    var step = new QueryStep { Loop = fe };
                    SideBegins();
                    InStep(step, () => StepOf(fe.Steps, fe.OneEach ? index : null, many ? null : index));
                    SideEnds();
                    fe.InnerOf.AddRange(step.Inner);
                    int temps = _temps;
                    length = fe.OneEach ? LengthNow(fe.Steps, fe) : null;
                    // (of the source as it is at the loop's head: at most as many)
                    if (length != null && !Nameless.VariablesOf(length).Any(v => MadeSince(v, temps)))
                    {
                        if (!_p.Candidates.TryGetValue(fe.Head, out var facts))
                        {
                            _p.Candidates[fe.Head] = facts = new List<KSpec>();
                        }
                        facts.Add(KSpec.Of(Le(index, length), fe.At));
                    }
                    // (a query a lambda gives is run later, when what it reads may have changed: its own lambdas accept anything)
                    foreach (var fn in fe.Query.Descendants().OfType<IAnonymousFunctionOperation>().Where(f => f.Body.Operations is [IReturnOperation { ReturnedValue: { } given }] && IsSequence(Unconverted(given).Type)))
                    {
                        foreach (var later in fn.Body.Descendants().OfType<IAnonymousFunctionOperation>())
                        {
                            _p.UncheckedLambdas.Add(later.Symbol.OriginalDefinition);
                        }
                    }
                }
                catch (NotTranslated why) when (ReferenceEquals(block, _block))
                {
                    TraceNotStepped(fe, why);
                    while (_sideFrom.Count > from)
                    {
                        SideEnds();
                    }
                    _side = side;
                    block.Stmts.RemoveRange(written, block.Stmts.Count - written);
                    _p.AppliedLambdas.IntersectWith(applied);
                    (fe.OneEach, length) = (false, null);
                    NotStepped(fe);
                }
            }
            var more = new KVar(Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Boolean)));
            if (length == null)
            {
                Emit(KHavoc.Of(more.Name));
                return more;
            }
            var bound = new KVar(Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Int32)));
            Emit(KAssign.Of(bound.Name, length));
            Emit(KAssign.Of(more.Name, Lt(index, bound)));
            return more;
        }

        /// <summary>A stepped loop's element: one its query gives now.</summary>
        private KExpr CurrentOfQuery(ForEach fe)
        {
            var element = Declare("t$" + _temps++, fe.Element);
            if (fe.Steps == null)
            {
                Emit(KHavoc.Of(element));
            }
            else
            {
                var step = new QueryStep { Loop = fe, Quiet = true };
                var index = new KVar(fe.Index);
                bool many = ShapeOf(fe.Steps, fe).many;
                var value = InStep(step, () => StepOf(fe.Steps, fe.OneEach ? index : null, many ? null : index));
                Emit(KAssign.Of(element, Leaving(value)));
            }
            MovedOn(fe);
            return new KVar(element);
        }

        /// <summary>Some value of a type; an element of the query's, or what one was made of: what its type says of null, unless the query may hold null.</summary>
        private KVar Some(ITypeSymbol type, bool held = true)
        {
            if (type == null || !InSubset(type))
            {
                throw new NotTranslated("LINQ: a step's value of " + type);
            }
            var some = (KVar)Unknown(type);
            if (held && MathTypes.SaysHeld(type) && !MayHoldNull(_step.Loop.Query))
            {
                Emit(KAssume.Of(Held(some, type), Why.Stored));
            }
            return some;
        }

        /// <summary>A fact of this step, where what the term being read has decided holds.</summary>
        private void Say(KExpr fact)
        {
            if (_step.Silent || _step.Earlier)
            {
                return;
            }
            foreach (var decided in _decided)
            {
                fact = Implies(decided, fact);
            }
            Emit(KSpecStmt.AssumedFree(fact, _step.Loop.At));
        }

        /// <summary>A sequence that is no comprehension, as it is now: read once in a step. Null: one nothing is known of.</summary>
        private LSeq Now(Qry q)
        {
            if (q is not (QSeq { Unknown: false } or QYield or QEmpty))
            {
                return null;
            }
            if (_step.Read.TryGetValue(q, out var read))
            {
                return read;
            }
            return _step.Read[q] = q is QSeq { Again: { } again } ? OfProgram(again) : Compile(q, _step.Loop.At);
        }

        /// <summary>
        /// An element a comprehension gives now: at an index, where it has one for each of its source's; else any (of its
        /// source's from an index on). Each condition on the way to it holds, and each lambda applied to it is checked.
        /// </summary>
        private KExpr StepOf(Qry q, KExpr at, KExpr from)
        {
            var integer = KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32);
            switch (q)
            {
                case QCall c:
                {
                    var given = StepOf(c.Run(), at, from);
                    if (!c.Lags)
                    {
                        return given;
                    }
                    _step.Many = true;
                    return Some(c.ElementType);
                }
                case QSeq { Unknown: true } s:
                    _step.Length = null;
                    _step.Conditional = true;
                    GivenByLambda(s);
                    return Some(s.ElementType, held: s.Given == null || !IsArray(s.Given));
                case QSeq s:
                {
                    var now = Now(s);
                    _step.Length = now.Length;
                    GivenByLambda(s);
                    var i = at ?? Unknown(integer);
                    Say(Between(from ?? KLit.Zero, i, now.Length));
                    return now.Elem.At(i);
                }
                case QYield y:
                    if (new Yielded(this) is var made && made.Visit(y.Value) != null && made.Found.Count > 0)
                    {
                        throw new NotTranslated("LINQ: a step that gives a query");
                    }
                    return y.Value;
                case QEmpty:
                    _step.Conditional = true;
                    Say(KLit.False);
                    return Some(q.ElementType);
                case QIf c:
                    _step.Conditional = true;
                    return StepOf(c.Then, null, null);
                case QFor f:
                {
                    var x = StepOf(f.Source, at, from);
                    var (source, length) = (f.Source.ElementType, _step.Length);
                    var rest = Unconditional(f.Body(x));
                    if (rest is QYield or QEmpty)
                    {
                        var value = StepOf(rest, null, null);
                        _step.Length = length;
                        return value;
                    }
                    // (several for this one: the first is read where this one is; after it, this one is an earlier step's)
                    _step.Many = true;
                    if (!_step.Quiet)
                    {
                        var (read, counts, elements) = (_step.Read, _step.Counts, _step.Elements);
                        (_step.Read, _step.Counts, _step.Elements) = (new Dictionary<Qry, LSeq>(read, ReferenceEqualityComparer.Instance), new Dictionary<Qry, KExpr>(counts, ReferenceEqualityComparer.Instance), new Dictionary<(Qry, string), KExpr>(elements));
                        SideBegins();
                        StepOf(rest, null, null);
                        SideEnds();
                        (_step.Read, _step.Counts, _step.Elements) = (read, counts, elements);
                    }
                    var before = Some(source ?? integer);
                    _step.Stale.Add(before.Name);
                    bool earlier = _step.Earlier;
                    _step.Earlier = true;
                    Qry later;
                    try
                    {
                        later = Unconditional(f.Body(before));
                    }
                    finally
                    {
                        _step.Earlier = earlier;
                    }
                    return StepOf(later, null, null);
                }
            }
            throw new NotTranslated("LINQ: a step of a comprehension that isn't read before its first element");
        }

        private void GivenByLambda(QSeq s)
        {
            if (s.Given != null && !IsArray(s.Given))
            {
                _step.Inner.Add(s.Given);
            }
        }

        /// <summary>What is under a comprehension's conditions (each assumed where it was read).</summary>
        private Qry Unconditional(Qry q)
        {
            while (q is QIf c)
            {
                _step.Conditional = true;
                q = c.Then;
            }
            return q;
        }

        /// <summary>Is a value one of an earlier step's, with nothing of this one's?</summary>
        private bool IsEarlier(KExpr term)
        {
            var variables = Nameless.VariablesOf(term);
            return variables.Overlaps(_step.Stale) && !variables.Any(v => !_step.Stale.Contains(v) && MadeSince(v, _step.From));
        }

        /// <summary>Is a variable a temporary made since there were so many?</summary>
        private static bool MadeSince(string variable, int temps) =>
            variable.StartsWith("t$", StringComparison.Ordinal) && int.TryParse(variable.Substring(2), out int n) && n >= temps;

        /// <summary>A lambda applied at a step, where its value isn't one read now: applied before the first element, or to an earlier step's. Null: it is.</summary>
        private KExpr NotAppliedNow((IOperation body, IParameterSymbol p1, IParameterSymbol p2) lambda, List<KExpr> values)
        {
            bool earlier = values.All(IsEarlier);
            if (!earlier && !_buffered.Contains(lambda.body))
            {
                return null;
            }
            // (one for each index bound here isn't one value)
            if (_lift.Count > 0 && !earlier)
            {
                throw new NotTranslated("LINQ: a step that reads what each element gave before the first");
            }
            var type = Unconverted(lambda.body).Type;
            var some = Some(type, held: false);
            if (earlier)
            {
                _step.Stale.Add(some.Name);
            }
            if (ElementOf(type) != null && !IsString(type))
            {
                _earlierSequences[some.Name] = type;
            }
            return some;
        }

        /// <summary>Q's constructs whose value at a step isn't what the whole comprehension's is. Null: any other.</summary>
        private KExpr StepOperation(IMethodSymbol m, Func<int, KExpr> value, Func<int, Qry> sequence, Func<Func<KExpr, KExpr, KExpr>> stepOf)
        {
            var integer = KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32);
            var fe = _step.Loop;
            switch (m.Name)
            {
                case "If":
                {
                    var condition = value(0);
                    Say(condition);
                    return QueryTerm(new QIf { Condition = condition, Then = sequence(1), ElementType = Resolve(ElementOf(m.ReturnType)) });
                }
                case "Count":
                {
                    var q = sequence(0);
                    if (Now(q) is LSeq now)
                    {
                        return now.Length;
                    }
                    if (_step.Counts.TryGetValue(q, out var counted))
                    {
                        return counted;
                    }
                    NotBound();
                    if (q is QCall or QFor && ShapeOf(q, fe).one)
                    {
                        return _step.Counts[q] = LengthNow(q, fe);
                    }
                    var count = Unknown(integer);
                    Emit(KAssume.Of(Le(KLit.Zero, count), Why.Library));
                    return _step.Counts[q] = count;
                }
                case "At":
                {
                    var q = sequence(0);
                    return ElementOfType(ElementNow(q, value(1)), m.ReturnType, q.ElementType);
                }
                // (of what came before, which isn't what is there now; what it reads of this one is read now)
                case "Unseen":
                {
                    var q = sequence(0);
                    ElementNow(q, value(1));
                    NotBound();
                    return Unknown(KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
                }
                // (a running value at an element: the step of what it was before, which isn't known, and of the element)
                case "Scan":
                {
                    var (q, accumulator) = (sequence(0), Resolve(m.TypeArguments[1]));
                    value(1);
                    var step = stepOf();
                    return QueryTerm(new QScan { Source = q, Next = x => step(Some(accumulator, held: false), x), ElementType = accumulator });
                }
                case "For" or "Yield" or "Empty" or "Range" or "Objects":
                    return null;
            }
            throw new NotTranslated("LINQ: a step of Q." + m.Name);
        }

        /// <summary>A running value at each element (Q.Scan), at a step.</summary>
        private sealed class QScan : Qry
        {
            public Qry Source;
            public Func<KExpr, KExpr> Next;
        }

        private void NotBound()
        {
            if (_lift.Count > 0)
            {
                throw new NotTranslated("LINQ: a step that reads every element");
            }
        }

        /// <summary>The element a definition reads of a sequence at an index of its own: the sequence's own, or the one a comprehension gives now.</summary>
        private KExpr ElementNow(Qry q, KExpr index)
        {
            if (IsEarlier(index))
            {
                NotBound();
                var before = Some(q.ElementType);
                _step.Stale.Add(before.Name);
                return before;
            }
            if (Now(q) is LSeq now)
            {
                return now.Elem.At(index);
            }
            NotBound();
            var key = (q, index is KVar named ? named.Name : null);
            if (key.Item2 != null && _step.Elements.TryGetValue(key, out var read))
            {
                return read;
            }
            var (conditional, many, length) = (_step.Conditional, _step.Many, _step.Length);
            var element = q is QScan scan ? scan.Next(ElementNow(scan.Source, index))
                : StepOf(q, q is QCall or QFor && ShapeOf(q, _step.Loop).one ? index : null, null);
            (_step.Conditional, _step.Many, _step.Length) = (conditional, many, length);
            if (key.Item2 != null)
            {
                _step.Elements[key] = element;
            }
            return element;
        }

        /// <summary>A definition's Spec.Requires at a step: one of every element is shown of the one read now.</summary>
        private void RequiredNow(IOperation said, DefinitionRun run)
        {
            if (Unconverted(said) is not IInvocationOperation { TargetMethod: { Name: "Forall" } m, Arguments.Length: 3 } all || !SpecSymbols.IsSpecClass(m.ContainingType) ||
                Unconverted(all.Arguments[2].Value) is not IDelegateCreationOperation { Target: IAnonymousFunctionOperation { Body.Operations: [IReturnOperation { ReturnedValue: { } held }] } of })
            {
                throw new NotTranslated("LINQ: what a definition requires of its elements");
            }
            if (_step.Quiet)
            {
                return;
            }
            var (lo, hi) = (Spec(all.Arguments[0].Value, null), Spec(all.Arguments[1].Value, null));
            var i = Unknown(KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
            Say(Between(lo, i, hi));
            _boundParams[of.Symbol.Parameters[0]] = i;
            CheckPrecondition(Spec(held, null), said.Syntax.ToString(), run.At, run.Member);
        }
    }
}
