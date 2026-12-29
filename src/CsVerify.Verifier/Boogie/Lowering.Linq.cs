using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// LINQ to Objects, as its definitions in Bcl/Linq.cs say, member by member: a source the
    /// verifier indexes (an array, a List, a list interface) is a sequence, its length and its elements; Select maps
    /// them, Where filters them (a running count of the matches, and the index of each), OrderBy and ThenBy permute
    /// them in their keys' order (stably), Distinct keeps each first occurrence, Zip pairs them; Count, Sum, Max, Min,
    /// Any, All, First and Last read them, with their definitions' preconditions (CSV1001); ToArray and ToList copy them
    /// into a new object. Lambdas are inlined where they are pure (their own obligations are checked where each is
    /// verified, as a unit of its own). The running counts and permutations are maps havocked where the call is, their
    /// definitions assumed: a call in a loop gets new ones each time round. Anything else is the library's.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>A sequence: its length, and its element at an index (a term over the index), of this type.</summary>
        private sealed class LSeq
        {
            public KExpr Length;
            public KAbs Elem;
            public ITypeSymbol Type;
            /// <summary>A filter's: the source index of its element i (a term over i).</summary>
            public KAbs Index;
            /// <summary>A GroupBy's groups: the call (its source, key and counts in _groupsOf).</summary>
            public IInvocationOperation Groups;

            /// <summary>This sequence with a free atom (an outer element's index, say) given a value.</summary>
            public LSeq With(KVar atom, KExpr value) => new LSeq
            {
                Length = Nameless.Substitute(Length, atom, value),
                Elem = Elem.With(atom, value),
                Type = Type,
                Index = Index?.With(atom, value),
                Groups = Groups,
            };
        }

        /// <summary>A GroupBy's: its source as read, its key, and how many of the source have each element's key.</summary>
        private readonly Dictionary<IInvocationOperation, (LSeq src, (IOperation, IParameterSymbol, IParameterSymbol) key, KExpr count)> _groupsOf =
            new Dictionary<IInvocationOperation, (LSeq, (IOperation, IParameterSymbol, IParameterSymbol), KExpr)>();

        /// <summary>
        /// A selector's parameter that is a group (q$name its value): a GroupBy's (its first element's index; its key, its
        /// count) or a GroupJoin's matches (the outer element's index; their count).
        /// </summary>
        private readonly Dictionary<IParameterSymbol, (LSeq src, (IOperation, IParameterSymbol, IParameterSymbol)? key, KExpr count)> _groupParams =
            new Dictionary<IParameterSymbol, (LSeq, (IOperation, IParameterSymbol, IParameterSymbol)?, KExpr)>(SymbolEqualityComparer.Default);

        /// <summary>A group's Key, Count(): their values (null for anything else; another use of a group isn't translated).</summary>
        private KExpr GroupValue(IOperation e)
        {
            if (_groupParams.Count == 0)
            {
                return null;
            }
            switch (e)
            {
                case IPropertyReferenceOperation { Property.Name: "Key", Instance: IParameterReferenceOperation p } when _groupParams.TryGetValue(p.Parameter, out var g) && g.key is var (kb, kp1, kp2):
                    return Apply((kb, kp1, kp2), g.src.Elem.At(new KVar("q$" + p.Parameter.Name)));
                case IInvocationOperation { TargetMethod.Name: "Count" or "LongCount", Arguments.Length: 1 } c when IsEnumerableCall(c.TargetMethod) &&
                                                                                                                      Unconverted(c.Arguments[0].Value) is IParameterReferenceOperation cp && _groupParams.TryGetValue(cp.Parameter, out var cg):
                    return Sel(cg.count, new KVar("q$" + cp.Parameter.Name));
                case IParameterReferenceOperation gp when _groupParams.ContainsKey(gp.Parameter):
                    throw new NotTranslated("a group used but for its Key and Count()");
                default:
                    return null;
            }
        }

        private static bool IsEnumerableCall(IMethodSymbol m) => m?.ContainingType?.ToDisplayString() == "System.Linq.Enumerable";

        // A group as a value (IGrouping): a value with a key, a length and elements, each a function of it. A group a
        // definition makes (Q.Group) is such a value, with what the definition says of it (Lowering.Queries'
        // GroupValue); one a method is given is one nothing more is known of.

        private KExpr GroupLength(KExpr group)
        {
            _p.AddFunction("function $grp.len(g: int): int;");
            return new KOp("$grp.len", group);
        }

        private KExpr GroupKey(KExpr group, ITypeSymbol key)
        {
            var name = "$grp.key." + KindName(key);
            _p.AddFunction($"function {name}(g: int): {TypeOf(key)};");
            return new KOp(name, group);
        }

        private KExpr GroupElement(KExpr group, KExpr index, ITypeSymbol element)
        {
            var name = "$grp.elem." + KindName(element);
            _p.AddFunction($"function {name}(g: int, i: int): {TypeOf(element)};");
            return new KOp(name, group, index);
        }

        // A comprehension as a value (an IEnumerable a lambda is given): an object with a length and elements, each a
        // function of it, and marked as one made so ($seq.made): what a sequence one is given is known to be, if it is.

        private KExpr SequenceMade(KExpr sequence)
        {
            _p.AddFunction("function $seq.made(s: Ref): bool;");
            return new KOp("$seq.made", sequence);
        }

        private KExpr SequenceLength(KExpr sequence)
        {
            _p.AddFunction("function $seq.len(s: Ref): int;");
            return new KOp("$seq.len", sequence);
        }

        private KExpr SequenceElement(KExpr sequence, KExpr index, ITypeSymbol element)
        {
            var name = "$seq.elem." + KindName(element);
            _p.AddFunction($"function {name}(s: Ref, i: int): {TypeOf(element)};");
            return new KOp(name, sequence, index);
        }

        /// <summary>A type's values' Boogie type, as part of a name.</summary>
        private static string KindName(ITypeSymbol t) =>
            InSubset(t) ? new string(TypeOf(t).Select(c => char.IsLetterOrDigit(c) || c == '$' || c == '.' ? c : '_').ToArray()) : throw new NotTranslated("a group of " + t);

        /// <summary>Is a query one a database runs (its groups are read as the database's, Lowering.Linq's cases)?</summary>
        private bool OfDatabase(IOperation query) => KernelTypes.Ef != null && Unconverted(query) is IInvocationOperation call && DatabaseRoot(call, out _) != null;

        private int _linq;

        /// <summary>A fact of the library's, assumed as mathematics where the call is.</summary>
        /// <summary>
        /// A fact of a query, assumed. Of a database query read with tracking, only where the context tracked no entity of
        /// the type before (Lowering.Ef's <see cref="_known"/>): else the rows are instances
        /// it tracks, as the program left them, not as the database matched them.
        /// </summary>
        private void LinqFact(KExpr fact, SyntaxNode at)
        {
            var named = Named(Lifted(Leaving(fact)));
            Emit(KSpecStmt.AssumedFree(_known == null ? named : Implies(_known, named), at, argumentAt: at));
        }

        /// <summary>A fact of what a query's result is (a definition, the bounds of a count or an index), whatever the rows hold.</summary>
        private void ShapeFact(KExpr fact, SyntaxNode at, KExpr where = null, [System.Runtime.CompilerServices.CallerFilePath] string file = null, [System.Runtime.CompilerServices.CallerLineNumber] int line = 0) =>
            Emit(KSpecStmt.AssumedFree(Named(Lifted(Leaving(fact), where)), at, argumentAt: at, file: file, line: line));

        /// <summary>
        /// The bound indices a comprehension is compiled under, the outermost first, each with its range: a
        /// comprehension that is one for each element of another (a group's elements, a join's matches, a query in a
        /// lambda) is compiled once, for every such element. Each map made for it has an index more for each (the row
        /// at them is the map), and each fact said of it is said of every index in range.
        /// </summary>
        private List<(KVar atom, KExpr lo, KExpr hi)> _lift = new List<(KVar, KExpr, KExpr)>();

        /// <summary>
        /// A fact, of every bound index it is said under. A map made under the indices is a function of them and of
        /// its own index together (LinqMapTerm), and the fact is one quantifier of the bound index and of its own
        /// variable, used of the applications of the map the proof names: as Dafny has a function of several arguments
        /// and a quantifier of them all. (A map of rows, and a quantifier of the row with one of the index inside it,
        /// make each row an array of its own: the solver compares two rows as arrays, reads them where they differ,
        /// and those reads are elements no proof named, of which every fact is then an instance, without end.)
        /// </summary>
        /// <param name="where">Said of a value made for each index (a group): used where this term of it is read.</param>
        private KExpr Lifted(KExpr fact, KExpr where = null)
        {
            for (int k = _lift.Count - 1; k >= 0; k--)
            {
                var (atom, lo, hi) = _lift[k];
                if (where != null && k == _lift.Count - 1)
                {
                    fact = Over(lo, hi, atom, fact, trigger: new[] { where });
                }
                else if (fact is KQuant { Forall: true } of && UsedOf(of, atom.Name))
                {
                    fact = KQuant.BlockWith(atom.Name, "int", Within(of, Between(lo, atom, hi)));
                }
                else
                {
                    var read = new Applications(this, k + 1);
                    read.Visit(fact);
                    fact = Over(lo, hi, atom, fact, trigger: read.Found.Count > 0 ? read.Found.ToArray() : null);
                }
            }
            return fact;
        }

        /// <summary>Is a quantifier used of terms that name this bound index (its triggers do, or the solver chooses them)?</summary>
        private bool UsedOf(KQuant q, string index)
        {
            if (q.Block)
            {
                return q.OpenedAt("u$" + _atoms++).body is KQuant inner && UsedOf(inner, index);
            }
            return q.Trigger == null || q.Trigger.All(t => new Names(index).In(t));
        }

        /// <summary>A quantifier (of one variable, or a block of several) with this said to hold of its body: range ==> body.</summary>
        private KQuant Within(KQuant q, KExpr range)
        {
            if (q.Block)
            {
                var name = "u$" + _atoms++;
                return KQuant.BlockWith(name, q.Type, Within((KQuant)q.OpenedAt(name).body, range));
            }
            return q.WithParts(q.Range, Implies(range, q.Body), q.Trigger);
        }

        /// <summary>Does a term name this variable?</summary>
        private sealed class Names : KRewriter
        {
            private readonly string _name;
            private bool _found;

            public Names(string name)
            {
                _name = name;
            }

            public bool In(KExpr e)
            {
                Visit(e);
                return _found;
            }

            protected override KExpr VisitVar(KVar v)
            {
                _found |= v.Name == _name;
                return v;
            }
        }

        /// <summary>The maps made under bound indices (LinqMapTerm), by name: how many indices of its own each has.</summary>
        private readonly Dictionary<string, int> _liftedMaps = new Dictionary<string, int>();

        /// <summary>
        /// The applications a fact makes, outside its quantifiers, of the maps made under the first bound indices, at
        /// those indices: what a fact that is no quantifier is used of.
        /// </summary>
        private sealed class Applications : KRewriter
        {
            private readonly Lowering _lowering;
            private readonly int _indices;
            public readonly List<KExpr> Found = new List<KExpr>();

            public Applications(Lowering lowering, int indices)
            {
                (_lowering, _indices) = (lowering, indices);
            }

            /// <summary>Is a term a map made under bound indices, at the first of them (whole: one with no index of its own)?</summary>
            private bool AtTheIndices(KExpr part, bool whole) =>
                part is KOp { Op: "part", Args: var at } && at.Length == _indices + 1 && at[0] is KVar map && _lowering._liftedMaps.TryGetValue(map.Name, out int own) &&
                (!whole || own == 0) && Enumerable.Range(0, _indices).All(k => at[k + 1] is KVar index && index.Name == _lowering._lift[k].atom.Name);

            protected override KExpr Rebuild(KExpr e)
            {
                if (Depth == 0 && (e is KOp { Op: "sel" or "sel2" } read && AtTheIndices(read.Args[0], false) || AtTheIndices(e, true)))
                {
                    Found.Add(e);
                }
                return base.Rebuild(e);
            }
        }

        /// <summary>
        /// A map of the kernel's for a query, as a term: of these values, by the indices of its own (none: one value).
        /// Made under bound indices (one for each element of another comprehension), it is one map of those indices
        /// and of its own together, m[r, j], and the term is the map at the bound indices ("part"), its own index to
        /// come (Sel of it, At of it); the map's declaration has the types of them all (KLocal.Indices).
        /// </summary>
        private KExpr LinqMapTerm(string value, params string[] own)
        {
            if (_lift.Count == 0)
            {
                return new KVar(LinqMap(own.Length == 0 ? value : $"[{string.Join(",", own)}]{value}"));
            }
            var indices = Enumerable.Repeat("int", _lift.Count).Concat(own).ToArray();
            var map = LinqMap($"[{string.Join(",", indices)}]{value}", lifted: true, indices: indices);
            _liftedMaps.Add(map, own.Length);
            return new KOp("part", _lift.Select(l => (KExpr)l.atom).Prepend(new KVar(map)).ToArray());
        }

        private string LinqMap(string type, bool lifted = false, string[] indices = null)
        {
            if (_lift.Count > 0 && !lifted)
            {
                throw new NotTranslated("LINQ: this, of each element of a comprehension");
            }
            var name = "lq$" + _linq++;
            var local = KLocal.Of(name, type);
            local.Indices = indices;
            _p.AddLocal(local);
            Emit(KHavoc.Of(name));
            return name;
        }

        /// <summary>
        /// A map of values of a type, one for each object, nothing else known of them: each a value of its type
        /// (ValueOfType), as one the program could hold is; of a class a column converts to, null or an object of it. With
        /// other arguments than an object, those (Boogie's types; none: one value).
        /// </summary>
        private string ValueMap(ITypeSymbol t) => ValueMap(t, "Ref");

        private string ValueMap(ITypeSymbol t, params string[] of)
        {
            // (one for each object, whichever element of a comprehension reads it: of no bound index)
            var lift = _lift;
            _lift = new List<(KVar, KExpr, KExpr)>();
            try
            {
                var name = LinqMap(string.Concat(of.Select(x => $"[{x}]")) + TypeOf(t));
                var v = of.Select((_, k) => k).Aggregate((KExpr)new KVar(name), (map, k) => Sel(map, new KVar("o$" + k)));
                if (ColumnClass(t))
                {
                    _p.AddClassType(t.OriginalDefinition);
                }
                var typed = ValueOfType(v, t) ?? (ColumnClass(t)
                    ? OrElse(Eq(v, KLit.Null), AndAlso(Sel("$Alloc", v), new KOp("sub", new KOp("dtype", v), new KLit(TypeConst(t.WithNullableAnnotation(NullableAnnotation.None))))))
                    : null);
                if (typed != null)
                {
                    var all = of.Select((type, k) => (type, k)).Reverse().Aggregate(typed, (fact, x) => KQuant.ForAll("o$" + x.k, x.type, fact));
                    Emit(KSpecStmt.AssumedFree(all, _decl, argumentAt: _decl));
                }
                return name;
            }
            finally
            {
                _lift = lift;
            }
        }

        /// <summary>
        /// A class a column may convert to (HasConversion): one of its own, no entity, no string, no collection. What a
        /// query gives of such a column is an object the converter made, or null.
        /// </summary>
        private static bool ColumnClass(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Class, IsGenericType: false, SpecialType: SpecialType.None } c && !IsData(c) &&
            KernelTypes.Ef?.EntityOf(c) == null;

        /// <summary>
        /// v is a value of t, as far as t says (MathTypes.OfType's, as kernel terms): an integer in its range, a decimal in
        /// its, a DateTime's or a TimeSpan's ticks in theirs; null where t says no more.
        /// </summary>
        private static KExpr ValueOfType(KExpr v, ITypeSymbol t) =>
            IsIntegral(t) ? InRange(v, t)
            : IsDecimal(t) ? AndAlso(Le(Number(-DecimalMax), v), Le(v, Number(DecimalMax)))
            : t?.ToDisplayString() == "System.DateTime" ? AndAlso(Le(KLit.Zero, v), Le(v, Number(MaxTicks)))
            : t?.ToDisplayString() == "System.TimeSpan" ? AndAlso(Le(Number(long.MinValue), v), Le(v, Number(long.MaxValue))) : null;

        private static KExpr Between(KExpr lo, KExpr i, KExpr hi) => AndAlso(Le(lo, i), Lt(i, hi));

        private int _atoms;

        /// <summary>A fresh atom: a name a binder's body is made of, then closed over (Nameless).</summary>
        private KVar Atom() => new KVar(Nameless.AtomPrefix + _atoms++) { Atom = true };

        /// <summary>forall (or exists) i in [lo, hi): body, i an atom in it (and in the triggers').</summary>
        private static KQuant Over(KExpr lo, KExpr hi, KVar i, KExpr body, bool forall = true, KExpr[] trigger = null, int weight = 0) =>
            new KQuant(forall, "int", Nameless.Close(Between(lo, i, hi), i), Nameless.Close(body, i), trigger?.Select(t => Nameless.Close(t, i)).ToArray()) { Weight = weight };

        /// <summary>A term as it leaves the lowering of queries: no index dangling, no atom free in it.</summary>
        private static KExpr Named(KExpr e) => Nameless.Leaving(e);

        /// <summary>
        /// A pure lambda's body (one expression, writing nothing, calling only functions), and its parameters. With a
        /// contract (Spec.Requires and the like before its value): for the reader, which calls the lambda where it
        /// applies it, so its precondition is checked of each element it is given.
        /// </summary>
        private (IOperation body, IParameterSymbol p1, IParameterSymbol p2)? PureLambda(IOperation arg, bool contract = false)
        {
            // (a lambda made a delegate, or quoted as an expression tree, Queryable's)
            var fn = Unconverted(arg) is IDelegateCreationOperation dc ? dc.Target as IAnonymousFunctionOperation ?? LambdaOf(dc.Target) ?? LambdaBySymbol(dc.Target) ?? MethodGroupLambda(dc.Target)
                   : Unconverted(arg) is IAnonymousFunctionOperation quoted ? quoted
                   : Unconverted(arg) is IFlowAnonymousFunctionOperation fq ? LambdaBySymbol(fq) : null;
            if (fn == null || fn.Body.Operations.Length == 0 || !(fn.Body.Operations[^1] is IReturnOperation { ReturnedValue: { } body }) ||
                fn.Body.Operations.Length > 1 && !(contract && fn.Body.Operations.Take(fn.Body.Operations.Length - 1).All(s =>
                    s is IExpressionStatementOperation { Operation: IInvocationOperation { TargetMethod: { Name: "Requires" or "Ensures" or "Reads" or "Modifies" } clause } } && SpecSymbols.IsSpecClass(clause.ContainingType))))
            {
                return null;
            }
            // (an expression tree writes nothing: what the reader has no term for in it is a value not known, Lowering.QueryLambdas)
            if (KernelTypes.Ef != null && InSubset(body.Type) && (IsTree(arg) || IsTree(fn)))
            {
                _trees.Add(fn);
            }
            else if (!Pure(body, fn, 0))
            {
                return null;
            }
            return (body, fn.Symbol.Parameters.ElementAtOrDefault(0), fn.Symbol.Parameters.ElementAtOrDefault(1));
        }

        /// <summary>
        /// The stages a lambda's element came through, the nearest first, where this method is a lambda LINQ to Objects
        /// applies to its source's elements: the filters, maps and operators that pass elements on before the operator
        /// it is given to, as far as the first that is none of those. Each with its lambda (null where it has none).
        /// </summary>
        private List<(IInvocationOperation stage, IOperation lambda)> StagesBefore() => StagesBefore(out _, out _);

        /// <param name="element">The lambda's parameter that is the source's element; null where none is.</param>
        /// <param name="index">Its parameter that is that element's index (the operator counts from 0); null where none is.</param>
        private List<(IInvocationOperation stage, IOperation lambda)> StagesBefore(out IParameterSymbol element, out IParameterSymbol index)
        {
            element = null;
            index = null;
            var stages = new List<(IInvocationOperation, IOperation)>();
            var decl = _decl ?? _m.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax();
            var model = decl == null ? _model : ModelAt(decl);
            if (_m.MethodKind != MethodKind.AnonymousFunction || _m.Parameters.Length == 0 || model == null ||
                !(decl?.Parent is Microsoft.CodeAnalysis.CSharp.Syntax.ArgumentSyntax { Parent: Microsoft.CodeAnalysis.CSharp.Syntax.ArgumentListSyntax { Parent: Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax applied } }) ||
                !(model.GetOperation(applied) is IInvocationOperation call) || !IsEnumerableCall(call.TargetMethod) || call.Arguments.Length < 2)
            {
                return stages;
            }
            // (which of its parameters is an element of the source: the one of the source's element type; a fold's
            // step has two where its accumulator is of that type, and its element is the second)
            var given = call.Arguments.FirstOrDefault(x => x.Value.Syntax == decl)?.Parameter?.OriginalDefinition.Type as INamedTypeSymbol;
            var from = call.TargetMethod.OriginalDefinition.Parameters[0].Type as INamedTypeSymbol;
            if (given?.DelegateInvokeMethod is not { Parameters.Length: >= 1 } invoke || from is not { TypeArguments.Length: 1 })
            {
                return stages;
            }
            var typed = invoke.Parameters.Where(x => SymbolEqualityComparer.Default.Equals(x.Type, from.TypeArguments[0])).ToList();
            int which = typed.Count == 1 ? typed[0].Ordinal : typed.Count == 2 && call.TargetMethod.Name == "Aggregate" ? typed[1].Ordinal : -1;
            if (which < 0 || which >= _m.Parameters.Length)
            {
                return stages;
            }
            element = _m.Parameters[which];
            // (an operator's lambda of an element and an int: the int is the element's index)
            if (which == 0 && invoke.Parameters.Length == 2 && invoke.Parameters[1].Type.SpecialType == SpecialType.System_Int32 && _m.Parameters.Length == 2)
            {
                index = _m.Parameters[1];
            }
            IOperation source = Unconverted(call.Arguments.OrderBy(x => x.Parameter.Ordinal).First().Value);
            while (source is IInvocationOperation stage && IsEnumerableCall(stage.TargetMethod) && stage.Arguments.Length >= 1)
            {
                var ordered = stage.Arguments.OrderBy(x => x.Parameter.Ordinal).ToList();
                switch (stage.TargetMethod.Name)
                {
                    case "Where" or "TakeWhile" or "Select" when ordered.Count == 2:
                        stages.Add((stage, ordered[1].Value));
                        break;
                    case "Skip" or "Take" or "SkipWhile" or "AsEnumerable" or "OrderBy" or "OrderByDescending" or "ThenBy" or "ThenByDescending" or "Reverse" or "Distinct" or "ToList" or "ToArray":
                        stages.Add((stage, null));
                        break;
                    default:
                        return stages;
                }
                source = Unconverted(ordered[0].Value);
            }
            return stages;
        }

        /// <summary>
        /// A lambda LINQ to Objects applies is verified on its own, of any element; but its element is one its source
        /// gives, and its index, where it takes one, is one the operator counts. Past a filter, it met the predicate: the stages run one after another for each element, and a
        /// predicate that is pure changed nothing, so it holds here. Past a map, it is what the selector gave of some
        /// element of the map's source. Past a stage that reads its whole source first (a sort), the program may have
        /// run between the predicate and here: only what is of the element alone is still so.
        /// </summary>
        private void SourceFacts()
        {
            var stages = StagesBefore(out var given, out var counted);
            KExpr element = given == null ? null : new KVar(Local(given));
            // (its index is one of a sequence: from 0, and below the most elements there can be)
            if (counted != null)
            {
                Emit(KAssume.Of(AndAlso(Le(KLit.Zero, new KVar(Local(counted))), Lt(new KVar(Local(counted)), KLit.Of(int.MaxValue))), Why.Library));
            }
            bool atOnce = true;
            foreach (var (stage, lambda) in stages)
            {
                if (lambda == null)
                {
                    atOnce &= stage.TargetMethod.Name is "Skip" or "Take" or "SkipWhile" or "AsEnumerable";
                    continue;
                }
                bool map = stage.TargetMethod.Name == "Select";
                try
                {
                    if (PureLambda(lambda) is not { } f)
                    {
                        if (map)
                        {
                            return;
                        }
                        continue;
                    }
                    _applying++;
                    KExpr read;
                    try
                    {
                        read = Spec(f.body, null);
                    }
                    finally
                    {
                        _applying--;
                    }
                    bool kept = atOnce || OfAlone(read, "q$" + f.p1.Name, f.p2 == null ? null : "q$" + f.p2.Name);
                    if (!kept && map)
                    {
                        return;
                    }
                    if (!kept)
                    {
                        continue;
                    }
                    // (a lambda of the element and its index: of the element at some index)
                    if (f.p2 != null)
                    {
                        var index = new KVar(Declare("t$" + _temps++, f.p2.Type));
                        Emit(KHavoc.Of(index.Name));
                        Emit(KAssume.Of(AndAlso(Le(KLit.Zero, index), Lt(index, KLit.Of(int.MaxValue))), Why.Library));
                        read = KLet.Of("q$" + f.p2.Name, index, read);
                    }
                    if (!map)
                    {
                        LinqFact(KLet.Of("q$" + f.p1.Name, element, read), lambda.Syntax);
                        continue;
                    }
                    var before = new KVar(Declare("t$" + _temps++, f.p1.Type));
                    Emit(KHavoc.Of(before.Name));
                    LinqFact(Eq(element, KLet.Of("q$" + f.p1.Name, before, read)), lambda.Syntax);
                    element = before;
                }
                catch (NotTranslated)
                {
                    return;
                }
            }
        }

        /// <summary>Is a term of an element (and its index) alone: no memory read, no other variable (a captured one may change)?</summary>
        private static bool OfAlone(KExpr e, string name, string index = null) => e switch
        {
            KLit or KBound => true,
            KVar v => v.Name == name || v.Name == index,
            KOp op => op.Args.All(x => OfAlone(x, name, index)),
            KArith a => OfAlone(a.Left, name, index) && OfAlone(a.Right, name, index),
            KConv c => OfAlone(c.Value, name, index),
            KLet l => OfAlone(l.Value, name, index) && OfAlone(l.Body, name, index),
            _ => false,
        };

        /// <summary>
        /// Does an expression write nothing and call only functions: of a lambda's body (fn), or of a method of the
        /// program read where a lambda calls it (fn null; InlinedBody), depth calls deep.
        /// </summary>
        private bool Pure(IOperation body, IAnonymousFunctionOperation fn, int depth)
        {
            // (a database query's scalar in it, a correlated subquery: SQL's, not code that runs, #129)
            var subqueries = fn == null ? new List<IInvocationOperation>() : body.DescendantsAndSelf().OfType<IInvocationOperation>().Where(s => Subquery(s, fn) || GivenContains(s, fn)).ToList();
            // (an EF entry read, Lowering.EfEntries': the lambda naming its column is an expression tree EF reads)
            var columns = body.DescendantsAndSelf().OfType<IAnonymousFunctionOperation>().Where(ColumnLambda).ToList();
            // (a lambda given to a member the reader reads that makes an object: the reader's, where it applies it, MadeOfEach)
            var makers = _nestedReads == 0 ? new List<IAnonymousFunctionOperation>()
                : body.Descendants().OfType<IAnonymousFunctionOperation>().Where(g => GivenToDefinition(g) && MadeBy(g) != null).ToList();
            foreach (var op in body.DescendantsAndSelf().Where(o => !subqueries.Any(s => s == o || s.Descendants().Contains(o)) && !columns.Any(c => c == o || c.Descendants().Contains(o)) &&
                                                                    !makers.Any(g => g.Descendants().Contains(o))))
            {
                switch (op)
                {
                    case IAssignmentOperation a when a.Parent is IAnonymousObjectCreationOperation: break; // (new { x, y = e }: its members, not writes)
                    // (a data value made, a record's: a value, as a specification makes it, #129)
                    case IObjectCreationOperation dv when IsData(dv.Type) && dv.Constructor != null && dv.Initializer == null: break;
                    // (a call of a member with a definition, and a lambda it is given: read by the definition, where the
                    // reader applies this one, Lowering.Queries' NestedValue)
                    case IAnonymousFunctionOperation given when _nestedReads > 0 && GivenToDefinition(given):
                        _nestedReads++;
                        break;
                    case IAssignmentOperation _: case IIncrementOrDecrementOperation _: case IObjectCreationOperation _: case IArrayCreationOperation _:
                    case ICollectionExpressionOperation _: case IAnonymousFunctionOperation _: case IAwaitOperation _:
                        return false;
                    // (bound as the program runs: code that isn't known)
                    case var unbound when IsDynamicOperation(unbound):
                        return false;
                    case IInvocationOperation defined when _nestedReads > 0 && DefinitionOf(defined.TargetMethod) is IMethodSymbol definition && Readable(definition):
                        _nestedReads++;
                        break;
                    // (a group's count, of a parameter: GroupValue's)
                    case IInvocationOperation gc when IsEnumerableCall(gc.TargetMethod) && gc.TargetMethod.Name is "Count" or "LongCount" && gc.Arguments.Length == 1 &&
                                                      Unconverted(gc.Arguments[0].Value) is IParameterReferenceOperation gp && fn != null && fn.Symbol.Parameters.Contains(gp.Parameter, SymbolEqualityComparer.Default):
                        break;
                    case IInvocationOperation er when EntryReadOnly(er):
                        break;
                    // (a library's call that reaches none of the program's objects, where a selector maps each element once)
                    case IInvocationOperation quiet when _quietCalls > 0 && QuietLibraryCall(quiet):
                        break;
                    // (a method of the program, read as its body where it's called)
                    case IInvocationOperation ic when depth < 3 && InlinedBody(ic) is var (locals, result) &&
                                                      locals.All(l => Pure(l.value, null, depth + 1)) && Pure(result, null, depth + 1):
                        break;
                    case IInvocationOperation inv when !(_isFunction(inv.TargetMethod.OriginalDefinition) || inv.TargetMethod.ContainingType?.ToDisplayString() == "System.Math" ||
                                                        BuiltIn(inv) ||
                                                        SpecSymbols.IsSpecClass(inv.TargetMethod.ContainingType) ||
                                                        // (a string's [Pure] member with a stub, a list's Contains: as a specification reads them)
                                                        IsStub(inv.TargetMethod.OriginalDefinition) || StringEquals(inv) != null || DatabaseFunction(inv) || EfProperty(inv) != null ||
                                                        // (a collection's [Pure] member: a set's Contains, a dictionary's ContainsKey, a stack's Peek)
                                                        inv.Instance != null && _inDatabase == 0 && CollectionFunction(inv.TargetMethod) != null ||
                                                        // (a state function: a set's Contains through its interface)
                                                        inv.Instance != null && _inDatabase == 0 && IsStateFunction(inv.TargetMethod) ||
                                                        inv.Instance != null && CollectionKind(CollectionOf(inv.Instance.Type)) == "List" && inv.TargetMethod.Name == "Contains" && inv.Arguments.Length == 1):
                        return false;
                }
            }
            return true;
        }

        /// <summary>
        /// A lambda is being tested for the reader (Lowering.Queries' DefinitionValue): calls in it of members with
        /// definitions are functions too, read by their definitions. More than 1: it has such calls.
        /// </summary>
        private int _nestedReads;

        /// <summary>Is a lambda an argument of a call of a member with a definition the reader reads?</summary>
        private static bool GivenToDefinition(IAnonymousFunctionOperation fn)
        {
            IOperation up = fn.Parent;
            while (up is IDelegateCreationOperation or IConversionOperation)
            {
                up = up.Parent;
            }
            return up is IArgumentOperation { Parent: IInvocationOperation call } && DefinitionOf(call.TargetMethod) is IMethodSymbol definition && Readable(definition);
        }

        /// <summary>Selectors being read whose library calls of scalars may be values not known (QuietLibraryCall).</summary>
        private int _quietCalls;

        /// <summary>The index of the element a selector is applied to, while it is (Apply): what such a call's value is of.</summary>
        private KExpr _applyIndex;

        /// <summary>
        /// A library's method the verifier has the meaning of with no contract: Math's Min, Max and Abs, a string's
        /// Equals, char's ASCII tests, the floats' members. A specification reads it by that meaning, in a lambda too.
        /// </summary>
        private bool BuiltIn(IInvocationOperation inv) =>
            IntegerMath(inv) || StringEquals(inv) != null || AsciiTest(inv.TargetMethod) && inv.Arguments.Length == 1 || FloatMember(inv.TargetMethod) != null;

        /// <summary>
        /// A library's method the program has no contract of and the verifier no meaning (BuiltIn), static or of a
        /// value or a string, given only values, strings and the library's own objects (a TimeZoneInfo): it reaches
        /// none of the program's objects, so it changes nothing the program reads. What it gives isn't known, nor that
        /// it gives the same again; it may throw.
        /// </summary>
        private bool QuietLibraryCall(IInvocationOperation inv)
        {
            var m = inv.TargetMethod;
            return m.DeclaringSyntaxReferences.Length == 0 && m.MethodKind == MethodKind.Ordinary && !m.ReturnsVoid && InSubset(m.ReturnType) &&
                   (m.ReturnType.IsValueType || IsString(m.ReturnType)) && !BuiltIn(inv) &&
                   !_isFunction(m.OriginalDefinition) && !IsStub(m.OriginalDefinition) && !SpecSymbols.IsSpecClass(m.ContainingType) &&
                   !IsEnumerableCall(m) && !IsQueryableMethod(m) && !(KernelTypes.Ef != null && IsEfMethod(m)) &&
                   (inv.Instance == null || inv.Instance.Type is { IsValueType: true } || IsString(inv.Instance.Type)) &&
                   m.Parameters.All(p => p.RefKind == RefKind.None && (p.Type.IsValueType || IsString(p.Type) || LibraryOwn(p.Type)) && !IsFunc(p.Type)) &&
                   new[] { inv.Instance }.Concat(inv.Arguments.Select(a => a.Value)).Where(x => x != null).All(PlainRead);
        }

        /// <summary>
        /// An object of a library's sealed class, not generic, that no code of the program's runs through (FieldEffects'
        /// HandsOver): the library's own, which holds nothing of the program's.
        /// </summary>
        private static bool LibraryOwn(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Class, IsSealed: true, Arity: 0, SpecialType: SpecialType.None } c && c.DeclaringSyntaxReferences.Length == 0 &&
            c.ContainingType == null && KernelTypes.HandsOver?.Invoke(c) == false;

        /// <summary>
        /// What a quiet library call is given, read as a specification reads it: parameters, locals, constants, the
        /// fields and auto-properties of the program's objects (a library's property isn't one: not known there), and
        /// what another such call gives.
        /// </summary>
        private bool PlainRead(IOperation x) => x.DescendantsAndSelf().All(o => o switch
        {
            IInvocationOperation inner => QuietLibraryCall(inner),
            IParameterReferenceOperation or ILocalReferenceOperation or ILiteralOperation or IConversionOperation or IInstanceReferenceOperation or IArgumentOperation => true,
            IFieldReferenceOperation f => f.Field.DeclaringSyntaxReferences.Length > 0 || f.Field.IsConst,
            // (and a data value's parts: a record's, an anonymous object's)
            IPropertyReferenceOperation p => (IsField(p.Property) || FieldEffects.IsStaticFixed(p.Property)) && p.Property.DeclaringSyntaxReferences.Length > 0 ||
                DataTypes.IsDataField(p.Property.OriginalDefinition) || p.Property.ContainingType?.IsAnonymousType == true,
            _ => o.ConstantValue.HasValue,
        });

        /// <summary>
        /// A quiet library call's value in a selector applied to the element at an index: a value of that index, of a
        /// map made for this reading, of the call's type; its receiver and arguments are still read (they must be well-defined).
        /// </summary>
        private KExpr QuietValue(IOperation inv, IMethodSymbol member, IEnumerable<IOperation> given, IParameterSymbol result)
        {
            var values = LinqMapTerm(TypeOf(inv.Type), "int");
            // (values of the call's type: not null where the member's result isn't, as a call's is where a statement makes it)
            if (IsNullable(inv.Type) && NotNullResult(member))
            {
                var each = "q$c" + _linq++;
                ShapeFact(KQuant.ForAll(each, NotNull(Sel(values, new KVar(each)))), inv.Syntax);
            }
            KExpr value = Sel(values, _applyIndex);
            foreach (var read in given.Where(x => x != null))
            {
                value = KLet.Of("q$u" + _temps++, Spec(read, result), value);
            }
            return value;
        }

        /// <summary>
        /// A method of the program a lambda calls, read as its body where it's called: an ordinary one, not virtual, async
        /// or generic, of plain parameters, static or of this object, whose body declares locals, each with a value, and
        /// returns one; those and what it returns. Else null.
        /// </summary>
        private (List<(ILocalSymbol local, IOperation value)> locals, IOperation result)? InlinedBody(IInvocationOperation call)
        {
            var m = call.TargetMethod;
            // (the program's own: not a stub's, a function's or the Spec library's)
            if (m.MethodKind != MethodKind.Ordinary || _isFunction(m.OriginalDefinition) || IsStub(m.OriginalDefinition) || SpecSymbols.IsSpecClass(m.ContainingType) ||
                m.ContainingNamespace?.ToDisplayString().StartsWith(SpecSymbols.Namespace) == true || m.IsVirtual || m.IsAbstract || m.IsOverride || m.IsExtern || m.IsAsync ||
                // (a generic one only where it gives an EF entry, of its type parameter's entity: Lowering.EfEntries reads it by name)
                m.IsGenericMethod && !IsEntryType(m.ReturnType) ||
                m.Parameters.Any(p => p.RefKind != RefKind.None) || !(m.IsStatic ? call.Instance == null : call.Instance is IInstanceReferenceOperation) ||
                call.Arguments.Any(a => a.ArgumentKind != ArgumentKind.Explicit) ||
                m.DeclaringSyntaxReferences.Length != 1 || m.DeclaringSyntaxReferences[0].GetSyntax() is not Microsoft.CodeAnalysis.CSharp.Syntax.MethodDeclarationSyntax decl ||
                KernelTypes.Compilation.ModelOf(decl.SyntaxTree).GetOperation(decl) is not IMethodBodyOperation body || (body.ExpressionBody ?? body.BlockBody) is not IBlockOperation block)
            {
                return null;
            }
            var locals = new List<(ILocalSymbol, IOperation)>();
            var ops = block.Operations;
            for (int k = 0; k < ops.Length - 1; k++)
            {
                if (ops[k] is not IVariableDeclarationGroupOperation { Declarations: [{ Declarators: [var d] } g] } || (d.Initializer ?? g.Initializer)?.Value is not IOperation value)
                {
                    return null;
                }
                locals.Add((d.Symbol, value));
            }
            return ops.Length > 0 && ops[^1] is IReturnOperation { ReturnedValue: { } result } ? (locals, result) : null;
        }

        /// <summary>Parameters of a method being read as its body (InlinedBody): their values where it's called.</summary>
        private readonly Dictionary<IParameterSymbol, KExpr> _boundParams = new Dictionary<IParameterSymbol, KExpr>(SymbolEqualityComparer.Default);

        /// <summary>A call InlinedBody reads, in a specification: its body, of the call's arguments and its locals' values.</summary>
        private KExpr SpecInlined(IInvocationOperation call, IParameterSymbol result) => WithInlined(call, result, value => Spec(value, result));

        /// <summary>What is read of a call's body (InlinedBody), its parameters the call's arguments and its locals their values.</summary>
        private T WithInlined<T>(IInvocationOperation call, IParameterSymbol result, System.Func<IOperation, T> read)
        {
            var (locals, value) = InlinedBody(call).Value;
            var args = call.Arguments.Select(a => (a.Parameter.OriginalDefinition, Spec(a.Value, result))).ToList();
            var saved = new Dictionary<IParameterSymbol, KExpr>(_boundParams, SymbolEqualityComparer.Default);
            try
            {
                foreach (var (p, v) in args)
                {
                    _boundParams[p] = v;
                }
                foreach (var (l, init) in locals)
                {
                    _bound[l] = Spec(init, result);
                }
                return read(value);
            }
            finally
            {
                _boundParams.Clear();
                foreach (var kv in saved)
                {
                    _boundParams[kv.Key] = kv.Value;
                }
                foreach (var (l, _) in locals)
                {
                    _bound.Remove(l);
                }
            }
        }

        /// <summary>
        /// EF.Property&lt;T&gt;(row, "Name") of a constant name, a column's value by name (a shadow column's, that the class
        /// hasn't): the name; else null.
        /// </summary>
        private static string EfProperty(IInvocationOperation inv) =>
            KernelTypes.Ef != null && inv.TargetMethod is { Name: "Property", IsStatic: true, IsGenericMethod: true } m && m.ContainingType?.ToDisplayString() == "Microsoft.EntityFrameworkCore.EF" &&
            inv.Arguments.Length == 2 && inv.Arguments.OrderBy(a => a.Parameter.Ordinal).Last().Value.ConstantValue is { HasValue: true, Value: string name } ? name : null;

        /// <summary>
        /// EF.Property's value (EfProperty): the class's property of the name, where it maps one; a shadow column's, a
        /// value of the row not known (a map fresh at each application).
        /// </summary>
        private KExpr EfPropertyValue(IInvocationOperation inv, string name, IParameterSymbol result)
        {
            var row = Unconverted(inv.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value);
            var x = Spec(row, result);
            if (KernelTypes.Ef.EntityOf(row.Type) is EfModel.Entity e &&
                EfModel.PropertiesOf(e.Type).FirstOrDefault(p => p.Name == name) is IPropertySymbol p && IsField(p) && SymbolEqualityComparer.Default.Equals(p.Type, inv.Type))
            {
                _p.AddField(p.OriginalDefinition);
                return Column(p, x);
            }
            if (!InSubset(inv.Type))
            {
                throw new NotTranslated("EF.Property of " + inv.Type);
            }
            return Sel(new KVar(ValueMap(inv.Type)), x);
        }

        /// <summary>
        /// A database query of a scalar in a database query's lambda, correlated by the lambda's row (its only parameter
        /// of it): of a type a column holds, a value type, a string, a data value or a class it converts to (ColumnClass),
        /// and none of the lambda's other parameters.
        /// </summary>
        private bool Subquery(IInvocationOperation s, IAnonymousFunctionOperation fn) =>
            KernelTypes.Ef != null && fn.Symbol.Parameters.Length == 1 && KernelTypes.Ef.EntityOf(fn.Symbol.Parameters[0].Type) != null &&
            (s.Type?.IsValueType == true || IsString(s.Type) || IsData(s.Type) || ColumnClass(s.Type)) && InSubset(s.Type) && (IsQueryableMethod(s.TargetMethod) || IsEfMethod(s.TargetMethod)) &&
            DatabaseRoot(s, out _) != null &&
            !s.Descendants().OfType<IParameterReferenceOperation>().Any(r => r.Parameter.ContainingSymbol is IMethodSymbol { MethodKind: MethodKind.AnonymousFunction } pm &&
                                                                           !SymbolEqualityComparer.Default.Equals(pm, fn.Symbol) && !s.Descendants().OfType<IAnonymousFunctionOperation>().Any(f => SymbolEqualityComparer.Default.Equals(f.Symbol, pm)));

        /// <summary>
        /// In a database query's lambda of a row, Contains of a list or sequence it captures through its interface
        /// (IReadOnlyList's, Enumerable.Contains): SQL's IN, a value of the row not known here (#129).
        /// </summary>
        private bool GivenContains(IInvocationOperation s, IAnonymousFunctionOperation fn)
        {
            if (KernelTypes.Ef == null || s.TargetMethod.Name != "Contains" || fn.Symbol.Parameters.Length != 1 || KernelTypes.Ef.EntityOf(fn.Symbol.Parameters[0].Type) == null)
            {
                return false;
            }
            var args = s.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            var source = IsEnumerableCall(s.TargetMethod) && args.Count == 2 ? Unconverted(args[0].Value) : s.Instance != null && args.Count == 1 ? Unconverted(s.Instance) : null;
            IOperation arg = fn;
            while (arg?.Parent is IConversionOperation or IDelegateCreationOperation or IParenthesizedOperation)
            {
                arg = arg.Parent;
            }
            return source is IParameterReferenceOperation or ILocalReferenceOperation or IFieldReferenceOperation && (IsSequence(source.Type) || IsCollectionInterface(source.Type)) &&
                   arg?.Parent is IArgumentOperation { Parent: IInvocationOperation q } && (IsQueryableMethod(q.TargetMethod) || IsEfMethod(q.TargetMethod));
        }

        /// <summary>
        /// A correlated subquery's value (Subquery), where its lambda is applied: of its row, a value not known (a map
        /// fresh at each application).
        /// </summary>
        private KExpr SubqueryValue(IInvocationOperation s) =>
            Sel(new KVar(ValueMap(s.Type)), new KVar("q$" + (SubqueryLambda(s) ?? throw new NotTranslated("a subquery outside its lambda")).Symbol.Parameters[0].Name));

        /// <summary>The lambda a captured list's Contains (GivenContains) is in, where it is one; else null.</summary>
        private IAnonymousFunctionOperation GivenContainsLambda(IInvocationOperation s)
        {
            IAnonymousFunctionOperation fn = null;
            for (var up = s.Parent; up != null && fn == null; up = up.Parent)
            {
                fn = up as IAnonymousFunctionOperation;
            }
            return fn != null && GivenContains(s, fn) ? fn : null;
        }

        /// <summary>The lambda of a Queryable or EF operator a subquery is in (an expression tree EF translates), where it is one (Subquery).</summary>
        private IAnonymousFunctionOperation SubqueryLambda(IInvocationOperation s)
        {
            IAnonymousFunctionOperation fn = null;
            for (var up = s.Parent; up != null && fn == null; up = up.Parent)
            {
                fn = up as IAnonymousFunctionOperation;
            }
            IOperation arg = fn;
            while (arg?.Parent is IConversionOperation or IDelegateCreationOperation or IParenthesizedOperation)
            {
                arg = arg.Parent;
            }
            return fn != null && Subquery(s, fn) && arg?.Parent is IArgumentOperation { Parent: IInvocationOperation q } && (IsQueryableMethod(q.TargetMethod) || IsEfMethod(q.TargetMethod)) ? fn : null;
        }

        /// <summary>
        /// A selector that makes an object of a class: a positional record's constructor of values, or a constructor
        /// that runs only its class's initializers (InitializersRun) with an initializer setting auto-properties to
        /// values; each value pure, the object initializer's of the lambda's parameter. Written in the lambda, or in a
        /// method of the program the lambda (or a method group) calls and does nothing else, read as its body
        /// (InlinedBody). The creation, the parameter, each member with its value, and that call; else null.
        /// </summary>
        private (IObjectCreationOperation made, IParameterSymbol p, List<(ISymbol member, IOperation value)> members, IInvocationOperation through)? MadeSelector(IOperation arg) =>
            GivenLambda(arg) is { Symbol.Parameters: [var p] } fn && MadeBy(fn) is var (made, members, through) ? (made, p, members, through) : null;

        /// <summary>The lambda an argument is: written there, held by a variable, a query clause's, or a method group's.</summary>
        private IAnonymousFunctionOperation GivenLambda(IOperation arg) =>
            Unconverted(arg) is IDelegateCreationOperation dc ? dc.Target as IAnonymousFunctionOperation ?? LambdaOf(dc.Target) ?? LambdaBySymbol(dc.Target) ?? MethodGroupLambda(dc.Target)
            : Unconverted(arg) is IAnonymousFunctionOperation quoted ? quoted
            : Unconverted(arg) is IFlowAnonymousFunctionOperation fq ? LambdaBySymbol(fq) : null;

        /// <summary>
        /// The object a lambda makes (MadeSelector's, of any parameters): the creation, each member with its value (what
        /// the object's initializer sets it to; else what its own initializer does), and the call it is made through.
        /// </summary>
        private (IObjectCreationOperation made, List<(ISymbol member, IOperation value)> members, IInvocationOperation through)? MadeBy(IAnonymousFunctionOperation fn)
        {
            if (fn == null || fn.Body.Operations.Length != 1 || fn.Body.Operations[0] is not IReturnOperation { ReturnedValue: { } body })
            {
                return null;
            }
            IInvocationOperation through = null;
            var locals = new List<(ILocalSymbol local, IOperation value)>();
            if (_inDatabase == 0 && Unconverted(body) is IInvocationOperation call && call.TargetMethod.DeclaringSyntaxReferences.Length > 0 && InlinedBody(call) is var (ls, value))
            {
                through = call;
                locals = ls;
                body = value;
            }
            if (Unconverted(body) is not IObjectCreationOperation oc || MembersMade(oc, out var unkept) is not { } members)
            {
                return null;
            }
            // (a value that makes an object in turn, MakesOnly: where the reader makes the objects, MadeOfEach)
            bool nested = _inDatabase == 0;
            if (!unkept.All(v => InItsFile(v, () => Pure(v, null, 0)) || nested && MakesOnly(v)))
            {
                return null;
            }
            // (each value pure, as a lambda's body is: the call's arguments and its locals' values too; LINQ to Objects'
            // may call a library's method of scalars, QuietLibraryCall)
            _quietCalls += _inDatabase == 0 ? 1 : 0;
            try
            {
                var read = locals.Select(x => x.value).Concat(through?.Arguments.Select(a => a.Value) ?? Enumerable.Empty<IOperation>());
                if (!read.All(v => Pure(v, null, 0)) || !members.All(m => InItsFile(m.value, () => Pure(m.value, null, 0)) || nested && MakesOnly(m.value)))
                {
                    return null;
                }
            }
            finally
            {
                _quietCalls -= _inDatabase == 0 ? 1 : 0;
            }
            return (oc, members, through);
        }

        /// <summary>
        /// What an object creation gives the new object's members, where it runs nothing else: a positional record's
        /// constructor, each property its argument; or a constructor that runs only its class's initializers
        /// (InitializersRun) with an initializer of auto-properties, each what that sets it to, else what its own
        /// initializer does. unkept: the initializers' values of members the kernel doesn't keep. Null for any other.
        /// </summary>
        private List<(ISymbol member, IOperation value)> MembersMade(IObjectCreationOperation oc, out List<IOperation> unkept)
        {
            unkept = new List<IOperation>();
            if (oc.Constructor is not { } ctor || !IsClass(oc.Type) || IsCollection(oc.Type))
            {
                return null;
            }
            var members = new List<(ISymbol member, IOperation value)>();
            if (oc.Initializer == null && PositionalRecord(ctor))
            {
                // (a property the kernel keeps, its value; one it doesn't, a value of the record's own, nothing said of it)
                foreach (var a in oc.Arguments)
                {
                    if (oc.Type.GetMembers(a.Parameter.Name).OfType<IPropertySymbol>().FirstOrDefault() is IPropertySymbol rp && IsField(rp))
                    {
                        members.Add((rp, a.Value));
                    }
                }
            }
            else if (oc.Initializer == null && ParametersStored(ctor) is { } stored)
            {
                foreach (var (member, parameter) in stored)
                {
                    if (oc.Arguments.FirstOrDefault(x => x.Parameter.Ordinal == parameter.Ordinal) is not { } given)
                    {
                        return null;
                    }
                    members.Add((member, given.Value));
                }
                // (one it doesn't store is evaluated all the same)
                unkept.AddRange(oc.Arguments.Where(x => !stored.Any(m => m.parameter.Ordinal == x.Parameter.Ordinal)).Select(x => x.Value));
            }
            else if (ctor.Parameters.Length == 0 && InitializersRun((INamedTypeSymbol)oc.Type) is { } run)
            {
                // (with an initializer, or none: new Cell())
                foreach (var init in oc.Initializer?.Initializers ?? System.Collections.Immutable.ImmutableArray<IOperation>.Empty)
                {
                    if (init is not ISimpleAssignmentOperation { Target: IPropertyReferenceOperation { Property: var ip, Instance: IInstanceReferenceOperation }, Value: var v } || !IsField(ip))
                    {
                        return null;
                    }
                    members.Add((ip, v));
                }
                // (a member's own initializer runs first: its value, where the object's initializer sets nothing else;
                // of a member the kernel doesn't keep, or one set again, only that it runs nothing more)
                foreach (var (member, own) in run)
                {
                    if (IsField(member) && !members.Any(m => SymbolEqualityComparer.Default.Equals(m.member.OriginalDefinition, member.OriginalDefinition)))
                    {
                        members.Add((member, own));
                    }
                    else
                    {
                        unkept.Add(own);
                    }
                }
            }
            else
            {
                return null;
            }
            return members;
        }

        /// <summary>
        /// Does a value make an object and nothing else? A class of the program's by a creation that runs nothing else
        /// (MembersMade), each member's value a function or such a value in turn; or a library's collection by a
        /// constructor that has a contract, of arguments that are functions (CollectionMade).
        /// </summary>
        private bool MakesOnly(IOperation value, int depth = 0)
        {
            // (a class whose initializer makes one of its own never finishes)
            if (depth > 4)
            {
                return false;
            }
            // (nothing here may throw unseen: a library's call of scalars is a function only where a selector's value is read)
            int quiet = _quietCalls;
            _quietCalls = 0;
            try
            {
                bool Function(IOperation v) => InItsFile(v, () => Pure(v, null, 0));
                if (CollectionMade(value) is var (_, arguments))
                {
                    return arguments.All(Function);
                }
                return Unconverted(value) is IObjectCreationOperation oc && MembersMade(oc, out var unkept) is { } members &&
                       members.Select(m => m.value).Concat(unkept).All(v => Function(v) || MakesOnly(v, depth + 1));
            }
            finally
            {
                _quietCalls = quiet;
            }
        }

        /// <summary>
        /// A library's collection made by a constructor that has a contract, new List&lt;T&gt;(), or by [] where C# makes
        /// it with one: the constructor and its arguments. Null for any other value.
        /// </summary>
        private (IMethodSymbol constructor, List<IOperation> arguments)? CollectionMade(IOperation value)
        {
            bool ByContract(IMethodSymbol c) => _contractOf?.Invoke(c.OriginalDefinition) is Contract { IsStub: true };
            switch (Unconverted(value))
            {
                case IObjectCreationOperation { Initializer: null, Constructor: { } c } oc when IsCollection(oc.Type) && ByContract(c) && oc.Arguments.All(a => a.Parameter.RefKind == RefKind.None):
                    return (c, oc.Arguments.OrderBy(a => a.Parameter.Ordinal).Select(a => a.Value).ToList());
                case ICollectionExpressionOperation { Elements.Length: 0, ConstructMethod: { MethodKind: MethodKind.Constructor, Parameters.Length: 0 } c } ce when IsCollection(ce.Type) && ByContract(c):
                    return (c, new List<IOperation>());
                default:
                    return null;
            }
        }

        /// <summary>
        /// A constructor that only stores parameters in its class's own members, one each: each member with its
        /// parameter. Null for any other: one that states a contract or runs a base's or an initializer, or of a class
        /// with an invariant to prove.
        /// </summary>
        private List<(ISymbol member, IParameterSymbol parameter)> ParametersStored(IMethodSymbol ctor)
        {
            var type = ctor.ContainingType.OriginalDefinition;
            if (ctor.Parameters.Length == 0 || ctor.Parameters.Any(p => p.RefKind != RefKind.None) || type.BaseType?.SpecialType != SpecialType.System_Object ||
                FieldEffects.Initializers(type).Any() || SpecSymbols.StoredChecks(type).Count > 0 || HasInvariants(type) || HasObjectInvariant(type) ||
                ctor.OriginalDefinition.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is not Microsoft.CodeAnalysis.CSharp.Syntax.ConstructorDeclarationSyntax { Initializer: null } written)
            {
                return null;
            }
            var model = written.SyntaxTree == _model.SyntaxTree ? _model : KernelTypes.TreeModel?.Invoke(written.SyntaxTree) ?? _model.Compilation.GetSemanticModel(written.SyntaxTree);
            var sets = written.Body?.Statements.Select(x => (x as Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionStatementSyntax)?.Expression) ?? new[] { written.ExpressionBody?.Expression };
            var stored = new List<(ISymbol member, IParameterSymbol parameter)>();
            foreach (var set in sets)
            {
                if (set == null || model.GetOperation(set) is not ISimpleAssignmentOperation { Target: IMemberReferenceOperation { Instance: IInstanceReferenceOperation, Member: var member }, Value: IParameterReferenceOperation { Parameter: var parameter } } ||
                    !IsField(member) || stored.Any(m => SymbolEqualityComparer.Default.Equals(m.member, member.OriginalDefinition)))
                {
                    return null;
                }
                stored.Add((member.OriginalDefinition, parameter));
            }
            return stored;
        }

        /// <summary>
        /// What a class's constructor without parameters runs, where it and its bases' run only their classes'
        /// initializers (each one nobody wrote, or empty; a library's base runs nothing of the program's): each member
        /// that has an initializer, with its value. Null where one of them runs more.
        /// </summary>
        private List<(ISymbol member, IOperation value)> InitializersRun(INamedTypeSymbol type)
        {
            var run = new List<(ISymbol, IOperation)>();
            for (var t = type.OriginalDefinition; t != null && t.SpecialType != SpecialType.System_Object && t.DeclaringSyntaxReferences.Length > 0; t = t.BaseType?.OriginalDefinition)
            {
                var ctor = t.InstanceConstructors.FirstOrDefault(c => c.Parameters.Length == 0);
                if (ctor == null || !(ctor.IsImplicitlyDeclared ||
                    ctor.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is Microsoft.CodeAnalysis.CSharp.Syntax.ConstructorDeclarationSyntax { Body.Statements.Count: 0, Initializer: null }))
                {
                    return null;
                }
                foreach (var (member, init) in FieldEffects.Initializers(t).Where(x => !IsLockObject(x.member)))
                {
                    var tree = init.SyntaxTree == _model.SyntaxTree ? _model : KernelTypes.TreeModel?.Invoke(init.SyntaxTree) ?? _model.Compilation.GetSemanticModel(init.SyntaxTree);
                    if (tree.GetOperation(init) is not ISymbolInitializerOperation { Value: { } value })
                    {
                        return null;
                    }
                    run.Add((member.OriginalDefinition, value));
                }
            }
            return run;
        }

        /// <summary>An operation read with its own file's model: an initializer's value, of a class declared in another file.</summary>
        private T InItsFile<T>(IOperation op, Func<T> read)
        {
            var model = _model;
            try
            {
                _model = op.Syntax.SyntaxTree == model.SyntaxTree ? model : KernelTypes.TreeModel?.Invoke(op.Syntax.SyntaxTree) ?? model.Compilation.GetSemanticModel(op.Syntax.SyntaxTree);
                return read();
            }
            finally
            {
                _model = model;
            }
        }

        /// <summary>A member of an object: its field.</summary>
        private KExpr Member(ISymbol member, KExpr o) => new KField { Field = member.OriginalDefinition, Instance = o, OnThis = false, At = _decl, InstanceAt = _decl };

        /// <summary>
        /// Select's new objects (MadeSelector): one of each element, different, none allocated before and each allocated
        /// now, its properties the values of its element.
        /// </summary>
        private LSeq MadeSequence(LSeq src, IObjectCreationOperation made, IParameterSymbol p, List<(ISymbol member, IOperation value)> members, IInvocationOperation through, SyntaxNode at)
        {
            // (a library's call of scalars in a value: it may throw where the elements are made)
            if (_inDatabase == 0 && (members.Any(m => Throws(m.value)) || through != null && Throws(through)))
            {
                MayThrow();
            }
            var objs = LinqMapTerm("Ref", "int");
            var index = LinqMapTerm("int", "Ref");
            var n = src.Length;
            var i = Atom();
            ShapeFact(Over(KLit.Zero, n, i, AndAlso(AndAlso(NotNull(Sel(objs, i)), Not(Sel("$Alloc", Sel(objs, i)))), Eq(Sel(index, Sel(objs, i)), i))), at);
            if (KernelTypes.Ef?.EntityOf(made.Type) is EfModel.Entity me)
            {
                var k = Atom();
                ShapeFact(Over(KLit.Zero, n, k, Isa(Sel(objs, k), me)), at);
            }
            foreach (var (m, v) in members)
            {
                _p.AddField(m.OriginalDefinition);
                var j = Atom();
                ShapeFact(Over(KLit.Zero, n, j, Eq(Member(m, Sel(objs, j)), InItsFile(v, () => Apply((v, p, null), src.Elem.At(j), j, through)))), at);
            }
            // (a constructor that runs only initializers: each field that has none, and the object's sets nothing, is its type's default)
            if (!(made.Initializer == null && PositionalRecord(made.Constructor)))
            {
                foreach (var f in InstanceFields(made.Type).Where(f => !IsTypeParameter(FieldType(f)) && !members.Any(m => SymbolEqualityComparer.Default.Equals(m.member.OriginalDefinition, f))))
                {
                    _p.AddField(f);
                    var d = Atom();
                    ShapeFact(Over(KLit.Zero, n, d, Eq(new KField { Field = f, Instance = Sel(objs, d), OnThis = false, At = _decl, InstanceAt = _decl }, Default(FieldType(f)))), at);
                }
            }
            // (allocated: these, and what was. That nothing else is isn't said: asked of any object, the one at its index
            // would be one more, whose fields hold others, asked the same, without end)
            _p.AddModifies("$Alloc");
            _p.AddAnyWrite("$Alloc");
            var r = new KVar("r$");
            var after = LinqMapTerm("bool", "Ref");
            ShapeFact(KQuant.ForAll("r$", "Ref", Implies(Sel("$Alloc", r), Sel(after, r))), at);
            var now = Atom();
            ShapeFact(Over(KLit.Zero, n, now, Sel(after, Sel(objs, now))), at);
            Emit(KRow.Of("$Alloc", null, after));
            var e = Atom();
            return new LSeq
            {
                Length = n,
                Elem = KAbs.Of(e, Sel(objs, e)),
                Type = made.Type,
            };
        }

        /// <summary>
        /// A static method group (char.IsAsciiDigit) as the lambda it stands for, (char x) =&gt; char.IsAsciiDigit(x):
        /// bound speculatively where the group is.
        /// </summary>
        private IAnonymousFunctionOperation MethodGroupLambda(IOperation target)
        {
            // (a static method, or one of this object's: this one's, where the lambda is made)
            if (!(target is IMethodReferenceOperation { Method: { IsGenericMethod: false } m } mr) || _model == null ||
                !(m.IsStatic ? mr.Instance == null : mr.Instance is IInstanceReferenceOperation && !_m.IsStatic) || m.Parameters.Any(p => p.RefKind != RefKind.None))
            {
                return null;
            }
            var format = SymbolDisplayFormat.FullyQualifiedFormat;
            var ps = string.Join(", ", m.Parameters.Select((p, i) => p.Type.ToDisplayString(format) + " x" + i));
            var call = (m.IsStatic ? m.ContainingType.ToDisplayString(format) + "." : "this.") + m.Name + "(" + string.Join(", ", m.Parameters.Select((_, i) => "x" + i)) + ")";
            var statement = Microsoft.CodeAnalysis.CSharp.SyntaxFactory.ParseStatement("var f = (" + ps + ") => " + call + ";");
            if (!Microsoft.CodeAnalysis.CSharp.CSharpExtensions.TryGetSpeculativeSemanticModel(ModelAt(target.Syntax), target.Syntax.SpanStart, statement, out var speculative))
            {
                return null;
            }
            var lambda = statement.DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.LambdaExpressionSyntax>().First();
            return speculative.GetOperation(lambda) as IAnonymousFunctionOperation;
        }

        /// <summary>x => x of a type, as a lambda read there: the key of a sort by the elements themselves. Null where it can't be read.</summary>
        private (IOperation body, IParameterSymbol p1, IParameterSymbol p2)? Itself(ITypeSymbol type, SyntaxNode at)
        {
            if (_model == null)
            {
                return null;
            }
            var statement = Microsoft.CodeAnalysis.CSharp.SyntaxFactory.ParseStatement("var f = (" + type.ToDisplayString(SymbolDisplayFormat.FullyQualifiedFormat) + " x0) => x0;");
            if (!Microsoft.CodeAnalysis.CSharp.CSharpExtensions.TryGetSpeculativeSemanticModel(ModelAt(at), at.SpanStart, statement, out var speculative))
            {
                return null;
            }
            var lambda = statement.DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.LambdaExpressionSyntax>().First();
            return speculative.GetOperation(lambda) is IAnonymousFunctionOperation fn ? PureLambda(fn) : null;
        }

        /// <summary>A lambda the control flow graph has as a flow anonymous function (a query clause's): found in the method's operations by its symbol.</summary>
        private IAnonymousFunctionOperation LambdaBySymbol(IOperation target)
        {
            if (!(target is IFlowAnonymousFunctionOperation ff) || _model == null || _decl == null)
            {
                return null;
            }
            return OperationAt(_decl)?.DescendantsAndSelf().OfType<IAnonymousFunctionOperation>().FirstOrDefault(a => SymbolEqualityComparer.Default.Equals(a.Symbol, ff.Symbol));
        }

        /// <summary>A lambda applied to an element (and its index): its body, its parameters bound.</summary>
        /// <summary>Is an operator's lambda pure: for LINQ to Objects' Select, a library's calls of scalars aside (QuietLibraryCall)?</summary>
        private bool PureSelector(IMethodSymbol m, IOperation lambda)
        {
            bool quiet = m.Name == "Select" && _inDatabase == 0;
            _quietCalls += quiet ? 1 : 0;
            try
            {
                return PureLambda(lambda) != null;
            }
            finally
            {
                _quietCalls -= quiet ? 1 : 0;
            }
        }

        /// <summary>Does an expression (and the bodies of the program's methods it calls, read in its place) call a quiet library method?</summary>
        private bool HasQuietCalls(IOperation body, int depth) =>
            body.DescendantsAndSelf().OfType<IPropertyReferenceOperation>().Any(QuietGetter) ||
            body.DescendantsAndSelf().OfType<IInvocationOperation>().Any(c => QuietLibraryCall(c) ||
                depth < 3 && c.TargetMethod.DeclaringSyntaxReferences.Length > 0 && InlinedBody(c) is var (locals, value) &&
                (locals.Any(x => HasQuietCalls(x.value, depth + 1)) || HasQuietCalls(value, depth + 1)));

        /// <summary>Lambdas being applied (Apply): where a call of the program's may be read as its body (InlinedBody).</summary>
        private int _applying;

        /// <param name="through">A call of the program's whose body f.body is of (MadeSelector): read with its parameters and locals bound.</param>
        private KExpr Apply((IOperation body, IParameterSymbol p1, IParameterSymbol p2) f, KExpr x, KExpr i = null, IInvocationOperation through = null)
        {
            KExpr e;
            // (a lambda a case of this file applies, not a definition (Lowering.Queries): verified on its own)
            if (_fromDefinition == 0 && _inDatabase == 0 && f.p1?.ContainingSymbol is IMethodSymbol { MethodKind: MethodKind.AnonymousFunction } read)
            {
                _p.UncheckedLambdas.Add(read.OriginalDefinition);
            }
            var outer = _applyIndex;
            _applying++;
            _applyIndex = i;
            _quietCalls += through != null || i != null && f.p2 == null && _inDatabase == 0 ? 1 : 0;
            try
            {
                e = through != null ? WithInlined(through, null, _ => Spec(f.body, null)) : Spec(f.body, null);
            }
            finally
            {
                _quietCalls -= through != null || i != null && f.p2 == null && _inDatabase == 0 ? 1 : 0;
                _applying--;
                _applyIndex = outer;
            }
            if (f.p2 != null)
            {
                e = KLet.Of("q$" + f.p2.Name, i ?? throw new NotTranslated("a lambda of an index"), e);
            }
            return KLet.Of("q$" + f.p1.Name, x, e);
        }

        private static ITypeSymbol ElementOf(ITypeSymbol t) =>
            t is IArrayTypeSymbol a ? a.ElementType : IsIncluding(t) ? ((INamedTypeSymbol)t).TypeArguments[0] : t is INamedTypeSymbol { TypeArguments.Length: >= 1 } n ? n.TypeArguments[n.TypeArguments.Length - 1] : null;

        /// <summary>EF's operators of the whole query met past others (Sequence), each with the table operation it applies to.</summary>
        private readonly List<(IOperation root, IInvocationOperation mod)> _deferred = new List<(IOperation, IInvocationOperation)>();

        /// <summary>A table as the operators met past others, applied to it, read it.</summary>
        private DbTable Deferred(IOperation root, DbTable table)
        {
            for (int k = _deferred.Count - 1; k >= 0; k--)
            {
                if (_deferred[k].root == root)
                {
                    table = ModifiedTable(_deferred[k].mod, table) ?? throw new NotTranslated("'" + _deferred[k].mod.TargetMethod.Name + "' past a query's operators");
                }
            }
            return table;
        }

        /// <summary>
        /// The table operation (TableOf's) an EF operator's query reads, through a filter, an order, a page and EF's
        /// operators, as Sequence unwraps them; else null.
        /// </summary>
        private IOperation DeferredRoot(IInvocationOperation mod)
        {
            IOperation op = mod.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value;
            for (int depth = 0; depth < 64 && op != null; depth++)
            {
                op = Unconverted(op);
                while (op is IFlowCaptureReferenceOperation r && _captured.TryGetValue(r.Id, out var v) ||
                       HelperSource(op) != null)
                {
                    op = Unconverted(op is IFlowCaptureReferenceOperation fc ? _captured[fc.Id] : HelperSource(op));
                }
                if (TableOf(op) != null || op is IInvocationOperation through && NavigatedTable(through) != null)
                {
                    return op;
                }
                if (op is not IInvocationOperation c || !(c.TargetMethod.Name is "Where" or "OrderBy" or "OrderByDescending" or "ThenBy" or "ThenByDescending" or "Skip" or "Take" ||
                                                          IsEfMethod(c.TargetMethod)) || c.Arguments.Length == 0)
                {
                    return null;
                }
                op = c.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value;
            }
            return null;
        }

        /// <summary>
        /// Is a captured value one its evaluation gave (an object made, a collection, what a method returned)? It is read
        /// from its capture: evaluated again, it would be another, and what was done to it since not done to that. A query
        /// isn't: it runs where it is enumerated.
        /// </summary>
        private bool MadeAlready(IOperation captured)
        {
            captured = Unconverted(captured);
            return captured.Type is ITypeSymbol t && InSubset(t) && (IsArray(t) || IsCollection(t) || IsSequence(t)) && !IsLinqGroup(t) && SourceHelper(captured) == null &&
                   TableOf(captured) == null && !(KernelTypes.Ef != null && IsLocalView(captured)) &&
                   (IsArray(t) || IsCollection(t) || !(captured is ILocalReferenceOperation l && _lazyQueries.ContainsKey(l.Local) ||
                       captured is IInvocationOperation q && (IsEnumerableCall(q.TargetMethod) || IsQueryableMethod(q.TargetMethod) || IsEfMethod(q.TargetMethod) || DefinitionOf(q.TargetMethod) != null)));
        }

        /// <summary>A LINQ source as a sequence, read now: a query of the members here, or an array, a List, a list interface.</summary>
        private LSeq Sequence(IOperation op)
        {
            var src = Unconverted(op);
            // (a query the control flow graph captured: what it captured)
            while (src is IFlowCaptureReferenceOperation r && _captured.TryGetValue(r.Id, out var v) && !MadeAlready(v) ||
                   src is ILocalReferenceOperation lq && _lazyQueries.ContainsKey(lq.Local) ||
                   HelperSource(src) != null)
            {
                src = HelperSource(src) is IOperation helped ? helped
                    : src is ILocalReferenceOperation lazy ? Unconverted(_lazyQueries[lazy.Local])
                    : Unconverted(_captured[((IFlowCaptureReferenceOperation)src).Id]);
            }
            // (a group, a value: its elements, as many as its length; one at least, as every group is)
            if (IsLinqGroup(src.Type) && ElementOf(src.Type) is ITypeSymbol member && InSubset(member) &&
                !(src is ILocalReferenceOperation looped && _groups.ContainsKey(looped.Local)) && _inDatabase == 0 && !OfDatabase(src))
            {
                var group = _evaluated != null && _evaluated.TryGetValue(src.Syntax, out var there) ? there : Hoisted(Expr(src), src.Type);
                if (_evaluated != null)
                {
                    _evaluated[src.Syntax] = group;
                }
                _ofCollection = true;
                ShapeFact(Lt(KLit.Zero, GroupLength(group)), src.Syntax);
                var at = Atom();
                return OfElementType(new LSeq
                {
                    Length = GroupLength(group),
                    Elem = KAbs.Of(at, GroupElement(group, at, member)),
                    Type = member,
                }, src.Syntax);
            }
            // (an EF operator of the whole query written past a filter, an order or a page, Include after Where: applied to
            // the table its query reads, as EF does)
            if (src is IInvocationOperation mod && IsEfMethod(mod.TargetMethod) && mod.Arguments.Length >= 1 && TableOf(src) == null &&
                DeferredRoot(mod) is IOperation root)
            {
                _deferred.Add((root, mod));
                try
                {
                    return Sequence(mod.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value);
                }
                finally
                {
                    _deferred.RemoveAt(_deferred.Count - 1);
                }
            }
            // (and of a query passed in, whose rows nothing is known of: its source's)
            if (src is IInvocationOperation onGiven && IsEfMethod(onGiven.TargetMethod) && onGiven.Arguments.Length >= 1 && TableOf(src) == null &&
                onGiven.TargetMethod.Name is "AsNoTracking" or "AsNoTrackingWithIdentityResolution" or "AsTracking" or "IgnoreQueryFilters" or "AsSplitQuery" or
                    "AsSingleQuery" or "TagWith" or "TagWithCallSite" or "Include" or "ThenInclude" && DatabaseRoot(onGiven, out _) == null)
            {
                return Sequence(onGiven.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value);
            }
            // (a table, as the query reads it; Queryable's operators, LINQ to Objects')
            if (TableOf(src) is DbTable table)
            {
                table = Deferred(src, table);
                if (table.Kept == null)
                {
                    return ReadTable(table);
                }
                // (a query kept in a local, past an operator of the whole query: its own filters still fix a key)
                var kept = ReadKept(table);
                if (RelOf(src) is { AtMostOne: true })
                {
                    ShapeFact(Le(kept.Length, KLit.One), src.Syntax);
                }
                return kept;
            }
            // (a context's local view: what it tracks of a type)
            if (KernelTypes.Ef != null && IsLocalView(src))
            {
                return LocalView((IPropertyReferenceOperation)Unconverted(src));
            }
            // (a compiled query's rows: a library call's)
            if (CompiledSequence(src) is LSeq compiled)
            {
                return compiled;
            }
            // (one that gives a collection, ToList's: no query but a value, made here and read below as any list is)
            if (src is IInvocationOperation q && (IsEnumerableCall(q.TargetMethod) || IsQueryableMethod(q.TargetMethod)) && !(IsArray(src.Type) || IsCollection(src.Type)))
            {
                return Query(q);
            }
            // (a member defined as a comprehension, the program's own or a library's by its definition: what that gives)
            if (src is IInvocationOperation dq && DefinitionOf(dq.TargetMethod) != null)
            {
                if (ReadByDefinition(dq, sequence: true) is LSeq read)
                {
                    return read;
                }
                // (the program's own has no other reading; a library's is read as it was before definitions were)
                if (IsComprehension((dq.TargetMethod.ReducedFrom ?? dq.TargetMethod).OriginalDefinition))
                {
                    throw new NotTranslated(NotRead(dq));
                }
            }
            // (a dictionary's keys or its values, in some order: as many as its Size; each key one it has, no two the
            // same, never null; each value its key's)
            if (src is IPropertyReferenceOperation { Property.Name: "Keys" or "Values", Instance: { } whole } part && CollectionKind(whole.Type) == "Dictionary" && IsCollection(whole.Type) &&
                whole.Type is INamedTypeSymbol { TypeArguments: { Length: 2 } kv } dictionary && InSubset(kv[0]) && InSubset(kv[1]))
            {
                var d = SourceObject(whole, dictionary, $"'{whole.Syntax}' might be null in '{part.Syntax}'").Name;
                _ofCollection = true;
                foreach (var m in ModelsOf(dictionary))
                {
                    _p.Models[m.Name] = m;
                }
                var count = Sel(SizeMap, new KVar(d));
                var keys = LinqMapTerm(TypeOf(kv[0]), "int");
                OfItsType(keys, count, kv[0], src.Syntax);
                var k1 = Atom();
                ShapeFact(Over(KLit.Zero, count, k1, Sel(ModelOf("Domain", dictionary).Name, new KVar(d), Key(Sel(keys, k1), kv[0]))), src.Syntax);
                var (k2, k3) = (Atom(), Atom());
                ShapeFact(Over(KLit.Zero, count, k2, Over(KLit.Zero, k2, k3, Ne(Sel(keys, k3), Sel(keys, k2)))), src.Syntax);
                if (IsNullable(kv[0]))
                {
                    var k4 = Atom();
                    ShapeFact(Over(KLit.Zero, count, k4, NotNull(Sel(keys, k4))), src.Syntax);
                }
                var at = Atom();
                if (part.Property.Name == "Keys")
                {
                    return new LSeq { Length = count, Elem = KAbs.Of(at, Sel(keys, at)), Type = kv[0] };
                }
                var values = LinqMapTerm(TypeOf(kv[1]), "int");
                OfItsType(values, count, kv[1], src.Syntax);
                var v1 = Atom();
                ShapeFact(Over(KLit.Zero, count, v1, Eq(FromItem(Sel(ModelOf("Entries", dictionary).Name, new KVar(d), Key(Sel(keys, v1), kv[0])), kv[1]), Sel(values, v1))), src.Syntax);
                // (a value of a type not nullable isn't null, as what the dictionary was given wasn't)
                if (MathTypes.SaysHeld(kv[1]))
                {
                    var v2 = Atom();
                    ShapeFact(Over(KLit.Zero, count, v2, KernelTerms.Of(MathTypes.Held(MathTerms.Math(Sel(values, v2)), kv[1]))), src.Syntax);
                }
                return new LSeq { Length = count, Elem = KAbs.Of(at, Sel(values, at)), Type = kv[1] };
            }
            // (xs ?? none, of a sequence one is given: that one's elements, not known, where there is one; else the other's)
            if (src is ICoalesceOperation { Value: var maybe, WhenNull: var otherwise } && Unconverted(maybe) is IParameterReferenceOperation or ILocalReferenceOperation &&
                IsSequence(Unconverted(maybe).Type.WithNullableAnnotation(NullableAnnotation.NotAnnotated)) && ElementOf(Unconverted(maybe).Type) is ITypeSymbol of && InSubset(of))
            {
                var given = Expr(Unconverted(maybe));
                var none = Sequence(otherwise);
                if (_enumerating != null)
                {
                    // (the one given is enumerated, where there is one: else an object that is no collection stands for the
                    // other, whose own are enumerated above)
                    var other = new KVar(Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Object)));
                    Emit(KHavoc.Of(other.Name));
                    Emit(KAssume.Of(AndAll(new KExpr[] { NotNull(other), Sel(AllocMap, other), Not(new KOp("$coll", other)) }), Why.Typed));
                    Enumerating(Ite(IsNull(given), other, given), Unconverted(maybe).Type.WithNullableAnnotation(NullableAnnotation.NotAnnotated));
                }
                var items = LinqMapTerm(TypeOf(of), "int");
                var n = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                Emit(KHavoc.Of(n));
                ShapeFact(Le(KLit.Zero, new KVar(n)), src.Syntax);
                ShapeFact(Implies(IsNull(given), Eq(new KVar(n), none.Length)), src.Syntax);
                var same = Atom();
                ShapeFact(Implies(IsNull(given), Over(KLit.Zero, new KVar(n), same, Eq(Sel(items, same), none.Elem.At(same)))), src.Syntax);
                var each = Atom();
                return new LSeq { Length = new KVar(n), Elem = KAbs.Of(each, Sel(items, each)), Type = of };
            }
            // (a property of the program's whose getter only returns a field that holds a collection: that collection)
            var type = Behind(src) ?? src.Type;
            var elem = ElementOf(type);
            // (a set's members, in some order: as many as its Size, each a member, no two the same)
            if (elem != null && InSubset(elem) && CollectionKind(type) == "HashSet" && IsCollection(type))
            {
                var hs = SourceObject(src, type, $"'{src.Syntax}' might be null: LINQ would throw ArgumentNullException").Name;
                _ofCollection = true;
                foreach (var m in ModelsOf((INamedTypeSymbol)type))
                {
                    _p.Models[m.Name] = m;
                }
                var n = Sel(SizeMap, new KVar(hs));
                var order = LinqMapTerm(TypeOf(elem), "int");
                OfItsType(order, n, elem, src.Syntax);
                var i2 = Atom();
                ShapeFact(Over(KLit.Zero, n, i2, Sel(ModelOf("Members", (INamedTypeSymbol)type).Name, new KVar(hs), Key(Sel(order, i2), elem))), src.Syntax);
                var i3 = Atom();
                var j = Atom();
                ShapeFact(Over(KLit.Zero, n, i3, Over(KLit.Zero, i3, j, Ne(Sel(order, j), Sel(order, i3)))), src.Syntax);
                var i = Atom();
                return OfElementType(new LSeq
                {
                    Length = n,
                    Elem = KAbs.Of(i, Sel(order, i)),
                    Type = elem,
                }, src.Syntax);
            }
            // (a dictionary's pairs, in some order: as many as its Size, each a key it has and the value it has for it, no two keys the same)
            if (CollectionKind(type) == "Dictionary" && IsCollection(type) && type is INamedTypeSymbol { TypeArguments: { Length: 2 } of2 } pairsOf &&
                type.AllInterfaces.FirstOrDefault(i => i.OriginalDefinition.SpecialType == SpecialType.System_Collections_Generic_IEnumerable_T)?.TypeArguments[0] is ITypeSymbol pair && IsPair(pair))
            {
                var d = new KVar(SourceObject(src, type, $"'{src.Syntax}' might be null: LINQ would throw ArgumentNullException").Name);
                _ofCollection = true;
                foreach (var m in ModelsOf(pairsOf))
                {
                    _p.Models[m.Name] = m;
                }
                var n = Sel(SizeMap, d);
                var pairs = LinqMapTerm(TypeOf(pair), "int");
                KExpr KeyAt(KExpr i) => Key(Pair(Sel(pairs, i), pair, "Key"), of2[0]);
                void Each(System.Func<KExpr, KExpr> of)
                {
                    var i = Atom();
                    ShapeFact(Over(KLit.Zero, n, i, of(i)), src.Syntax);
                }
                Each(i => AndAlso(NotNull(Sel(pairs, i)), AndAlso(Sel(ModelOf("Domain", pairsOf).Name, d, KeyAt(i)),
                    Eq(FromItem(Sel(ModelOf("Entries", pairsOf).Name, d, KeyAt(i)), of2[1]), Pair(Sel(pairs, i), pair, "Value")))));
                Each(i =>
                {
                    var j = Atom();
                    return Over(KLit.Zero, i, j, Ne(KeyAt(j), KeyAt(i)));
                });
                var at = Atom();
                return OfElementType(new LSeq { Length = n, Elem = KAbs.Of(at, Sel(pairs, at)), Type = pair }, src.Syntax);
            }
            // (a sequence that is some value, not a query read here: one this method is given, one another method
            // returned, a field's, one of two as the flow graph keeps it. Some elements, not known)
            // (a lambda's group of a GroupJoin; a query passed in, #126: rows of which only what the caller's
            // specification says is known)
            // (or one from elsewhere: a library's property, what a method returns)
            if (elem != null && InSubset(elem) && (IsSequence(type) || IsQueryHandle(type) || IsLinqGroup(type) &&
                                                                       src is IParameterReferenceOperation or ILocalReferenceOperation))
            {
                // (a dictionary's keys or values: the dictionary read, which mustn't be null; the view itself never is)
                KExpr given = null;
                if (src is IPropertyReferenceOperation { Instance: { } map } view && IsReadOnlyDictionary(map.Type))
                {
                    Emit(KCheck.Of(NotNull(Expr(map)), "CSV1013", map.Syntax, $"'{map.Syntax}' might be null in '{view.Syntax}'"));
                }
                else
                {
                    given = Expr(src);
                    if (IsSequence(type) || IsQueryHandle(type))
                    {
                        Emit(KCheck.Of(NotNull(given), "CSV1013", src.Syntax, $"'{src.Syntax}' might be null: LINQ would throw ArgumentNullException"));
                        given = Enumerating(given, type, src);
                    }
                }
                var some = SomeOf(elem, src.Syntax);
                // (one a comprehension was made a value for, where a lambda was given it: that one's length and elements)
                if (given != null && IsSequence(type))
                {
                    ShapeFact(Implies(SequenceMade(given), Eq(some.Length, SequenceLength(given))), src.Syntax);
                    var k = Atom();
                    ShapeFact(Implies(SequenceMade(given), Over(KLit.Zero, some.Length, k, Eq(some.Elem.At(k), SequenceElement(given, k, elem)))), src.Syntax);
                }
                // (a group has one at least)
                if (IsLinqGroup(type))
                {
                    ShapeFact(Lt(KLit.Zero, some.Length), src.Syntax);
                }
                // (a query this method is given: one row at most, where its ghost input says so, Lowering.HelperFacts)
                if (IsQueryHandle(type) && src is IParameterReferenceOperation one && _m != null && SummarizedResult(_m) != null &&
                    SymbolEqualityComparer.Default.Equals(one.Parameter.ContainingSymbol, _m) && !_assigned.ContainsKey(one.Parameter))
                {
                    ShapeFact(Implies(new KVar(OneRow(one.Parameter)), Le(some.Length, KLit.One)), src.Syntax);
                }
                return some;
            }
            // (a string: its chars)
            if (IsString(type))
            {
                var st = SourceObject(src, type, $"'{src.Syntax}' might be null: LINQ would throw ArgumentNullException").Name;
                _ofCollection = true;
                var ci = Atom();
                return new LSeq
                {
                    Length = new KLen { String = true, Array = new KVar(st), At = src.Syntax, ArrayAt = src.Syntax },
                    Elem = KAbs.Of(ci, new KElem { String = true, Unchecked = true, Array = new KVar(st), Index = ci, At = src.Syntax, ArrayAt = src.Syntax }),
                    Type = KernelTypes.Compilation.GetSpecialType(SpecialType.System_Char),
                };
            }
            if (elem == null || !InSubset(elem) || !(IsArray(type) || IsList(type) || IsCollectionInterface(type)))
            {
                throw new NotTranslated("a LINQ source of " + type + " (" + src.Kind + ")");
            }
            var x = SourceObject(src, type, $"'{src.Syntax}' might be null: LINQ would throw ArgumentNullException");
            _ofCollection = true;
            if (IsArray(type))
            {
                var i = Atom();
                return new LSeq
                {
                    Length = Length(x),
                    Elem = KAbs.Of(i, FromItem(Sel(Elements(type), x, i), elem)),
                    Type = elem,
                };
            }
            if (IsList(type))
            {
                foreach (var m in ModelsOf((INamedTypeSymbol)type))
                {
                    _p.Models[m.Name] = m;
                }
                var i = Atom();
                return OfElementType(new LSeq
                {
                    Length = Sel(SizeMap, x),
                    Elem = KAbs.Of(i, FromItem(Sel(ModelOf("Items", (INamedTypeSymbol)type).Name, x, i), elem)),
                    Type = elem,
                }, src.Syntax);
            }
            var list = (INamedTypeSymbol)KernelTypes.Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(elem);
            foreach (var m in ModelsOf(list))
            {
                _p.Models[m.Name] = m;
            }
            _p.UsesState = true;
            var i4 = Atom();
            return OfElementType(new LSeq
            {
                Length = IfcRead(x, null, elem),
                Elem = KAbs.Of(i4, IfcRead(x, i4, elem)),
                Type = elem,
            }, src.Syntax);
        }

        /// <summary>Some elements, of which only their type is known (OfElementType): as many as a number not negative, each a map's made here.</summary>
        private LSeq SomeOf(ITypeSymbol element, SyntaxNode at)
        {
            var items = LinqMapTerm(TypeOf(element), "int");
            var n = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
            Emit(KHavoc.Of(n));
            ShapeFact(Le(KLit.Zero, new KVar(n)), at);
            var i = Atom();
            return OfElementType(new LSeq { Length = new KVar(n), Elem = KAbs.Of(i, Sel(items, i)), Type = element }, at);
        }

        /// <summary>
        /// A collection's elements, or a sequence's, are what its element type says of null, as was checked where each was
        /// put in. Said where it is read as a sequence, of all of them, so that what a query makes of them (the first, a
        /// lambda's argument, a member of an object made of one) has it.
        /// </summary>
        private LSeq OfElementType(LSeq s, SyntaxNode at)
        {
            if (MathTypes.SaysHeld(s.Type))
            {
                var i = Atom();
                // (an element that is read by code, a list's a member holds: said of its value)
                var element = s.Elem.At(i);
                ShapeFact(Over(KLit.Zero, s.Length, i, MathTerms.ToMath(element) is MExpr plain ? KernelTerms.Of(MathTypes.Held(plain, s.Type))
                    : KLet.Of("q$held", element, KernelTerms.Of(MathTypes.Held(new MVar("q$held"), s.Type)))), at);
            }
            return s;
        }

        /// <summary>
        /// Queries kept in a local, var q = l.Select(...): lazy, read where they're enumerated, of the state then, as LINQ
        /// to Objects runs them. Only of variables nothing assigns after, so that the query read later is the one made.
        /// </summary>
        private readonly Dictionary<ILocalSymbol, IOperation> _lazyQueries = new Dictionary<ILocalSymbol, IOperation>(SymbolEqualityComparer.Default);

        private bool LazyQuery(ILocalSymbol local, IOperation value)
        {
            var q = Unconverted(value);
            if (!(q is IInvocationOperation call && (IsEnumerableCall(call.TargetMethod) || DefinitionOf(call.TargetMethod) != null) && (IsSequence(local.Type) || local.Type is INamedTypeSymbol { Name: "IOrderedEnumerable" }) ||
                  KernelTypes.Ef != null && IsQueryHandle(local.Type) && q is IInvocationOperation && QueryChain(q)))
            {
                return false;
            }
            if (_lazyQueries.ContainsKey(local) || !NeverWrittenAfter(local, q))
            {
                return false;
            }
            foreach (var op in q.DescendantsAndSelf())
            {
                if (op is ILocalReferenceOperation lr && !lr.Local.Equals(local) && !(q.Syntax.Span.Contains(lr.Local.DeclaringSyntaxReferences.FirstOrDefault()?.Span ?? default)) && !NeverWritten(lr.Local) ||
                    op is IParameterReferenceOperation pr && _assigned.ContainsKey(pr.Parameter) ||
                    op is IAnonymousFunctionOperation af && PureLambda(af) == null)
                {
                    return false;
                }
            }
            _lazyQueries[local] = q;
            return true;
        }

        /// <summary>Is the local assigned only where it is declared (by this value)?</summary>
        private bool NeverWrittenAfter(ILocalSymbol local, IOperation value) =>
            NeverWritten(local);

        private (IOperation body, IParameterSymbol p1, IParameterSymbol p2) LambdaArg(IInvocationOperation q, int ordinal)
        {
            var arg = q.Arguments.First(a => a.Parameter.Ordinal == ordinal).Value;
            // (a library's call of values in it, QuietLibraryCall: a value of each element, where the lambda is applied
            // to the element at an index, Apply)
            _quietCalls += _inDatabase == 0 ? 1 : 0;
            try
            {
                if (PureLambda(arg) is { } lambda)
                {
                    // (LINQ to Objects': run on each element, where it may throw)
                    if (_inDatabase == 0 && !InSpec(q.Syntax) && Throws(lambda.body))
                    {
                        MayThrow();
                    }
                    return lambda;
                }
            }
            finally
            {
                _quietCalls -= _inDatabase == 0 ? 1 : 0;
            }
            if (TreeValue(arg) is { } tree)
            {
                return tree;
            }
            // (the lambda as written, on one line and cut short: which one, of a query with several)
            var written = string.Join(" ", arg.Syntax.ToString().Split((char[])null, StringSplitOptions.RemoveEmptyEntries));
            throw new NotTranslated("a LINQ lambda that isn't pure: " + (written.Length > 80 ? written.Substring(0, 80) + "..." : written));
        }

        /// <summary>A lambda checked of an arbitrary element of the sequence it is applied to (Applied), on a path of its own.</summary>
        private void AppliedToAny(IAnonymousFunctionOperation lambda, LSeq source, SyntaxNode at)
        {
            SideBegins();
            _checking++;
            try
            {
                var any = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                Emit(KHavoc.Of(any));
                Emit(KSpecStmt.AssumedFree(Between(KLit.Zero, new KVar(any), source.Length), at));
                Applied((lambda.Body, lambda.Symbol.Parameters[0], null), new List<KExpr> { source.Elem.At(new KVar(any)) });
            }
            finally
            {
                _checking--;
                SideEnds();
            }
        }

        /// <summary>A query: a member of Enumerable that gives a sequence.</summary>
        private LSeq Query(IInvocationOperation q)
        {
            // (what is known of a tracked query's rows is known only where its context tracked none before: _known, kept
            // from here on, for the query's facts that its consumer assumes; the statement's lowering ends it)
            bool database = KernelTypes.Ef != null && DatabaseRoot(q, out _) != null;
            var (result, named) = (_dbResult, _dbNamed);
            if (database && _inDatabase == 0)
            {
                (_dbResult, _dbNamed) = (q.Type, NamedIn(q));
            }
            bool untranslatable = database && TranslationChecks(q);
            if (database)
            {
                _inDatabase++;
            }
            try
            {
                if (untranslatable)
                {
                    var elem = ElementOf(q.Type);
                    if (elem == null || !InSubset(elem))
                    {
                        throw new NotTranslated("a database query's result of " + q.Type);
                    }
                    return SomeOf(elem, q.Syntax);
                }
                return QueryCore(q);
            }
            finally
            {
                if (database)
                {
                    _inDatabase--;
                }
                (_dbResult, _dbNamed) = (result, named);
            }
        }

        private LSeq QueryCore(IInvocationOperation q)
        {
            var m = q.TargetMethod;
            var args = q.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            var resultElem = ElementOf(q.Type);
            // (as the nullable analysis has it: an operation's type says nothing of null)
            resultElem = ElementOf(q.Syntax is Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionSyntax ? TypeAt(q.Syntax).Type : null) is ITypeSymbol said && SymbolEqualityComparer.Default.Equals(said, resultElem) ? said : resultElem;
            // (its groups are sequences, each element of which is what its type says: so must the source's be)
            if (m.Name is "GroupBy" or "GroupJoin" or "ToLookup" or "Chunk" && _inDatabase == 0)
            {
                foreach (var source in args.Where(a => a.Parameter.Type is INamedTypeSymbol { IsGenericType: true, TypeKind: TypeKind.Interface } && MathTypes.SaysHeld(ElementOf(Unconverted(a.Value).Type)) && MayHoldNull(a.Value)))
                {
                    NoneNull(Sequence(source.Value), source.Value.Syntax, $"'{source.Value.Syntax}' might hold null, where {m.Name} makes sequences of its elements, whose type is not nullable");
                }
            }
            // (a database's that says nothing of what it gives: some rows, of the type)
            if (KernelTypes.Ef != null && DatabaseUnknown(q))
            {
                if (resultElem == null || !InSubset(resultElem))
                {
                    throw new NotTranslated("a database query's result of " + q.Type);
                }
                return SomeOf(resultElem, q.Syntax);
            }
            // (a member whose definition is read, Lowering.Queries: what its definition gives)
            if (ReadByDefinition(q, sequence: true) is LSeq defined)
            {
                return defined;
            }
            // (CSVERIFY_TRACE=q: a call of LINQ to Objects that isn't read by a definition, and is read by a case here)
            if (_inDatabase == 0 && Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "q")
            {
                Console.Error.WriteLine($"[by a case] {m.Name}/{args.Count} ({(DefinitionOf(m) == null ? "no definition" : "its definition isn't read here")}): {q.Syntax}");
            }
            // (a lazy operator whose lambda isn't pure, of LINQ to Objects: the lambda must accept anything (it may change
            // what it is called with), what it may change changes, and what it gives isn't known)
            if (IsEnumerableCall(m) && args.Count == 2 && IsFunc(args[1].Parameter.Type) && !PureSelector(m, args[1].Value) &&
                !(m.Name == "Select" && _inDatabase > 0 && MadeSelector(args[1].Value) != null) &&
                m.Name is "Where" or "Select" or "TakeWhile" or "SkipWhile" or "OrderBy" or "OrderByDescending" && resultElem != null && InSubset(resultElem))
            {
                var src = Sequence(args[0].Value);
                DelegatesHere("a library call of a delegate");
                var d = Expr(args[1].Value);
                var key = FuncKey(args[1].Parameter.Type);
                _p.AddDelegateKey(key);
                var (lambda, quiet, free) = Handed(args[1]);
                if (!free)
                {
                    Emit(KCheck.Of(
                        AcceptsAll(d, args[1].Value),
                        "CSV1029",
                        args[1].Syntax,
                        $"'{m.Name}' may call this with anything (its query runs later), but its precondition might not hold for them all"));
                }
                // (one that changes nothing that was there is checked where it is applied: of any element of the source,
                // which its earlier calls left as it was; not where a loop enumerates it, whose body runs between the calls)
                bool keeps = lambda != null && KernelTypes.ChangesNothing?.Invoke(lambda) == true;
                if (!_enumeratedByLoop && keeps && free && lambda.Symbol.Parameters.Length == 1)
                {
                    AppliedToAny(lambda, src, args[1].Syntax);
                }
                // (it may make objects: what was there is as it was)
                if (!quiet && !keeps)
                {
                    _p.HavocsAll = true;
                    _p.CallsDelegates = true;
                    Emit(new KHavocAll { At = args[1].Syntax, Delegate = d, Key = key });
                }
                ThrownBy(lambda, quiet || keeps);
                var some = SomeOf(resultElem, q.Syntax);
                if (m.Name is "Where" or "TakeWhile" or "SkipWhile")
                {
                    ShapeFact(Le(some.Length, src.Length), q.Syntax);
                }
                if (m.Name is "Select" or "OrderBy" or "OrderByDescending")
                {
                    ShapeFact(Eq(some.Length, src.Length), q.Syntax);
                }
                return some;
            }
            switch (m.Name)
            {
                // (Enumerable.Range(start, count): count integers from start; it throws for a count below zero, or a last
                // one past int's)
                case "Range" when args.Count == 2 && m.IsStatic:
                {
                    var from = Declare("t$" + _temps++, args[0].Value.Type);
                    var count = Declare("t$" + _temps++, args[1].Value.Type);
                    var given = Operands(args[0].Value, args[1].Value);
                    Emit(KAssign.Of(from, given[0]));
                    Emit(KAssign.Of(count, given[1]));
                    CheckPrecondition(AndAlso(Ge(new KVar(count), KLit.Zero), Le(Plus(new KVar(from), new KVar(count)), KLit.Of(1L + int.MaxValue))),
                        "count >= 0 && start + count - 1 <= int.MaxValue", q.Syntax, "Range");
                    var at = Atom();
                    return new LSeq { Length = new KVar(count), Elem = KAbs.Of(at, Plus(new KVar(from), at)), Type = resultElem };
                }
                // (Enumerable.Repeat(x, count): x, count times; it throws for a count below zero)
                case "Repeat" when args.Count == 2 && m.IsStatic && resultElem != null && InSubset(resultElem):
                {
                    var x = Declare("t$" + _temps++, args[0].Value.Type);
                    var count = Declare("t$" + _temps++, args[1].Value.Type);
                    var given = Operands(args[0].Value, args[1].Value);
                    Emit(KAssign.Of(x, given[0]));
                    Emit(KAssign.Of(count, given[1]));
                    PutIn(new KVar(x), resultElem, args[0].Value.Syntax, "Repeat");
                    CheckPrecondition(Ge(new KVar(count), KLit.Zero), "count >= 0", q.Syntax, "Repeat");
                    return new LSeq { Length = new KVar(count), Elem = KAbs.Of(Atom(), new KVar(x)), Type = resultElem };
                }
                // (Enumerable.Empty<T>(): a sequence of none)
                case "Empty" when args.Count == 0 && resultElem != null && InSubset(resultElem):
                    return new LSeq { Length = KLit.Zero, Elem = KAbs.Of(Atom(), Default(resultElem)), Type = resultElem };
                // (a selector that makes an object: a new object of each element, #129)
                case "Select" when args.Count == 2 && _inDatabase > 0 && MadeSelector(args[1].Value) is var (made, mp, members, through):
                    return MadeSequence(Sequence(args[0].Value), made, mp, members, through, q.Syntax);
                case "Select" when args.Count == 2:
                {
                    var src = Sequence(args[0].Value);
                    (IOperation body, IParameterSymbol p1, IParameterSymbol p2) f;
                    // (LINQ to Objects': a library's call of scalars in it is a value of each element, which may throw)
                    _quietCalls += _inDatabase == 0 ? 1 : 0;
                    try
                    {
                        f = LambdaArg(q, 1);
                    }
                    finally
                    {
                        _quietCalls -= _inDatabase == 0 ? 1 : 0;
                    }
                    // (of groups: the selector's parameter is one)
                    if (src.Groups != null && _groupsOf.TryGetValue(src.Groups, out var gi))
                    {
                        _groupParams[f.p1] = (gi.src, gi.key, gi.count);
                    }
                    var i = Atom();
                    return new LSeq
                    {
                        Length = src.Length,
                        Elem = KAbs.Of(i, Apply(f, src.Elem.At(i), i)),
                        Type = resultElem,
                    };
                }
                // (the first n, or all but them: n clamped to [0, Count], as their definitions have it)
                case "Take" or "Skip" when args.Count == 2 && IsIntegral(args[1].Value.Type) && args[1].Value.Type.SpecialType == SpecialType.System_Int32:
                {
                    var src = Sequence(args[0].Value);
                    var n = Expr(args[1].Value);
                    var k = Declare("t$" + _temps++, args[1].Value.Type);
                    Emit(KAssign.Of(
                        k,
                        Ite(Le(n, KLit.Zero), KLit.Zero, Ite(Lt(n, src.Length), n, src.Length))));
                    var kv = new KVar(k);
                    // (a database's: by their place in its order, CSV1031)
                    DatabaseOrder(q, args[0].Value, src.Length);
                    var i = Atom();
                    return m.Name == "Take"
                        ? new LSeq
                        {
                            Length = kv,
                            Elem = src.Elem,
                            Type = src.Type,
                        }
                        : new LSeq
                        {
                            Length = Minus(src.Length, kv),
                            Elem = KAbs.Of(i, src.Elem.At(Plus(i, kv))),
                            Type = src.Type,
                        };
                }
                case "Where" when args.Count == 2:
                {
                    var src = Sequence(args[0].Value);
                    var f = LambdaArg(q, 1);
                    // (with an index: each element's place in the source)
                    if (f.p2 != null)
                    {
                        var j = Atom();
                        return _inDatabase > 0 ? throw new NotTranslated("Where with an index, in a database") : FilterAt(src, KAbs.Of(j, Apply(f, src.Elem.At(j), j)), q.Syntax);
                    }
                    var w = ByKey(q, () => Kept(src, f, q.Syntax));
                    AtMostOneRow(q, w, q.Syntax);
                    return w;
                }
                // (each first occurrence of the first source's elements that the second has, or hasn't)
                case "Intersect" or "Except" when args.Count == 2 && _inDatabase == 0:
                {
                    var a = Sequence(args[0].Value);
                    var b = Sequence(args[1].Value);
                    bool keep = m.Name == "Intersect";
                    var earlier = Atom();
                    var later = Atom();
                    var same = KAbs.Of(earlier, later, SameValue(a.Elem.At(earlier), a.Elem.At(later), a.Type));
                    var unseen = Unseen(a.Length, same, q.Syntax);
                    var j2 = Atom();
                    var k2 = Atom();
                    var k3 = Atom();
                    return FilterAt(a, KAbs.Of(j2, AndAlso(unseen.At(j2),
                                                    keep ? (KExpr)Over(KLit.Zero, b.Length, k2, SameValue(b.Elem.At(k2), a.Elem.At(j2), a.Type), forall: false)
                                                         : Not(Over(KLit.Zero, b.Length, k3, SameValue(b.Elem.At(k3), a.Elem.At(j2), a.Type), forall: false)))), q.Syntax);
                }
                // (each element whose key no element before it has)
                case "DistinctBy" when args.Count == 2 && _inDatabase == 0:
                {
                    var src = Sequence(args[0].Value);
                    var f = LambdaArg(q, 1);
                    if (f.p2 != null)
                    {
                        throw new NotTranslated("DistinctBy with an index");
                    }
                    var keyType = f.body.Type;
                    var earlier = Atom();
                    var later = Atom();
                    var sameKey = KAbs.Of(earlier, later, SameValue(Apply(f, src.Elem.At(earlier)), Apply(f, src.Elem.At(later)), keyType));
                    return FilterAt(src, Unseen(src.Length, sameKey, q.Syntax), q.Syntax);
                }
                // (each element with its index: a tuple (Index, Item))
                case "Index" when args.Count == 1 && _inDatabase == 0 && resultElem != null && IsTuple(resultElem):
                {
                    var src = Sequence(args[0].Value);
                    var i = Atom();
                    return new LSeq
                    {
                        Length = src.Length,
                        Elem = KAbs.Of(i, new KOp(TupleMaker(resultElem), i, src.Elem.At(i))),
                        Type = resultElem,
                    };
                }
                // (the source backwards)
                case "Reverse" when args.Count == 1 && _inDatabase == 0:
                {
                    var src = Sequence(args[0].Value);
                    var i = Atom();
                    return new LSeq
                    {
                        Length = src.Length,
                        Elem = KAbs.Of(i, src.Elem.At(Minus(Minus(src.Length, KLit.One), i))),
                        Type = src.Type,
                    };
                }
                // (one more element, at the end or the start)
                case "Append" or "Prepend" when args.Count == 2 && _inDatabase == 0:
                {
                    var src = Sequence(args[0].Value);
                    var x = Operand(args[1].Value, LowerMode.Code);
                    if (MathTypes.SaysHeld(resultElem))
                    {
                        x = Hoisted(x, resultElem);
                        PutIn(x, resultElem, args[1].Value.Syntax, m.Name);
                    }
                    bool end = m.Name == "Append";
                    var i = Atom();
                    return new LSeq
                    {
                        Length = Plus(src.Length, KLit.One),
                        Type = src.Type,
                        Elem = KAbs.Of(i, end ? Ite(Lt(i, src.Length), src.Elem.At(i), x)
                                                                : Ite(Eq(i, KLit.Zero), x, src.Elem.At(Minus(i, KLit.One)))),
                    };
                }
                // (the last n, or all but them: n clamped to [0, Count])
                case "TakeLast" or "SkipLast" when args.Count == 2 && args[1].Value.Type.SpecialType == SpecialType.System_Int32 && _inDatabase == 0:
                {
                    var src = Sequence(args[0].Value);
                    var n = Expr(args[1].Value);
                    var k = Declare("t$" + _temps++, args[1].Value.Type);
                    Emit(KAssign.Of(
                        k,
                        Ite(Le(n, KLit.Zero), KLit.Zero, Ite(Lt(n, src.Length), n, src.Length))));
                    var kv = new KVar(k);
                    var i = Atom();
                    return m.Name == "TakeLast"
                        ? new LSeq
                        {
                            Length = kv,
                            Elem = KAbs.Of(i, src.Elem.At(Plus(Minus(src.Length, kv), i))),
                            Type = src.Type,
                        }
                        : new LSeq
                        {
                            Length = Minus(src.Length, kv),
                            Elem = src.Elem,
                            Type = src.Type,
                        };
                }
                // (up to the first element the predicate rejects, or from it on)
                case "TakeWhile" or "SkipWhile" when args.Count == 2 && _inDatabase == 0:
                {
                    var src = Sequence(args[0].Value);
                    var f = LambdaArg(q, 1);
                    if (f.p2 != null)
                    {
                        throw new NotTranslated(m.Name + " with an index");
                    }
                    var k = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                    Emit(KHavoc.Of(k));
                    var kv = new KVar(k);
                    ShapeFact(AndAlso(Le(KLit.Zero, kv), Le(kv, src.Length)), q.Syntax);
                    var i2 = Atom();
                    ShapeFact(Over(KLit.Zero, kv, i2, Apply(f, src.Elem.At(i2))), q.Syntax);
                    ShapeFact(Implies(Lt(kv, src.Length), Not(Apply(f, src.Elem.At(kv)))), q.Syntax);
                    var i = Atom();
                    return m.Name == "TakeWhile"
                        ? new LSeq
                        {
                            Length = kv,
                            Elem = src.Elem,
                            Type = src.Type,
                        }
                        : new LSeq
                        {
                            Length = Minus(src.Length, kv),
                            Elem = KAbs.Of(i, src.Elem.At(Plus(i, kv))),
                            Type = src.Type,
                        };
                }
                // (the source, or one default if it's empty)
                case "DefaultIfEmpty" when args.Count == 1 && _inDatabase == 0 && Default(resultElem) is KExpr de:
                {
                    var src = Sequence(args[0].Value);
                    var empty = Eq(src.Length, KLit.Zero);
                    var i = Atom();
                    return new LSeq
                    {
                        Length = Ite(empty, KLit.One, src.Length),
                        Elem = KAbs.Of(i, Ite(empty, de, src.Elem.At(i))),
                        Type = src.Type,
                    };
                }
                case "Distinct" when args.Count == 1:
                {
                    var src = Sequence(args[0].Value);
                    // (each element's first occurrence, in order: Q.Unseen; the database's, in no order)
                    var earlier = Atom();
                    var later = Atom();
                    var same = KAbs.Of(earlier, later, SameValue(src.Elem.At(earlier), src.Elem.At(later), src.Type));
                    var distinct = FilterAt(src, Unseen(src.Length, same, q.Syntax), q.Syntax);
                    return _inDatabase > 0 ? Sort(distinct, new List<((IOperation, IParameterSymbol, IParameterSymbol), ITypeSymbol, bool)>(), q.Syntax) : distinct;
                }
                // (a.Zip(b): pairs of the elements at each index, as long as the shorter)
                case "Zip" when args.Count == 2 && resultElem != null && IsTuple(resultElem):
                {
                    var a = Sequence(args[0].Value);
                    var b = Sequence(args[1].Value);
                    var i = Atom();
                    return new LSeq
                    {
                        Length = Ite(Le(a.Length, b.Length), a.Length, b.Length),
                        Type = resultElem,
                        Elem = KAbs.Of(i, new KOp(TupleMaker(resultElem), a.Elem.At(i), b.Elem.At(i))),
                    };
                }
                case "Zip" when args.Count == 3:
                {
                    var a = Sequence(args[0].Value);
                    var b = Sequence(args[1].Value);
                    var f = LambdaArg(q, 2);
                    var fx = (f.body, f.p1, (IParameterSymbol)null);
                    var i = Atom();
                    return new LSeq
                    {
                        Length = Ite(Le(a.Length, b.Length), a.Length, b.Length),
                        Type = resultElem,
                        Elem = KAbs.Of(i, KLet.Of("q$" + f.p2.Name, b.Elem.At(i), Apply(fx, a.Elem.At(i)))),
                    };
                }
                case "OrderBy" or "OrderByDescending" or "ThenBy" or "ThenByDescending" when args.Count == 2:
                {
                    // (the keys, the first one's call innermost; a stable sort of the source by them all)
                    var keys = new List<((IOperation, IParameterSymbol, IParameterSymbol) key, ITypeSymbol type, bool down)>();
                    IInvocationOperation at = q;
                    while (at.TargetMethod.Name.StartsWith("Then"))
                    {
                        keys.Insert(0, (LambdaArg(at, 1), at.TargetMethod.TypeArguments.Last(), at.TargetMethod.Name.EndsWith("Descending")));
                        if (!(Unconverted(SourceOf(at)) is IInvocationOperation inner && (IsEnumerableCall(inner.TargetMethod) || IsQueryableMethod(inner.TargetMethod)) &&
                              inner.TargetMethod.Name is "OrderBy" or "OrderByDescending" or "ThenBy" or "ThenByDescending"))
                        {
                            // (an order not made here, by keys not known: a permutation, of which nothing more is said)
                            keys.Insert(0, (default, null, false));
                            return Sort(Sequence(SourceOf(at)), keys, q.Syntax);
                        }
                        at = inner;
                    }
                    keys.Insert(0, (LambdaArg(at, 1), at.TargetMethod.TypeArguments.Last(), at.TargetMethod.Name.EndsWith("Descending")));
                    var src = Sequence(at.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value);
                    return Sort(src, keys, q.Syntax);
                }
                // (Order() and OrderDescending(): a stable sort by the elements themselves)
                case "Order" or "OrderDescending" when args.Count == 1 && resultElem != null && Itself(resultElem, q.Syntax) is var (body, p1, p2):
                    return Sort(Sequence(args[0].Value), new List<((IOperation, IParameterSymbol, IParameterSymbol) key, ITypeSymbol type, bool down)> { ((body, p1, p2), resultElem, m.Name == "OrderDescending") }, q.Syntax);
                // (through a one-to-many navigation, in a database query: rows of the table of what it holds, each once;
                // which of them, those of the outer rows the query keeps, isn't said here)
                case "SelectMany" when args.Count == 2 && _inDatabase > 0 && NavigatedTable(q) is DbTable held:
                {
                    Sequence(args[0].Value);
                    var keep = LinqMapTerm("bool", "int");
                    var j = Atom();
                    return FilterAt(ReadTable(Deferred(q, held)), KAbs.Of(j, Sel(keep, j)), q.Syntax);
                }
                case "SelectMany" when args.Count is 2 or 3:
                {
                    var src = Sequence(args[0].Value);
                    var f = LambdaArg(q, 1);
                    if (f.p2 != null)
                    {
                        throw new NotTranslated("SelectMany with an index");
                    }
                    var r = args.Count == 3 ? LambdaArg(q, 2) : default;
                    var each = Atom();
                    var flat = Flatten(src, each, Inner(Apply(f, src.Elem.At(each)), f.body), q.Syntax, out var outer, out var within);
                    if (args.Count == 2)
                    {
                        return flat;
                    }
                    var rx = (r.body, r.p1, (IParameterSymbol)null);
                    var i = Atom();
                    return new LSeq
                    {
                        Length = flat.Length,
                        Type = resultElem,
                        Elem = KAbs.Of(i, KLet.Of("q$" + r.p2.Name, flat.Elem.At(i), Apply(rx, src.Elem.At(outer.At(i))))),
                    };
                }
                case "Join" when args.Count == 5:
                {
                    // (each pair of an outer and an inner element, in that order, whose keys agree: Q.For, Q.For, Q.If)
                    var o = Sequence(args[0].Value);
                    var inner = Sequence(args[1].Value);
                    var (okey, ikey, sel) = (LambdaArg(q, 2), LambdaArg(q, 3), LambdaArg(q, 4));
                    var pairs = Flatten(o, Atom(), inner, q.Syntax, out var outer, out var within, whole: true);
                    var i2 = Atom();
                    var matched = FilterAt(pairs, KAbs.Of(i2, JoinKeysEqual(Apply(okey, o.Elem.At(outer.At(i2))), Apply(ikey, inner.Elem.At(within.At(i2))), okey.body.Type)), q.Syntax);
                    var sx = (sel.body, sel.p1, (IParameterSymbol)null);
                    // (the matched pair i is pair ix[i]: its outer and inner elements)
                    var i = Atom();
                    var joined = new LSeq
                    {
                        Length = matched.Length,
                        Type = resultElem,
                        Elem = KAbs.Of(i, KLet.Of("q$" + sel.p2.Name, inner.Elem.At(within.At(matched.Index.At(i))), Apply(sx, o.Elem.At(outer.At(matched.Index.At(i)))))),
                    };
                    // (the database's: in no order of its sources', SQL Server's hash join keeping no outer row's matches together)
                    return _inDatabase > 0 ? Sort(joined, new List<((IOperation, IParameterSymbol, IParameterSymbol), ITypeSymbol, bool)>(), q.Syntax) : joined;
                }
                // (one sequence, then the other; Union: their elements' first occurrences, as Distinct of that)
                case "Concat" or "Union" when args.Count == 2:
                {
                    var a = Sequence(args[0].Value);
                    var b = Sequence(args[1].Value);
                    var i = Atom();
                    var both = new LSeq
                    {
                        Length = Plus(a.Length, b.Length),
                        Type = a.Type,
                        Elem = KAbs.Of(i, Ite(Lt(i, a.Length), a.Elem.At(i), b.Elem.At(Minus(i, a.Length)))),
                    };
                    if (m.Name == "Concat")
                    {
                        return _inDatabase > 0 ? Sort(both, new List<((IOperation, IParameterSymbol, IParameterSymbol), ITypeSymbol, bool)>(), q.Syntax) : both;
                    }
                    var earlier = Atom();
                    var later = Atom();
                    var same = KAbs.Of(earlier, later, SameValue(both.Elem.At(earlier), both.Elem.At(later), both.Type));
                    var union = FilterAt(both, Unseen(both.Length, same, q.Syntax), q.Syntax);
                    return _inDatabase > 0 ? Sort(union, new List<((IOperation, IParameterSymbol, IParameterSymbol), ITypeSymbol, bool)>(), q.Syntax) : union;
                }
                // (a database's groups, of a selector that reads their key and count: GroupValue. Their counts are bounds.
                // LINQ to Objects' groups are read from GroupBy's definition, Lowering.Queries)
                case "GroupBy" when args.Count == 2 && _inDatabase > 0:
                {
                    var src = Sequence(args[0].Value);
                    var key = LambdaArg(q, 1);
                    // (a group: the index in the source of its key's first element; each key's first, in order)
                    var earlier = Atom();
                    var later = Atom();
                    var sameKey = KAbs.Of(earlier, later, SameValue(Apply(key, src.Elem.At(earlier)), Apply(key, src.Elem.At(later)), key.body.Type));
                    var firsts = FilterAt(src, Unseen(src.Length, sameKey, q.Syntax), q.Syntax);
                    // (how many of the source have its key: at least the one, at most all)
                    var count = LinqMapTerm("int", "int");
                    var j2 = Atom();
                    ShapeFact(Over(KLit.Zero, src.Length, j2, AndAlso(Le(KLit.One, Sel(count, j2)), Le(Sel(count, j2), src.Length))), q.Syntax);
                    _groupsOf[q] = (src, key, count);
                    var groups = new LSeq
                    {
                        Length = firsts.Length,
                        Elem = firsts.Index,
                        Type = resultElem,
                        Groups = q,
                    };
                    var sorted = Sort(groups, new List<((IOperation, IParameterSymbol, IParameterSymbol), ITypeSymbol, bool)>(), q.Syntax);
                    sorted.Groups = q;
                    return sorted;
                }
                // (each outer element with its matches, as the selector reads them: their count)
                case "GroupJoin" when args.Count == 5 && _inDatabase > 0:
                {
                    var o = Sequence(args[0].Value);
                    var inner = Sequence(args[1].Value);
                    var sel = LambdaArg(q, 4);
                    var count = LinqMapTerm("int", "int");
                    var j = Atom();
                    ShapeFact(Over(KLit.Zero, o.Length, j, AndAlso(Le(KLit.Zero, Sel(count, j)), Le(Sel(count, j), inner.Length))), q.Syntax);
                    _groupParams[sel.p2] = (inner, null, count);
                    // (the selector's second parameter: the outer element's index, which its count is read at)
                    var i = Atom();
                    var joined = new LSeq
                    {
                        Length = o.Length,
                        Elem = KAbs.Of(i, Apply(sel, o.Elem.At(i), i)),
                        Type = resultElem,
                    };
                    return _inDatabase > 0 ? Sort(joined, new List<((IOperation, IParameterSymbol, IParameterSymbol), ITypeSymbol, bool)>(), q.Syntax) : joined;
                }
                // (LeftJoin: each outer element, in order, with its matches in the inner's order, or with none (the
                // default) where it has none: the pairs of an outer element and an inner one, or the default after them,
                // that are kept)
                case "LeftJoin" when args.Count == 5 && _inDatabase > 0:
                {
                    var o = Sequence(args[0].Value);
                    var inner = Sequence(args[1].Value);
                    var (okey, ikey, sel) = (LambdaArg(q, 2), LambdaArg(q, 3), LambdaArg(q, 4));
                    var none = IsNullable(sel.p2.Type) ? KLit.Null : Default(sel.p2.Type) ?? throw new NotTranslated("a LeftJoin's default of " + sel.p2.Type);
                    var k2 = Atom();
                    var ext = new LSeq
                    {
                        Length = Plus(inner.Length, KLit.One),
                        Type = inner.Type,
                        Elem = KAbs.Of(k2, Ite(Lt(k2, inner.Length), inner.Elem.At(k2), none)),
                    };
                    var pairs = Flatten(o, Atom(), ext, q.Syntax, out var outer, out var within, whole: true);
                    var i2 = Atom();
                    var k = Atom();
                    var kept = FilterAt(pairs, KAbs.Of(i2, Ite(Lt(within.At(i2), inner.Length), KeysMatch(outer.At(i2), within.At(i2), okey, o, ikey, inner),
                        Not(Over(KLit.Zero, inner.Length, k, KeysMatch(outer.At(i2), k, okey, o, ikey, inner), forall: false)))), q.Syntax);
                    var sx = (sel.body, sel.p1, (IParameterSymbol)null);
                    var i = Atom();
                    var joined = new LSeq
                    {
                        Length = kept.Length,
                        Type = resultElem,
                        Elem = KAbs.Of(i, KLet.Of("q$" + sel.p2.Name, ext.Elem.At(within.At(kept.Index.At(i))), Apply(sx, o.Elem.At(outer.At(kept.Index.At(i)))))),
                    };
                    return _inDatabase > 0 ? Sort(joined, new List<((IOperation, IParameterSymbol, IParameterSymbol), ITypeSymbol, bool)>(), q.Syntax) : joined;
                }
                default: throw new NotTranslated("LINQ's " + m.Name);
            }
        }

        private KExpr KeysMatch(KExpr j, KExpr k, (IOperation body, IParameterSymbol p1, IParameterSymbol p2) okey, LSeq o, (IOperation body, IParameterSymbol p1, IParameterSymbol p2) ikey, LSeq inner) => JoinKeysEqual(Apply(okey, o.Elem.At(j)), Apply(ikey, inner.Elem.At(k)), okey.body.Type);

        private IOperation SourceOf(IInvocationOperation x) => x.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value;

        /// <summary>A GroupBy's groups, by a loop's variable: the source read where the loop started (Map), and its key.</summary>
        private readonly Dictionary<ILocalSymbol, (string map, (IOperation, IParameterSymbol, IParameterSymbol) key, ITypeSymbol elem, string count)> _groups =
            new Dictionary<ILocalSymbol, (string, (IOperation, IParameterSymbol, IParameterSymbol), ITypeSymbol, string)>(SymbolEqualityComparer.Default);

        private static bool IsGrouping(ITypeSymbol t) => t is INamedTypeSymbol { Name: "IGrouping", Arity: 2 } g && g.ContainingNamespace?.ToDisplayString() == "System.Linq";

        /// <summary>A foreach over a query (or over a group of one): recorded, to be read where the loop starts.</summary>
        private bool QueryForEach(Microsoft.CodeAnalysis.CSharp.Syntax.CommonForEachStatementSyntax fs, IForEachLoopOperation fo, ControlFlowGraph cfg, IOperation collection)
        {
            var src = collection;
            while (src is ITranslatedQueryOperation tq)
            {
                src = Unconverted(tq.Operation);
            }
            ILocalSymbol groupOf = src is ILocalReferenceOperation gl && IsGrouping(gl.Type) ? gl.Local : null;
            // (and a collection interface's, of any expression, a variable or a property: read where the loop starts, as a
            // query is)
            // (and a sequence a tuple or an anonymous object was made with, a GroupJoin row's matches: read as a value)
            if (groupOf == null && !(src is IInvocationOperation q && IsEnumerableCall(q.TargetMethod)) &&
                !IsCollectionInterface(src.Type) && !(src is IMemberReferenceOperation { Instance: { } madeOf } && IsTuple(madeOf.Type) && IsSequence(src.Type)))
            {
                return false;
            }
            // (one that writes as it is enumerated runs between the loop's rounds, and where the loop is left: not read at once)
            if (groupOf == null && KernelTypes.WritesAsEnumerated?.Invoke(_contract, src) == true)
            {
                return false;
            }
            var element = fo.Locals.FirstOrDefault()?.Type;
            if (element == null || !(InSubset(element) || IsGrouping(element)))
            {
                return false;
            }
            var capture = cfg.Blocks.SelectMany(b => b.Operations).OfType<IFlowCaptureOperation>()
                .FirstOrDefault(c => c.Syntax == fs.Expression && c.Value is IInvocationOperation gi && gi.TargetMethod.Name == "GetEnumerator");
            var head = capture == null ? null : cfg.Blocks.FirstOrDefault(b => b.BranchValue is IInvocationOperation mn && mn.TargetMethod.Name == "MoveNext" &&
                                                                               mn.Instance is IFlowCaptureReferenceOperation r && r.Id.Equals(capture.Id));
            if (head == null)
            {
                return false;
            }
            var n = _forEachAt.Count;
            var fe = new ForEach
            {
                Head = head.Ordinal,
                Index = Declare($"fe${n}$i", _model.Compilation.GetSpecialType(SpecialType.System_Int32)),
                Type = collection.Type,
                Element = element,
                At = fs.Expression,
                Query = src,
                GroupOf = groupOf,
                Mat = "fe$" + n + "$m",
                Count = Declare($"fe${n}$n", _model.Compilation.GetSpecialType(SpecialType.System_Int32)),
                Stepped = _stepped.Contains(head.Ordinal),
            };
            _p.AddLocal(KLocal.Of(fe.Mat, "[int]" + (IsGrouping(element) ? "int" : TypeOf(element))));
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
            return true;
        }

        /// <summary>A loop's query is being read: its body runs between the calls of the query's lambdas.</summary>
        private bool _enumeratedByLoop;

        /// <summary>A foreach over a query starts: what it gives read now, into the loop's map (a GroupBy's: each group's first index).</summary>
        private void StartQueryLoop(ForEach fe)
        {
            var at = fe.At;
            LSeq seq;
            if (fe.Stepped)
            {
                StartStepped(fe);
                return;
            }
            // (what it reads as it goes, which its body must leave as it is for it to be read here, QueryLoops)
            bool goes = ReadAsItGoes(fe);
            if (goes)
            {
                Emit(new KLoopReads { Head = fe.Head });
                _enumerating = fe.Collections;
            }
            if (fe.GroupOf != null && _groups.TryGetValue(fe.GroupOf, out var g))
            {
                // (a database's group: the elements of its source, as read where the groups were, whose key is the group's)
                var i = Atom();
                var src = new LSeq
                {
                    Length = new KVar(g.count),
                    Elem = KAbs.Of(i, Sel(g.map, i)),
                    Type = g.elem,
                };
                var gv = new KVar(Declare(fe.GroupOf, fe.GroupOf.Type));
                var x = Atom();
                seq = Filter(src, KAbs.Of(x, SameValue(Apply(g.key, x), Apply(g.key, src.Elem.At(gv)), g.key.Item1.Type)), at);
            }
            else if (Unconverted(fe.Query) is IInvocationOperation gb && gb.TargetMethod.Name == "GroupBy" && gb.Arguments.Length == 2 && IsGrouping(fe.Element) && OfDatabase(gb))
            {
                var source = Sequence(gb.Arguments.First(a => a.Parameter.Ordinal == 0).Value);
                var key = LambdaArg(gb, 1);
                var map = LinqMap("[int]" + TypeOf(source.Type));
                var count = Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Int32));
                Emit(KAssign.Of(count, source.Length));
                var i2 = Atom();
                LinqFact(Over(KLit.Zero, new KVar(count), i2, Eq(Sel(map, i2), source.Elem.At(i2))), at);
                var i = Atom();
                var read = new LSeq
                {
                    Length = new KVar(count),
                    Elem = KAbs.Of(i, Sel(map, i)),
                    Type = source.Type,
                };
                // (the groups in the order their keys first appear: each one's first index)
                var earlier = Atom();
                var later = Atom();
                var sameKey = KAbs.Of(earlier, later, SameValue(Apply(key, read.Elem.At(earlier)), Apply(key, read.Elem.At(later)), key.body.Type));
                var firsts = FilterAt(read, Unseen(read.Length, sameKey, at), at);
                seq = new LSeq
                {
                    Length = firsts.Length,
                    Elem = firsts.Index,
                    Type = fe.Element,
                };
                foreach (var l in _forEachOf.Where(kv => kv.Value == fe).Select(kv => kv.Key))
                {
                    _groups[l] = (map, key, source.Type, count);
                }
            }
            else
            {
                _enumeratedByLoop = true;
                try
                {
                    seq = Sequence(fe.Query);
                }
                finally
                {
                    _enumeratedByLoop = false;
                }
            }
            _enumerating = null;
            Emit(KAssign.Of(fe.Count, seq.Length));
            Emit(KHavoc.Of(fe.Mat));
            var i3 = Atom();
            LinqFact(Over(KLit.Zero, new KVar(fe.Count), i3, Eq(Sel(fe.Mat, i3), seq.Elem.At(i3))), at);
            if (goes)
            {
                Emit(new KLoopReads { Head = fe.Head, End = true });
            }
            Emit(KAssign.Of(fe.Index, KLit.Zero));
        }

        /// <summary>A group's Key: its first element's key.</summary>
        private KExpr GroupKey(ILocalSymbol g)
        {
            if (!_groups.TryGetValue(g, out var info))
            {
                throw new NotTranslated("a group not of a GroupBy read here");
            }
            return Apply(info.key, Sel(info.map, new KVar(Local(g))));
        }

        /// <summary>The sequence a lambda's value is (an array, a List): its length and elements.</summary>
        private LSeq Inner(KExpr value, IOperation body) => Inner(value, Unconverted(body).Type);

        private LSeq Inner(KExpr value, ITypeSymbol type)
        {
            var elem = ElementOf(type);
            if (IsArray(type))
            {
                var i = Atom();
                return new LSeq
                {
                    Length = Length(value),
                    Elem = KAbs.Of(i, FromItem(Sel(Elements(type), value, i), elem)),
                    Type = elem,
                };
            }
            if (IsList(type))
            {
                foreach (var m in ModelsOf((INamedTypeSymbol)type))
                {
                    _p.Models[m.Name] = m;
                }
                var i = Atom();
                return OfElementType(new LSeq
                {
                    Length = Sel(SizeMap, value),
                    Elem = KAbs.Of(i, FromItem(Sel(ModelOf("Items", (INamedTypeSymbol)type).Name, value, i), elem)),
                    Type = elem,
                }, _defining.Count > 0 ? _defining.Peek().At : null);
            }
            // (one the database makes for each row, a subquery's or a navigation's: rows not known)
            if (_inDatabase > 0 && elem != null && InSubset(elem))
            {
                var lengths = new KVar(ValueMap(KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32), TypeOf(type)));
                var items = new KVar(ValueMap(elem, TypeOf(type), "int"));
                var i = Atom();
                return new LSeq { Length = Ite(Le(KLit.Zero, Sel(lengths, value)), Sel(lengths, value), KLit.Zero), Elem = KAbs.Of(i, Sel(Sel(items, value), i)), Type = elem };
            }
            throw new NotTranslated("an inner sequence of " + type);
        }

        /// <summary>
        /// Sequences one after another, one for each element of src: offsets o[j] (o[0] = 0, o[j + 1] = o[j] + the
        /// length of j's, never decreasing), element i at outer index out[i] and index i - o[out[i]] within it.
        /// </summary>
        /// <param name="whole">each inner sequence the same, whatever the element (a join's): its offsets are what the result is</param>
        private LSeq Flatten(LSeq src, KVar outerIndex, LSeq inner, SyntaxNode at, out KAbs outer, out KAbs within, bool whole = false)
        {
            var o = LinqMapTerm("int", "int");
            var ov = LinqMapTerm("int", "int");
            var n = src.Length;
            ShapeFact(Eq(Sel(o, KLit.Zero), KLit.Zero), at);
            var j = Atom();
            var length = inner.With(outerIndex, j).Length;
            var offsets = Over(KLit.Zero, n, j, AndAlso(Eq(Sel(o, Plus(j, KLit.One)), Plus(Sel(o, j), length)), Le(KLit.Zero, length)));
            if (whole)
            {
                ShapeFact(offsets, at);
            } else
            {
                LinqFact(offsets, at);
            }
            // (monotone: an offset is no more than any later one)
            var a = Atom();
            var b = Atom();
            ShapeFact(Over(KLit.Zero, Plus(n, KLit.One), a, Over(a, Plus(n, KLit.One), b, Le(Sel(o, a), Sel(o, b)))), at);
            // (Dafny's literals, of the offsets: a function's call on literals is one. An offset is a literal where its
            // index is and the lengths before it are, so the whole's length is where the outer sequence's and each inner
            // one's are: at a literal index the one before is one too, down to the first, and from the first offset up
            // each next one is, by a literal length)
            var ln = LinqMapTerm("int", "int");
            var k = Atom();
            var named = Over(KLit.Zero, n, k, Eq(Sel(ln, k), inner.With(outerIndex, k).Length), trigger: new KExpr[] { Sel(o, k) });
            if (whole)
            {
                ShapeFact(named, at);
            } else
            {
                LinqFact(named, at);
            }
            ShapeFact(Eq(Literal(Sel(o, KLit.Zero)), Sel(o, KLit.Zero)), at);
            var d = Atom();
            var before = Minus(d, KLit.One);
            ShapeFact(Over(KLit.One, Plus(n, KLit.One), d, AndAlso(Eq(Literal(before), before), Le(Sel(o, before), Sel(o, d))),
                trigger: new KExpr[] { new KOp("$pattern", Sel(o, d), Literal(d)) }), at);
            var u = Atom();
            ShapeFact(Over(KLit.Zero, n, u, Eq(Literal(Sel(o, Plus(u, KLit.One))), Sel(o, Plus(u, KLit.One))),
                trigger: new KExpr[] { new KOp("$pattern", Literal(Sel(o, u)), Literal(u), Literal(Sel(ln, u))) }), at);
            var i2 = Atom();
            ShapeFact(Over(KLit.Zero, Sel(o, n), i2, AndAlso(Between(KLit.Zero, Sel(ov, i2), n), AndAlso(Le(Sel(o, Sel(ov, i2)), i2), Lt(i2, Sel(o, Plus(Sel(ov, i2), KLit.One)))))), at);
            var i = Atom();
            outer = KAbs.Of(i, Sel(ov, i));
            within = KAbs.Of(i, Minus(i, Sel(o, Sel(ov, i))));
            var element = inner.With(outerIndex, outer.At(i)).Elem.At(within.At(i));
            return new LSeq
            {
                Length = Sel(o, n),
                Elem = KAbs.Of(i, element),
                Type = inner.Type,
            };
        }

        /// <summary>Two keys a join matches: equal, and a nullable one with a value (null matches nothing, in LINQ's Join and in SQL's).</summary>
        private KExpr JoinKeysEqual(KExpr a, KExpr b, ITypeSymbol t) =>
            IsNullable(t)
                ? AndAlso(AndAlso(NotNull(a), NotNull(b)), SameValue(a, b, t))
                : SameValue(a, b, t);

        /// <summary>Elements equal as EqualityComparer&lt;T&gt;.Default has them; entities in a database query, as it has them.</summary>
        private KExpr SameValue(KExpr a, KExpr b, ITypeSymbol t) => ComparedByKey(t) is { } entity ? SameByKey(a, b, entity) : EqualAs(a, b, t);

        /// <summary>
        /// Whether no element before j is the same as it (Q.Unseen: each first occurrence), as a map of its own: where it
        /// is, none before is; where it isn't, seen[j] is one before that is. Not the existential itself, inside the
        /// count's facts: each instance of that made an element the solver hadn't, whose own instances made more, so a
        /// failing proof never saturated them.
        /// </summary>
        /// <summary>
        /// Of n elements, those no earlier one is the same as (same: a term over two indices, the earlier first): first[j]
        /// where none before j is, seen[j] one before it that is where not. Its value: first, over the index.
        /// </summary>
        private KAbs Unseen(KExpr n, KAbs same, SyntaxNode at)
        {
            var first = LinqMapTerm("bool", "int");
            var seen = LinqMapTerm("int", "int");
            var j2 = Atom();
            var k = Atom();
            // (both are of first, and used where first[j] is a term: left to the solver, the trigger is an element of
            // the source, so the element the second names, seen[j], is one both are used of again, without end)
            LinqFact(Over(KLit.Zero, n, j2, Implies(Sel(first, j2), Over(KLit.Zero, j2, k, Not(same.At(k, j2)))), trigger: new KExpr[] { Sel(first, j2) }), at);
            // (so any two that are first differ: said of the two, where the other isn't yet an element of the source to the solver)
            var j5 = Atom();
            var k5 = Atom();
            LinqFact(Over(KLit.Zero, n, j5, Implies(Sel(first, j5), Over(KLit.Zero, j5, k5, Implies(Sel(first, k5), Not(same.At(k5, j5))), trigger: new KExpr[] { Sel(first, k5) })), trigger: new KExpr[] { Sel(first, j5) }), at);
            var j3 = Atom();
            // (each use of this names an element the solver hadn't, seen[j], of which every fact of the source's elements
            // is then an instance, this one too: used of the elements the program names and of few made from them, Late)
            LinqFact(Over(KLit.Zero, n, j3, Implies(Not(Sel(first, j3)), AndAlso(Between(KLit.Zero, Sel(seen, j3), j3), same.At(Sel(seen, j3), j3))), trigger: new KExpr[] { Sel(first, j3) }, weight: Late), at);
            // (at a literal index of a sequence of literal length it is used at once: the one it names is before it, so
            // over a sequence written out the first occurrences are computed, as far as its length; the length named,
            // for the trigger)
            var length = LinqMapTerm("int");
            LinqFact(Eq(length, n), at);
            var j4 = Atom();
            LinqFact(Over(KLit.Zero, n, j4, Implies(Not(Sel(first, j4)), AndAlso(Between(KLit.Zero, Sel(seen, j4), j4), same.At(Sel(seen, j4), j4))),
                trigger: new KExpr[] { new KOp("$pattern", Sel(first, j4), Literal(j4), Literal(length)) }), at);
            var j = Atom();
            return KAbs.Of(j, Sel(first, j));
        }

        /// <summary>
        /// For a fact that makes a new element of each one it is used of: the solver uses it late and not deep (a
        /// quantifier's weight, which adds to the cost of each instance: only of terms made in few steps).
        /// </summary>
        private const int Late = 16;

        /// <summary>
        /// A running value over a sequence (a filter's count of matches, a sum's partial sums, a fold's accumulator),
        /// as Dafny has a recursive function: with fuel. Its value at an index is of a layer: at `from` the seed, at
        /// j + 1 the step of its value at j and element j, said of a layer $LS(ly) by the layer ly below it, and of
        /// every layer what it is of the one below. So the recurrence unfolds back from an index only as many steps
        /// as the term naming it has layers, however long the sequence is: a proof that fails ends. At: at the layer
        /// the program reads it at; Kept: at the bottom one, for what is said of every index, which unfolds nothing.
        /// The layer is the last index (map[j][ly]), as it is a function's argument in Dafny: two layers are two
        /// index terms, never one array, which the solver would take two equal maps to be.
        /// </summary>
        private (Func<KExpr, KExpr> At, Func<KExpr, KExpr> Kept) Running(string type, KExpr from, KExpr seed, KExpr n, Func<KExpr, KExpr, KExpr> step, SyntaxNode at, bool length = false)
        {
            var layers = RunningLayers(type);
            Recurs(layers, from, seed, n, step, at, length);
            return ReadsOf(layers);
        }

        /// <summary>
        /// A running value read in the step of another (a count in a sum's selector) is read at one layer there, as a
        /// function called in another's body has fuel 1 in Dafny: each step of the outer one unfolds the inner one
        /// once, not as far as the program's own reads do. (Every layer is one value: only what unfolds changes.)
        /// </summary>
        private sealed class InAStep : KRewriter
        {
            protected override KExpr Rebuild(KExpr e) =>
                e is KOp { Op: "$LS", Args: [KOp { Op: "$LS" }] } ? new KOp("$LS", new KLit("$LZ")) : base.Rebuild(e);
        }

        /// <summary>A running value's map (Running), before its recurrence is said (Recurs).</summary>
        private KExpr RunningLayers(string type) => LinqMapTerm(type, "int", "LayerType");

        /// <summary>The map of layers a running value's read is of.</summary>
        private static KExpr CountLayers(KExpr read) => ((KOp)read).Args[0];

        /// <summary>A running value at an index and a layer: one read of both.</summary>
        private static KExpr At(KExpr layers, KExpr index, KExpr layer) => new KOp("sel2", layers, index, layer);

        private static (Func<KExpr, KExpr> At, Func<KExpr, KExpr> Kept) ReadsOf(KExpr layers)
        {
            KExpr top = new KLit("$LZ");
            for (int k = 0; k < Fuel; k++)
            {
                top = new KOp("$LS", top);
            }
            return (i => At(layers, i, top), i => At(layers, i, new KLit("$LZ")));
        }

        /// <summary>
        /// A running value's recurrence (Running): a recursive function of the index. And Dafny's literal axiom of
        /// one, which unfolds a function applied to literals without spending fuel: at an index that is a literal
        /// ($lit), the step back is at the same layer, and the index before is a literal too (a literal less one).
        /// So over a sequence whose length the program writes (an array's or a collection's initializer, a string,
        /// a.Length == 3) the value unfolds whole, and over any other as far as its layers go. length: the value
        /// is itself a length (a filter's count), a literal where its index is, as a function's call on literals.
        /// </summary>
        private void Recurs(KExpr layers, KExpr from, KExpr seed, KExpr n, Func<KExpr, KExpr, KExpr> step, SyntaxNode at, bool length = false)
        {
            var name = "ly$" + _atoms++;
            var ly = new KVar(name);
            KExpr Upper(KExpr index) => At(layers, index, new KOp("$LS", ly));
            KQuant Layers(KExpr body, params KExpr[] triggers) => KQuant.Over(true, name, "LayerType", null, body, triggers);
            ShapeFact(Layers(Eq(At(layers, from, ly), seed), At(layers, from, ly)), at);
            var j = Atom();
            // (of an index and a layer, one quantifier of both: one step back is one use of it)
            KExpr Both(KVar index, KExpr body, params KExpr[] triggers) =>
                KQuant.BlockWith(index.Name, "int", Layers(body, triggers.Length == 0 ? new[] { Upper(index) } : triggers));
            ShapeFact(Both(j, Eq(Upper(j), At(layers, j, ly))), at);
            var j2 = Atom();
            var before = Minus(j2, KLit.One);
            // (the step, made once: of the value before, whichever layer that is read at)
            var prior = Atom();
            var stepped = KAbs.Of(prior, new InAStep().Visit(step(prior, before)));
            var within = Between(Plus(from, KLit.One), j2, Plus(n, KLit.One));
            LinqFact(Both(j2, Implies(within, Eq(Upper(j2), stepped.At(At(layers, before, ly))))), at);
            var unfolded = AndAlso(Eq(Upper(j2), stepped.At(Upper(before))), Eq(Literal(before), before));
            LinqFact(Both(j2, Implies(within, length ? AndAlso(unfolded, Eq(Literal(Upper(j2)), Upper(j2))) : unfolded), new KOp("$pattern", Upper(j2), Literal(j2))), at);
            // (its last value is named at the layer the program reads it at wherever it is spoken of, so that it unfolds
            // there: of each of the indices a comprehension is compiled under, where the facts of that one are used)
            var (read, kept) = ReadsOf(layers);
            ShapeFact(Eq(read(n), kept(n)), at);
        }

        /// <summary>
        /// The layers a running value is read at: how far back its recurrence unfolds from an index the program names.
        /// Two, as Dafny reads a function where it is asserted of; up to an index that is a literal it unfolds whole
        /// (Recurs), as a function of literals does there. CSVERIFY_FUEL: another number.
        /// </summary>
        private static readonly int Fuel = int.TryParse(Environment.GetEnvironmentVariable("CSVERIFY_FUEL"), out int fuel) ? fuel : 2;

        /// <summary>A filter by a predicate of the elements (a term over the element).</summary>
        private LSeq Filter(LSeq src, KAbs pred, SyntaxNode at)
        {
            var j = Atom();
            return FilterAt(src, KAbs.Of(j, pred.At(src.Elem.At(j))), at);
        }

        /// <summary>
        /// A filter: c[j] the matches before j (c[0] = 0, one more at each j that matches), ix[i] the i-th match's index,
        /// increasing; its length c[n], its element i the source's ix[i].
        /// </summary>
        private LSeq FilterAt(LSeq src, KAbs keep, SyntaxNode at)
        {
            var ix = LinqMapTerm("int", "int");
            var n = src.Length;
            var (count, c) = Running("int", KLit.Zero, KLit.Zero, n, (matches, at2) => Plus(matches, Ite(keep.At(at2), KLit.One, KLit.Zero)), at, length: true);
            var j3 = Atom();
            ShapeFact(Over(KLit.Zero, Plus(n, KLit.One), j3, AndAlso(Le(KLit.Zero, c(j3)), Le(c(j3), j3))), at);
            var j = Atom();
            LinqFact(Over(KLit.Zero, n, j, Implies(keep.At(j), Eq(Sel(ix, c(j)), j))), at);
            // (over a sequence written out, whose indices are literals (Recurs): where each match lands, said at the layer
            // its count is computed at, so that the element at a literal place is the source's there)
            var j4 = Atom();
            var fly = "ly$" + _atoms++;
            var placed = At(CountLayers(c(j4)), j4, new KOp("$LS", new KVar(fly)));
            LinqFact(KQuant.BlockWith(j4.Name, "int", KQuant.Over(true, fly, "LayerType", null,
                Implies(AndAlso(Between(KLit.Zero, j4, n), keep.At(j4)), Eq(Sel(ix, placed), j4)), new KExpr[] { new KOp("$pattern", placed, Literal(j4)) })), at);
            var i2 = Atom();
            LinqFact(Over(KLit.Zero, c(n), i2, AndAlso(AndAlso(Between(KLit.Zero, Sel(ix, i2), n), keep.At(Sel(ix, i2))), Eq(c(Sel(ix, i2)), i2))), at);
            // (of a tracked query's, known only where the context tracked none: each match is one of the source's
            // elements, whatever the rows hold)
            if (_known != null)
            {
                var i5 = Atom();
                ShapeFact(Over(KLit.Zero, c(n), i5, Between(KLit.Zero, Sel(ix, i5), n)), at);
            }
            // (ix is the Skolem function of "there is an i-th match", and its facts are used where a proof names ix[i].
            // A proof of at most one match names none: it refutes "two match", so those two witnesses are named here)
            LinqFact(Implies(Ge(count(n), KLit.Of(2)), Lt(Sel(ix, KLit.Zero), Sel(ix, KLit.One))), at);
            // (of two indices there are: one alone would make the next, and so on without end)
            var i3 = Atom();
            var pattern = new KOp("$pattern", Sel(ix, i3), Sel(ix, Plus(i3, KLit.One)));
            var increasing = Over(KLit.Zero, Minus(c(n), KLit.One), i3, Lt(Sel(ix, i3), Sel(ix, Plus(i3, KLit.One))), trigger: new KExpr[] { pattern });
            LinqFact(increasing, at);
            var i4 = Atom();
            var i = Atom();
            return new LSeq
            {
                Length = count(n),
                Elem = KAbs.Of(i4, src.Elem.At(Sel(ix, i4))),
                Type = src.Type,
                Index = KAbs.Of(i, Sel(ix, i)),
            };
        }

        /// <summary>
        /// A stable sort: element i is the source's p[i], p a bijection (q its inverse), in the keys' order (the first,
        /// then the next among equal ones); keys are ordered where they are integers or chars, from the first that
        /// isn't, only those before it are.
        /// </summary>
        private LSeq Sort(LSeq src, List<((IOperation, IParameterSymbol, IParameterSymbol) key, ITypeSymbol type, bool down)> keys, SyntaxNode at)
        {
            var p = LinqMapTerm("int", "int");
            var qv = LinqMapTerm("int", "int");
            var n = src.Length;
            var i2 = Atom();
            ShapeFact(Over(KLit.Zero, n, i2, AndAlso(Between(KLit.Zero, Sel(p, i2), n), Eq(Sel(qv, Sel(p, i2)), i2))), at);
            var j = Atom();
            ShapeFact(Over(KLit.Zero, n, j, AndAlso(Between(KLit.Zero, Sel(qv, j), n), Eq(Sel(p, Sel(qv, j)), j))), at);
            int prefix = keys.TakeWhile(k => k.type != null && (IsIntegral(k.type) || k.type.SpecialType == SpecialType.System_Char)).Count();
            if (prefix > 0)
            {
                var i = Atom();
                LinqFact(Over(KLit.Zero, Minus(n, KLit.One), i, InOrder(Sel(p, i), Sel(p, Plus(i, KLit.One)), 0, prefix, keys, src)), at);
            }
            var i3 = Atom();
            return new LSeq
            {
                Length = n,
                Elem = KAbs.Of(i3, src.Elem.At(Sel(p, i3))),
                Type = src.Type,
            };
        }

        private KExpr InOrder(KExpr a, KExpr b, int level, int prefix, List<((IOperation, IParameterSymbol, IParameterSymbol) key, ITypeSymbol type, bool down)> keys, LSeq src)
        {
            if (level == prefix)
            {
                return prefix == keys.Count ? Lt(a, b) : KLit.True;
            }
            var (x, y) = (Apply(keys[level].key, src.Elem.At(a)), Apply(keys[level].key, src.Elem.At(b)));
            return OrElse(keys[level].down ? Gt(x, y) : Lt(x, y), AndAlso(Eq(x, y), InOrder(a, b, level + 1, prefix, keys, src)));
        }

        /// <summary>A call of Enumerable read here (in code): a query copied (ToArray, ToList), or read (Count, Sum, Max, ...).</summary>
        /// <param name="name">the operator, where the call is another's form of it (EF's ...Async, awaited); its own by default</param>
        /// <param name="resultType">what it gives, there (the awaited task's T)</param>
        /// <summary>List's Find, FindIndex, Exists and TrueForAll of a pure lambda: the first match, its index (-1 if none), Any, All.</summary>
        private KExpr ListPredicate(IInvocationOperation call)
        {
            var at = call.Syntax;
            var s = Sequence(call.Instance);
            var f = LambdaArg(call, 0);
            var t = Declare("t$" + _temps++, call.Type);
            Emit(KHavoc.Of(t));
            var v = new KVar(t);
            switch (call.TargetMethod.Name)
            {
                case "Exists":
                    var i2 = Atom();
                    ShapeFact(Eq(v, Over(KLit.Zero, s.Length, i2, Apply(f, s.Elem.At(i2), i2), forall: false)), at);
                    break;
                case "TrueForAll":
                    var i3 = Atom();
                    ShapeFact(Eq(v, Over(KLit.Zero, s.Length, i3, Apply(f, s.Elem.At(i3), i3))), at);
                    break;
                case "Find":
                {
                    if (!(Default(call.Type) is KExpr dflt))
                    {
                        throw new NotTranslated("a default of " + call.Type);
                    }
                    var m = Kept(s, f, at);
                    ShapeFact(Eq(v, Ite(Gt(m.Length, KLit.Zero), m.Elem.At(KLit.Zero), dflt)), at);
                    break;
                }
                default: // FindIndex
                    ShapeFact(AndAlso(Le(KLit.MinusOne, v), Lt(v, s.Length)), at);
                    var i4 = Atom();
                    var i = Atom();
                    ShapeFact(Ite(Eq(v, KLit.MinusOne), Over(KLit.Zero, s.Length, i4, Not(Apply(f, s.Elem.At(i4)))),
                                      AndAlso(Apply(f, s.Elem.At(v)), Over(KLit.Zero, v, i, Not(Apply(f, s.Elem.At(i)))))), at);
                    break;
            }
            return v;
        }

        private KExpr Linq(IInvocationOperation call, string name = null, ITypeSymbol resultType = null)
        {
            // (of a database query: its lambdas, the database's to evaluate)
            bool database = KernelTypes.Ef != null && DatabaseRoot(call, out _) != null;
            if (!database && name == null && ElementwiseKind(call) == "each")
            {
                return Named(Elementwise(call));
            }
            var known = _known;
            var (result, named) = (_dbResult, _dbNamed);
            // (the query's last operator: what it gives, entities or not)
            if (database && _inDatabase == 0)
            {
                (_dbResult, _dbNamed) = (resultType ?? call.Type, NamedIn(call));
            }
            bool untranslatable = database && TranslationChecks(call);
            if (database)
            {
                _inDatabase++;
            }
            try
            {
                // (a query EF can't translate throws where it runs, CSV1032: what it would give isn't known)
                if (untranslatable)
                {
                    var type = resultType ?? call.Type;
                    if (!InSubset(type))
                    {
                        throw new NotTranslated("a query's result of " + type);
                    }
                    var t = Declare("t$" + _temps++, type);
                    Emit(KHavoc.Of(t));
                    return new KVar(t);
                }
                return Named(LinqCore(call, name, resultType));
            }
            finally
            {
                if (database)
                {
                    _inDatabase--;
                }
                _known = known;
                (_dbResult, _dbNamed) = (result, named);
            }
        }

        /// <summary>A collection's model by name, declared with the collection's others.</summary>
        /// <summary>The first elements of a sequence a collection gives (a set's members, a dictionary's keys or values) are values of their type: an integer type's within its range.</summary>
        private void OfItsType(KExpr sequence, KExpr count, ITypeSymbol element, SyntaxNode at)
        {
            if (IsIntegral(element))
            {
                var i = Atom();
                ShapeFact(Over(KLit.Zero, count, i, InRange(Sel(sequence, i), element)), at);
            }
        }

        private string Model(string model, ITypeSymbol collection)
        {
            foreach (var m in ModelsOf((INamedTypeSymbol)collection))
            {
                _p.Models[m.Name] = m;
            }
            return ModelOf(model, (INamedTypeSymbol)collection).Name;
        }

        /// <summary>A member's definition was read for where it throws: only its value is made here (LinqCore).</summary>
        private bool _valueOnly;

        private KExpr LinqCore(IInvocationOperation call, string name, ITypeSymbol resultType)
        {
            var m = call.TargetMethod;
            name ??= m.Name;
            var callType = resultType ?? call.Type;
            // (a CancellationToken an async form takes says nothing of what it gives)
            var args = call.Arguments.OrderBy(a => a.Parameter.Ordinal).Where(a => !IsToken(a.Parameter.Type)).ToList();
            var at = call.Syntax;
            // (a member whose definition is read, Lowering.Queries: the value its definition gives)
            if (name == m.Name && !_valueOnly && ReadByDefinition(call, sequence: false) is KExpr defined)
            {
                if (!ReferenceEquals(defined, Unspecified))
                {
                    return LinqValue(defined, callType, at);
                }
                // (its definition says where it throws, read above, and nothing of its value: the value is the kernel's
                // construction below, of lambdas the definition applied and checked)
                _valueOnly = true;
                _fromDefinition++;
                try
                {
                    return LinqCore(call, name, resultType);
                }
                finally
                {
                    _valueOnly = false;
                    _fromDefinition--;
                }
            }
            switch (name)
            {
                case "ToArray" when args.Count == 1 && IsArray(callType):
                {
                    var s = Sequence(args[0].Value);
                    DistinctRows(args[0].Value, s, at);
                    DistinctKeys(args[0].Value, s, at);
                    var t = Declare("t$" + _temps++, callType);
                    Emit(KNew.Of(t, callType, s.Length, cells:
                        MapLambda("j$", "int", Ite(Between(KLit.Zero, new KVar("j$"), s.Length), s.Elem.At(new KVar("j$")), Default(s.Type)))));
                    return new KVar(t);
                }
                case "ToList" when args.Count == 1 && IsList(callType):
                {
                    var s = Sequence(args[0].Value);
                    DistinctRows(args[0].Value, s, at);
                    DistinctKeys(args[0].Value, s, at);
                    var t = Declare("t$" + _temps++, callType);
                    Emit(KNewCollection.Of(t, (Model("Items", callType), MapLambda("j$", "int", ToItem(s.Elem.At(new KVar("j$")), ((INamedTypeSymbol)callType).TypeArguments[0]))), (SizeMap, s.Length)));
                    return new KVar(t);
                }
                // (a new set: its members are what some element is; as many as the elements where no two are the
                // same, else fewer, and some where there are any)
                case "ToHashSet" when args.Count == 1 && _inDatabase == 0 && CollectionKind(callType) == "HashSet" && IsCollection(callType):
                {
                    var s = Sequence(args[0].Value);
                    var elem = ((INamedTypeSymbol)callType).TypeArguments[0];
                    var n = LinqMapTerm("int");
                    ShapeFact(AndAlso(Le(KLit.Zero, n), Le(n, s.Length)), at);
                    ShapeFact(Implies(Gt(s.Length, KLit.Zero), Gt(n, KLit.Zero)), at);
                    var i2 = Atom();
                    var j = Atom();
                    ShapeFact(Implies(Over(KLit.Zero, s.Length, i2, Over(KLit.Zero, i2, j, Ne(Keyed(s.Elem.At(j), elem), Keyed(s.Elem.At(i2), elem)))), Eq(n, s.Length)), at);
                    var t = Declare("t$" + _temps++, callType);
                    var i = Atom();
                    Emit(KNewCollection.Of(
                        t,
                        (Model("Members", callType), MapLambda("k$", StoredType(elem), Over(KLit.Zero, s.Length, i, Eq(Key(s.Elem.At(i), elem), new KVar("k$")), forall: false))),
                        (SizeMap, n)));
                    return new KVar(t);
                }
                case "Count" or "LongCount" when args.Count <= 2:
                    return LinqValue(FilteredSequence(true, args, call, at).Length, callType, at);
                case "Any" when args.Count <= 2:
                    return LinqValue(Gt(FilteredSequence(true, args, call, at).Length, KLit.Zero), callType, at);
                case "All" when args.Count == 2:
                {
                    var s = Sequence(args[0].Value);
                    var f = LambdaArg(call, 1);
                    var i = Atom();
                    return LinqValue(Over(KLit.Zero, s.Length, i, Apply(f, s.Elem.At(i), i)), callType, at);
                }
                // (a dictionary, of the library's: only where it throws, a key that's null or an earlier one's, as its definition says)
                case "ToDictionary" when args.Count is 2 or 3 && _inDatabase == 0 && IsCollection(callType) && LambdaArg(call, 1) is var kf && kf.p2 == null:
                {
                    // (where it throws: its definition's, where that was read)
                    if (!_valueOnly)
                    {
                        var s = Sequence(args[0].Value);
                        var keyType = kf.body.Type;
                        var i = Atom();
                        var j = Atom();
                        CheckPrecondition(Over(KLit.Zero, s.Length, i, AndAlso(IsNullable(keyType) ? NotNull(Apply(kf, s.Elem.At(i))) : KLit.True,
                                                                        Not(Over(KLit.Zero, i, j, SameValue(Apply(kf, s.Elem.At(j)), Apply(kf, s.Elem.At(i)), keyType), forall: false)))), "Spec.Forall(0, Q.Count(source), i => keySelector(Q.At(source, i)) != null && Q.Unseen(Select(source, keySelector), i))", at, name);
                    }
                    var d = Declare("t$" + _temps++, callType);
                    Emit(KHavoc.Of(d));
                    ShapeFact(NotNull(new KVar(d)), at);
                    return new KVar(d);
                }
                // (two sequences of the same length, element by element the same)
                case "SequenceEqual" when args.Count == 2 && _inDatabase == 0:
                {
                    var a = Sequence(args[0].Value);
                    var b = Sequence(args[1].Value);
                    var i = Atom();
                    return LinqValue(AndAlso(Eq(a.Length, b.Length), Over(KLit.Zero, a.Length, i, SameValue(a.Elem.At(i), b.Elem.At(i), a.Type))), callType, at);
                }
                case "Contains" when args.Count == 2:
                {
                    var s = Sequence(args[0].Value);
                    var x = Expr(args[1].Value);
                    var i = Atom();
                    return LinqValue(Over(KLit.Zero, s.Length, i, SameValue(s.Elem.At(i), x, s.Type), forall: false), callType, at);
                }
                case "First" or "Last" or "FirstOrDefault" or "LastOrDefault" when args.Count <= 2:
                {
                    var s = FilteredSequence(true, args, call, at);
                    DatabaseOrder(call, args[0].Value, s.Length);
                    var pos = name.StartsWith("First") ? KLit.Zero : (KExpr)Minus(s.Length, KLit.One);
                    if (!name.EndsWith("OrDefault"))
                    {
                        CheckPrecondition(Gt(s.Length, KLit.Zero), args.Count == 1 ? "Q.Count(source) > 0" : "a matching element", at, name);
                        return LinqValue(s.Elem.At(pos), callType, at);
                    }
                    if (!(Default(callType) is KExpr dflt))
                    {
                        throw new NotTranslated("a default of " + callType);
                    }
                    return LinqValue(Ite(Gt(s.Length, KLit.Zero), s.Elem.At(pos), dflt), callType, at);
                }
                case "Single" or "SingleOrDefault" when args.Count <= 2:
                {
                    // (one, or with OrDefault none, else InvalidOperationException: its precondition)
                    var s = FilteredSequence(true, args, call, at);
                    var src = args.Count == 1 ? "Q.Count(source)" : "Q.Count(Where(source, predicate))";
                    if (name == "Single")
                    {
                        CheckPrecondition(Eq(s.Length, KLit.One), src + " == 1", at, name);
                        return LinqValue(s.Elem.At(KLit.Zero), callType, at);
                    }
                    CheckPrecondition(Le(s.Length, KLit.One), src + " <= 1", at, name);
                    if (!(Default(callType) is KExpr sd))
                    {
                        throw new NotTranslated("a default of " + callType);
                    }
                    return LinqValue(Ite(Eq(s.Length, KLit.One), s.Elem.At(KLit.Zero), sd), callType, at);
                }
                // (the first element whose key is least, or greatest: an integer key)
                // (or a date's or a time's, which its ticks order)
                case "MinBy" or "MaxBy" when args.Count == 2 && _inDatabase == 0 && LambdaArg(call, 1) is var by && by.p2 == null && (IsIntegral(by.body.Type) || IsOpaqueTicks(by.body.Type)):
                {
                    var s = Sequence(args[0].Value);
                    // (of no elements: null, where their type has one; it throws otherwise, as .NET's does)
                    bool nullOfNone = s.Type.IsReferenceType || IsNullableValue(s.Type);
                    var some = Gt(s.Length, KLit.Zero);
                    if (!nullOfNone)
                    {
                        CheckPrecondition(some, "Q.Count(source) > 0 || default(T) == null", at, name);
                    }
                    var ix = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                    Emit(KHavoc.Of(ix));
                    var iv = new KVar(ix);
                    var better = name == "MinBy" ? "<" : ">";
                    LinqFact(Implies(some, AndAlso(Le(KLit.Zero, iv), Lt(iv, s.Length))), at);
                    var i2 = Atom();
                    LinqFact(Implies(some, Over(KLit.Zero, s.Length, i2, Not(new KOp(better, Apply(by, s.Elem.At(i2)), Apply(by, s.Elem.At(iv)))))), at);
                    var i = Atom();
                    LinqFact(Implies(some, Over(KLit.Zero, iv, i, new KOp(better == "<" ? ">" : "<", Apply(by, s.Elem.At(i)), Apply(by, s.Elem.At(iv))))), at);
                    return LinqValue(nullOfNone ? Ite(some, s.Elem.At(iv), KLit.Null) : s.Elem.At(iv), callType, at);
                }
                // (of doubles: Min is NaN where one is; Max passes NaNs over, NaN only where all are, as .NET compares them)
                case "Max" or "Min" when args.Count <= 2 && IsFloating(callType) && _inDatabase == 0:
                {
                    var s = MappedSequence(args, call, callType);
                    CheckPrecondition(Gt(s.Length, KLit.Zero), "Q.Count(source) > 0", at, name);
                    var n = FloatSize(callType);
                    var r = Declare("t$" + _temps++, callType);
                    Emit(KHavoc.Of(r));
                    var rv = new KVar(r);
                    var i2 = Atom();
                    var anyNaN = Over(KLit.Zero, s.Length, i2, IsNaN(s.Elem.At(i2), n), forall: false);
                    var i3 = Atom();
                    var allNaN = Over(KLit.Zero, s.Length, i3, IsNaN(s.Elem.At(i3), n));
                    var i4 = Atom();
                    LinqFact(Over(KLit.Zero, s.Length, i4, Eq(s.Elem.At(i4), rv), forall: false), at);
                    if (name == "Min")
                    {
                        LinqFact(Eq(IsNaN(rv, n), anyNaN), at);
                        var i = Atom();
                        LinqFact(Over(KLit.Zero, s.Length, i, OrElse(IsNaN(rv, n), new KOp("$fp.leq" + n, rv, s.Elem.At(i)))), at);
                    }
                    else
                    {
                        LinqFact(Eq(IsNaN(rv, n), allNaN), at);
                        var i = Atom();
                        LinqFact(Over(KLit.Zero, s.Length, i, OrElse(IsNaN(s.Elem.At(i), n), new KOp("$fp.leq" + n, s.Elem.At(i), rv))), at);
                    }
                    return rv;
                }
                // (a date's or a time's ticks too, which its order is; a query's in the database, of dates: not every
                // provider orders a column of times)
                case "Max" or "Min" when args.Count <= 2 && (IsIntegral(callType) || IsOpaqueTicks(callType) && (_inDatabase == 0 || callType.Name is "DateTime" or "DateOnly")):
                {
                    var s = MappedSequence(args, call, callType);
                    CheckPrecondition(Gt(s.Length, KLit.Zero), "Q.Count(source) > 0", at, name);
                    var r = Declare("t$" + _temps++, callType);
                    Emit(KHavoc.Of(r));
                    var rv = new KVar(r);
                    var i2 = Atom();
                    LinqFact(Over(KLit.Zero, s.Length, i2, Eq(s.Elem.At(i2), rv), forall: false), at);
                    var i = Atom();
                    LinqFact(Over(KLit.Zero, s.Length, i, new KOp(name == "Max" ? "<=" : ">=", s.Elem.At(i), rv)), at);
                    return rv;
                }
                // (of nullable values, in memory as in SQL: the nulls passed over, and null where every one is, or there is none)
                case "Max" or "Min" when args.Count <= 2 && IsNullableValue(callType) && Underlying(callType) is var of &&
                                         (IsIntegral(of) || IsOpaqueTicks(of) && (_inDatabase == 0 || of.Name is "DateTime" or "DateOnly")):
                {
                    var s = MappedSequence(args, call, callType);
                    var r = Declare("t$" + _temps++, callType);
                    Emit(KHavoc.Of(r));
                    var rv = new KVar(r);
                    var i = Atom();
                    LinqFact(Implies(IsNull(rv), Over(KLit.Zero, s.Length, i, IsNull(s.Elem.At(i)))), at);
                    var i2 = Atom();
                    LinqFact(Implies(NotNull(rv), Over(KLit.Zero, s.Length, i2, Eq(s.Elem.At(i2), rv), forall: false)), at);
                    var i3 = Atom();
                    LinqFact(Over(KLit.Zero, s.Length, i3, OrElse(IsNull(s.Elem.At(i3)),
                        AndAlso(NotNull(rv), new KOp(name == "Max" ? "<=" : ">=", NullableValue(s.Elem.At(i3), callType), NullableValue(rv, callType))))), at);
                    return rv;
                }
                case "Sum" when args.Count <= 2 && IsIntegral(callType):
                {
                    var s = MappedSequence(args, call, callType);
                    // (every partial sum in range: .NET adds them checked)
                    var (acc, _) = Running("int", KLit.Zero, KLit.Zero, s.Length, (sum, j2) => Plus(sum, s.Elem.At(j2)), at);
                    var (lo, hi) = Range(callType.SpecialType);
                    var j = Atom();
                    CheckPrecondition(Over(KLit.Zero, Plus(s.Length, KLit.One), j, AndAlso(Le(Number(lo), acc(j)), Le(acc(j), Number(hi)))), "every partial sum in range", at, name);
                    return LinqValue(acc(s.Length), callType, at);
                }
                // (decimals: added in order from 0, each sum rounded where it isn't representable, as decimal + is;
                // what it gives is a decimal, so one past MaxValue, which throws, isn't given)
                case "Sum" when args.Count <= 2 && IsDecimal(callType):
                {
                    var s = MappedSequence(args, call, callType);
                    if (!IsDecimal(s.Type))
                    {
                        throw new NotTranslated("LINQ's Sum of " + s.Type);
                    }
                    var (acc, _) = Running("int", KLit.Zero, KLit.Zero, s.Length, (sum, j) => new KOp("$dround", Plus(sum, s.Elem.At(j))), at);
                    return LinqValue(acc(s.Length), callType, at);
                }
                // (floating point: IEEE, added in order from 0.0, rounded at each step, as .NET adds them)
                // (a fold, as its definition is: Q.Fold(Skip(source, 1), Q.At(source, 0), func) without a seed, which
                // needs an element (CSV1001); a running accumulator, func of the one before and the element)
                case "Aggregate" when (args.Count == 2 || args.Count == 3) && Scalar(callType):
                {
                    var s = Sequence(args[0].Value);
                    var f = LambdaArg(call, args.Count - 1);
                    if (f.p2 == null)
                    {
                        throw new NotTranslated("LINQ's Aggregate of a function of one parameter");
                    }
                    KExpr seed, from;
                    if (args.Count == 2)
                    {
                        CheckPrecondition(Gt(s.Length, KLit.Zero), "Q.Count(source) > 0", at, name);
                        (seed, from) = (s.Elem.At(KLit.Zero), KLit.One);
                    }
                    else
                    {
                        (seed, from) = (Expr(args[1].Value), KLit.Zero);
                    }
                    var (acc, _) = Running(TypeOf(callType), from, seed, s.Length, (folded, j) => Apply(f, folded, s.Elem.At(j)), at);
                    return LinqValue(acc(s.Length), callType, at);
                }
                case "Sum" or "Average" when args.Count <= 2 && callType.SpecialType == SpecialType.System_Double:
                {
                    var s = MappedSequence(args, call, callType);
                    if (name == "Average")
                    {
                        CheckPrecondition(Gt(s.Length, KLit.Zero), "Q.Count(source) > 0", at, name);
                    }
                    var count = FloatOfInteger(s.Length, Range(SpecialType.System_Int32), "64", inSpec: false);
                    if (s.Type.SpecialType == SpecialType.System_Double)
                    {
                        var (acc, _) = Running("float53e11", KLit.Zero, FloatLiteral(0.0, callType), s.Length, (added, j) => new KOp("$fp.add64", added, s.Elem.At(j)), at);
                        return LinqValue(name == "Sum" ? acc(s.Length) : new KOp("$fp.div64", acc(s.Length), count), callType, at);
                    }
                    if (name == "Sum" || !IsIntegral(s.Type))
                    {
                        throw new NotTranslated("LINQ's " + name + " of " + s.Type);
                    }
                    // (an integer average: summed as long, exactly, then divided as doubles)
                    var (sum, _) = Running("int", KLit.Zero, KLit.Zero, s.Length, (added, j2) => Plus(added, s.Elem.At(j2)), at);
                    return LinqValue(new KOp("$fp.div64", FloatOfInteger(sum(s.Length), Range(SpecialType.System_Int64), "64", inSpec: false), count), callType, at);
                }
                // (a fold over an accumulator that is no scalar, a string built up: its step runs once for each element,
                // changes nothing and takes whatever it is given; what the fold gives isn't known, but of its type)
                case "Aggregate" when (args.Count == 2 || args.Count == 3) && InSubset(callType) && _inDatabase == 0:
                {
                    var s = Sequence(args[0].Value);
                    var f = LambdaArg(call, args.Count - 1);
                    if (f.p2 == null)
                    {
                        throw new NotTranslated("LINQ's Aggregate of a function of one parameter");
                    }
                    // (the step is handed accumulators not known here: it must take any)
                    if (args[args.Count - 1].Value.DescendantsAndSelf().OfType<IAnonymousFunctionOperation>().Any(fn => _contractOf?.Invoke(fn.Symbol)?.Requires.Count > 0))
                    {
                        throw new NotTranslated("LINQ's Aggregate of a step that states a precondition, over an accumulator that isn't a scalar");
                    }
                    if (args.Count == 2)
                    {
                        CheckPrecondition(Gt(s.Length, KLit.Zero), "Q.Count(source) > 0", at, name);
                    }
                    else
                    {
                        Emit(KAssign.Of(Declare("t$" + _temps++, args[1].Value.Type), Expr(args[1].Value)));
                    }
                    var folded = Declare("t$" + _temps++, callType);
                    Emit(KHavoc.Of(folded));
                    if (MathTypes.SaysNotNull(callType))
                    {
                        Emit(KAssume.Of(NoNulls(new KVar(folded), callType), Why.Contract));
                    }
                    return new KVar(folded);
                }
                // (a query kept as a value, returned or handed on: an object of the library's)
                case var _ when QueryAsValue(call, callType) is KExpr kept:
                    return kept;
                default:
                    throw new NotTranslated("LINQ's " + name);
            }
        }

        private KExpr IsNaN(KExpr x, string n) => new KOp("$fp.isNaN" + n, x);

        private LSeq MappedSequence(List<IArgumentOperation> args, IInvocationOperation call, ITypeSymbol callType)
        {
            var src = Sequence(args[0].Value);
            if (args.Count == 1)
            {
                return src;
            }
            var f = LambdaArg(call, 1);
            var i = Atom();
            return new LSeq
            {
                Length = src.Length,
                Elem = KAbs.Of(i, Apply(f, src.Elem.At(i), i)),
                Type = ElementOf(callType) ?? f.body.Type,
            };
        }

        private LSeq FilteredSequence(bool withPredicate, List<IArgumentOperation> args, IInvocationOperation call, SyntaxNode at)
        {
            var src = Sequence(args[0].Value);
            if (!withPredicate || args.Count == 1)
            {
                // (of a tracking query, what joins its filtered rows is known only where the context tracked none; how
                // many there are at most, always)
                if (withPredicate && KernelTypes.Ef != null)
                {
                    AtMostOneRow(RelOf(args[0].Value), src, at);
                }
                return src;
            }
            var f = LambdaArg(call, 1);
            var s = ByKey(call, () => Kept(src, f, at));
            AtMostOneRow(call, s, at);
            return s;
        }

        /// <summary>
        /// A query of LINQ to Objects as a value (returned, handed to a method): some sequence, not null, which reads its
        /// source and runs its lambdas when it is enumerated, wherever that is. So its lambdas are pure, and take any
        /// element: each is verified on its own, not of what the source holds here, and none states a precondition
        /// (CSV1029). What it gives then isn't known here. Null where the call is no such query.
        /// </summary>
        private KExpr QueryAsValue(IInvocationOperation call, ITypeSymbol type)
        {
            if (_inDatabase > 0 || !IsSequence(type) || !IsEnumerableCall(call.TargetMethod) && DefinitionOf(call.TargetMethod) == null)
            {
                return null;
            }
            // (as it reads now: its source evaluated, each lambda one a query can read)
            var now = Sequence(call);
            if (MathTypes.SaysHeld(now.Type) && MayHoldNull(call))
            {
                NoneNull(now, call.Syntax, $"'{call.Syntax}' might hold null, where it becomes a sequence of {now.Type.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)}, which is not nullable");
            }
            // (it runs when the query is enumerated, in whatever state that is: verified on its own, of any element,
            // not of what the source holds here; a precondition it states isn't known to hold then)
            foreach (var fn in call.DescendantsAndSelf().Select(o => o as IAnonymousFunctionOperation ?? (o is IFlowAnonymousFunctionOperation flow ? LambdaBySymbol(flow) : null)).Where(o => o != null).ToList())
            {
                if (fn.Body.Operations.Any(s => s is IExpressionStatementOperation { Operation: IInvocationOperation { TargetMethod: { Name: "Requires" } clause } } && SpecSymbols.IsSpecClass(clause.ContainingType)))
                {
                    Emit(KCheck.Of(KLit.False, "CSV1029", fn.Syntax,
                        $"'{call.TargetMethod.Name}' may call this with anything (its query runs later), but its precondition might not hold for them all"));
                }
                // (a query a lambda gives is its caller's: a member that enumerates it there reads it where it applies the lambda)
                if (_m.MethodKind != MethodKind.AnonymousFunction)
                {
                    _p.UncheckedLambdas.Add(fn.Symbol.OriginalDefinition);
                }
            }
            var q = Declare("t$" + _temps++, type);
            Emit(KHavoc.Of(q));
            Emit(KAssume.Of(NotNull(new KVar(q)), Why.Library));
            return new KVar(q);
        }

        /// <summary>
        /// The collection a property of the program's is, where its getter only returns a field of its object that holds
        /// one (public IReadOnlyList&lt;T&gt; Items => items;): the field's type, a List's or an array's. Else null.
        /// </summary>
        private static ITypeSymbol Behind(IOperation src)
        {
            if (!(src is IPropertyReferenceOperation { Property: { IsStatic: false, IsVirtual: false, IsAbstract: false, IsOverride: false } p }) ||
                p.ContainingType.TypeKind != TypeKind.Class || p.DeclaringSyntaxReferences.Length != 1 ||
                !(p.DeclaringSyntaxReferences[0].GetSyntax() is Microsoft.CodeAnalysis.CSharp.Syntax.PropertyDeclarationSyntax declared))
            {
                return null;
            }
            var get = declared.AccessorList?.Accessors.FirstOrDefault(a => a.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.GetAccessorDeclaration));
            var returned = declared.ExpressionBody?.Expression ?? get?.ExpressionBody?.Expression ??
                           (get?.Body is { Statements: { Count: 1 } only } && only[0] is Microsoft.CodeAnalysis.CSharp.Syntax.ReturnStatementSyntax ret ? ret.Expression : null);
            if (returned is Microsoft.CodeAnalysis.CSharp.Syntax.MemberAccessExpressionSyntax { Expression: Microsoft.CodeAnalysis.CSharp.Syntax.ThisExpressionSyntax } own)
            {
                returned = own.Name;
            }
            if (!(returned is Microsoft.CodeAnalysis.CSharp.Syntax.IdentifierNameSyntax) ||
                !(KernelTypes.Compilation.ModelOf(returned.SyntaxTree).GetSymbolInfo(returned).Symbol is ISymbol { IsStatic: false } field) || !IsField(field) ||
                !SymbolEqualityComparer.Default.Equals(field.ContainingType, p.ContainingType))
            {
                return null;
            }
            var held = FieldType(field);
            return IsArray(held) || IsCollection(held) && CollectionKind(held) == "List" ? held : null;
        }

        /// <summary>
        /// The elements a predicate keeps: by what each is, or, where the predicate calls a library's method whose value
        /// is of the element as it is read there (QuietLibraryCall), by its place.
        /// </summary>
        private LSeq Kept(LSeq src, (IOperation body, IParameterSymbol p1, IParameterSymbol p2) f, SyntaxNode at)
        {
            if (_inDatabase == 0 && f.p2 == null && HasQuietCalls(f.body, 0))
            {
                var j = Atom();
                return FilterAt(src, KAbs.Of(j, Apply(f, src.Elem.At(j), j)), at);
            }
            var x = Atom();
            return Filter(src, KAbs.Of(x, Apply(f, x)), at);
        }

        /// <summary>
        /// A filter's facts, of a tracked query whose predicate reads its row only by key columns compared alike: known
        /// whatever the context tracked. A tracked entity's key is its row's (EF throws where one changes, CSV1033), so
        /// the database and the tracked objects match the same rows.
        /// </summary>
        private T ByKey<T>(IInvocationOperation call, System.Func<T> facts)
        {
            var known = _known;
            if (known != null && KeyPredicate(call))
            {
                _known = null;
            }
            try
            {
                return facts();
            }
            finally
            {
                _known = known;
            }
        }

        /// <summary>
        /// A database filter that fixes every column of a key of its rows (Rel's): at most one row, tracked or not. The
        /// database's rows are distinct by each key, and tracking changes which instance a row is, not how many rows
        /// there are (#125).
        /// </summary>
        private void AtMostOneRow(IInvocationOperation call, LSeq s, SyntaxNode at)
        {
            var args = call.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            if (KernelTypes.Ef != null && args.Count >= 2)
            {
                AtMostOneRow(Filtered(RelOf(args[0].Value), args[1].Value), s, at);
            }
        }

        private void AtMostOneRow(Rel rows, LSeq s, SyntaxNode at)
        {
            if (rows == null)
            {
                return;
            }
            if (rows.AtMostOne)
            {
                ShapeFact(Le(s.Length, KLit.One), at);
            }
            // (by an index that is unique among the rows its filter keeps: where these are of them)
            else if (AtMostOneWhen(rows) is KExpr when)
            {
                ShapeFact(Implies(when, Le(s.Length, KLit.One)), at);
            }
        }

        /// <summary>
        /// A query of a table's rows themselves (not a projection) gives a different object at each index, tracked or
        /// not: EF gives one instance a key, and the database's rows are distinct by key (#128).
        /// </summary>
        private void DistinctRows(IOperation source, LSeq s, SyntaxNode at)
        {
            if (KernelTypes.Ef == null || RelOf(source) is not { Projected: false })
            {
                return;
            }
            var i = Atom();
            var j = Atom();
            ShapeFact(Over(KLit.Zero, s.Length, i, Over(KLit.Zero, s.Length, j, OrElse(Eq(i, j), Ne(s.Elem.At(i), s.Elem.At(j))))), at);
        }

        /// <summary>A database query's predicate (its second argument) that reads its row only by key properties of a type the database and .NET compare alike.</summary>
        private bool KeyPredicate(IInvocationOperation call)
        {
            if (KernelTypes.Ef == null || DatabaseRoot(call, out _) == null || call.Arguments.FirstOrDefault(a => a.Parameter.Ordinal == 1)?.Value is not IOperation arg ||
                PureLambda(arg) is not var (body, p, _) || p == null || KernelTypes.Ef.EntityOf(p.Type) is not EfModel.Entity e)
            {
                return false;
            }
            return body.DescendantsAndSelf().OfType<IParameterReferenceOperation>().Where(r => SymbolEqualityComparer.Default.Equals(r.Parameter, p))
                .All(r => r.Parent is IPropertyReferenceOperation pr && pr.Instance == r && e.IsKeyProperty(pr.Property) && KeyComparedAlike(pr.Property.Type));
        }

        /// <summary>
        /// A key's type the database and .NET compare alike: one compared alike itself, or a record struct a value
        /// converter stores (a typed id), which its == compares by its parts, each of such a type.
        /// </summary>
        private static bool KeyComparedAlike(ITypeSymbol t) =>
            ComparedAlike(t) || t is INamedTypeSymbol { IsRecord: true } n && IsStruct(n) && !OwnEquals(n) && PartsOf(n).All(KeyComparedAlike);

        private KExpr LinqValue(KExpr v, ITypeSymbol callType, SyntaxNode at)
        {
            // (of each element of a comprehension: the term itself, no variable holds a value for each)
            if (_lift.Count > 0)
            {
                return v;
            }
            var t = Declare("t$" + _temps++, callType);
            Emit(KHavoc.Of(t));
            ShapeFact(Eq(new KVar(t), v), at);
            return new KVar(t);
        }

        private void CheckPrecondition(KExpr cond, string text, SyntaxNode at, string name) => Emit(KCheck.Of(Named(Lifted(Leaving(cond))), "CSV1001", at, $"precondition '{text}' of '{name}' might not hold"));
    }
}
