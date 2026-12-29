using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Specifications: as mathematics, their well-definedness (CSV1012); library stubs' models; substitution.</summary>
    internal sealed partial class Checks
    {
        /// <summary>
        /// The objects a function's body (as mathematics) reads the fields and cells of, as a set: null where it reads
        /// anything else (another function, the allocation, an object named by a quantifier's variable).
        /// </summary>
        private static MExpr InferReads(MExpr body)
        {
            var objects = new List<MExpr>();
            var keys = new HashSet<string>();
            if (!InferReadsWalk(body, keys, objects) || objects.Count == 0)
            {
                return null;
            }
            MExpr union = null;
            foreach (var o in objects)
            {
                var one = new MOp("set.of", o);
                union = union == null ? one : new MOp("set.union", union, one);
            }
            return union;
        }

        private static bool InferReadsWalk(MExpr e, HashSet<string> keys, List<MExpr> objects)
        {
            switch (e)
            {
                case MLit or MBound: return true;
                case MVar v: return v.Name != AllocMap;
                case MOp { Op: "sel" } s when s.Args[0] is MVar map && IsObjectState(map.Name):
                    // (an object named by a quantifier's variable: no set of objects says which)
                    if (s.Args[1].HasLooseBound())
                    {
                        return false;
                    }
                    if (keys.Add(StructuralKey(s.Args[1])))
                    {
                        objects.Add(s.Args[1]);
                    }
                    return s.Args.Skip(1).All(e => InferReadsWalk(e, keys, objects));
                case MOp op: return op.Args.All(e => InferReadsWalk(e, keys, objects));
                case MQuant q: return (q.Range == null || InferReadsWalk(q.Range, keys, objects)) && InferReadsWalk(q.Body, keys, objects);
                case MMapLambda l: return InferReadsWalk(l.Body, keys, objects);
                default: return false;
            }
        }

        private static string StructuralKey(MExpr e) => e switch
        {
            MVar v => v.Name,
            MLit l => l.Text,
            MOp op => op.Op + "(" + string.Join(",", op.Args.Select(StructuralKey)) + ")",
            _ => "?" + System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(e),
        };


        /// <summary>A specification's well-definedness, asserted (CSV1012) where it is evaluated, under what holds before it.</summary>
        private void WellDefined(List<MExpr> wf, SyntaxNode at, List<MExpr> before)
        {
            if (wf.Count == 0)
            {
                return;
            }
            var cond = And(wf);
            if (before != null && before.Count > 0)
            {
                cond = Implies(And(before), cond);
            }
            // (checked, not assumed after: what an ill-defined specification says is unknown)
            Assert(cond, At("CSV1012", at, $"specification might not be well-defined: '{at}'" + (wf.Any(w => w.Subterms().Any(_founded.Contains)) ? $" (in the proof of '{_p.Method.Name}', a use of it, or of what calls it, needs a smaller Spec.Decreases)" : "")), true);
        }

        // ------------------------------------------------------------------ exceptions

        /// <summary>Is the exception of this type (any is a System.Exception)?</summary>
        internal static MExpr Is(MExpr ex, ITypeSymbol type) =>
            type.ToDisplayString() == "System.Exception" ? MLit.True : new MOp("sub", new MOp("dtype", ex), new MLit(TypeConst(type)));

        // ------------------------------------------------------------------ strings

        /// <summary>
        /// Two strings compared: of one length, and different, they differ at some index (a string is its characters).
        /// </summary>
        private static MExpr Extensional(MExpr x, MExpr y)
        {
            var at = new MOp("sdiff", x, y);
            return Implies(AndAlso(AndAlso(AndAlso(NotNull(x), NotNull(y)), Ne(x, y)),
                                             Eq(new MOp("slen", x), new MOp("slen", y))),
                AndAlso(AndAlso(Le(MLit.Zero, at), Lt(at, new MOp("slen", x))), Ne(new MOp("sat", x, at), new MOp("sat", y, at))));
        }

        /// <summary>A stub's parameters given values: its receiver (@this, first), then the member's arguments.</summary>
        private Dictionary<string, MExpr> StubGiven(IMethodSymbol callee, MExpr receiver, MExpr[] args)
        {
            var stub = _program.ContractOf(callee).Stub;
            var values = (receiver == null ? args : new[] { receiver }.Concat(args)).ToArray();
            var given = stub.Parameters.Select((x, k) => (x, k)).Where(x => x.k < values.Length).ToDictionary(x => Local(x.x), x => values[x.k]);
            // (an instance member's stub, @this: this, as its contract reads it)
            if (receiver != null && !callee.IsStatic)
            {
                given["this"] = receiver;
            }
            return given;
        }

        private MExpr StubApp(KFnCall call, MExpr receiver, MExpr[] args)
        {
            var callee = call.Callee;
            return new MFnApp
            {
                Callee = callee,
                Function = StubName(callee),
                Plain = true,
                // (a generic one without a receiver: its type arguments first)
                // (one of the state: the state first)
                Args = call.TypeTags.Select(t => Spec(t, out _)).Concat(ReadsState(callee) ? new MExpr[] { new MOp("$state") } : new MExpr[0])
                    .Concat(StubModels(callee, _program.ContractOf(callee)).Select(m => (MExpr)new MVar(m.Name))).Concat(receiver == null ? args : new[] { receiver }.Concat(args)).ToArray(),
            };
        }

        /// <summary>The models a collection's [Pure] member is a function of (its version aside); none for a string's or a static stub's.</summary>
        public static List<HeapMap> StubModels(IMethodSymbol callee, Contract contract)
        {
            var models = IsCollection(callee.ContainingType) ? ModelsOf((INamedTypeSymbol)callee.ContainingType).Where(m => m.Name != VersionMap).ToList() : new List<HeapMap>();
            // (one of the state: and of what the kernel has no model of)
            if (ReadsState(callee))
            {
                models.Add(MapOf(HiddenMap));
            }
            // (and the models its stub declares, that its contract reads)
            if (contract != null)
            {
                foreach (var m in contract.Requires.Concat(contract.Ensures.Select(e => e.Expr)).Where(x => x != null).SelectMany(x => Microsoft.CodeAnalysis.Operations.OperationExtensions.DescendantsAndSelf(x)).OfType<Microsoft.CodeAnalysis.Operations.IInvocationOperation>()
                             .Where(i => SpecSymbols.IsModel(i.TargetMethod.OriginalDefinition) && i.TargetMethod.IsStatic && i.Arguments.Length >= 1 && !i.TargetMethod.Parameters[0].Type.IsValueType && (!IsCollection(callee.ContainingType) || ModelOf(i.TargetMethod.Name, (INamedTypeSymbol)callee.ContainingType) == null))
                             .Select(i => UserModel(i.TargetMethod.OriginalDefinition)).OrderBy(x => x.Name, System.StringComparer.Ordinal))
                {
                    if (!models.Any(x => x.Name == m.Name))
                    {
                        models.Add(m);
                    }
                }
            }
            return models;
        }

        public static string StubName(IMethodSymbol m) => "lib$" + Name(m);

        /// <summary>A specification as mathematics, outside any procedure (a stub's contract, for its axioms).</summary>
        public static MExpr MathOf(KExpr e, IProgramFacts program, IMethodSymbol m)
        {
            var c = new Checks(new KProcedure { Method = m }, program);
            return c.Spec(e, out _);
        }

        // ------------------------------------------------------------------ specifications

        /// <summary>A specification as mathematics, and what makes it well-defined (each a condition, in order).</summary>
        /// <summary>The facts the last specifications read gave, taken.</summary>
        private List<MExpr> Take()
        {
            var taken = _facts.ToList();
            _facts.Clear();
            return taken;
        }

        private MExpr Spec(KExpr e, out List<MExpr> wf)
        {
            wf = new List<MExpr>();
            return Spec(e, wf, new List<MExpr>());
        }

        /// <summary>
        /// e as a formula; what makes it well-defined is added to <paramref name="wf"/>, under <paramref name="guard"/>
        /// (what &amp;&amp; || ?: make hold where it is evaluated, and the bounds of the quantifiers around it).
        /// </summary>
        private MExpr Spec(KExpr e, List<MExpr> wf, List<MExpr> guard)
        {
            switch (e)
            {
                case KLit _: case KVar _: case KFnApp _: return MathTerms.Math(e);
                case KMapLambda lam:
                {
                    // (its variable is bound, as a quantifier's: no fact of it outlives the lambda)
                    var name = Opened();
                    _bound.Add(name);
                    try
                    {
                        return MMapLambda.Of(name, lam.Type, Spec(lam.BodyAt(name), wf, guard));
                    }
                    finally
                    {
                        _bound.Remove(name);
                        _boundFacts.RemoveAll(f => f.Mentions(new HashSet<string> { name }));
                    }
                }
                case KOp { Op: "ite" } ite:
                {
                    var c = Spec(ite.Args[0], wf, guard);
                    return Ite(c, SpecUnder(c, ite.Args[1], guard, wf), SpecUnder(Not(c), ite.Args[2], guard, wf));
                }
                case KOp { Op: "&&" } and:
                {
                    // (the right only where the left lets it be evaluated)
                    var l = Spec(and.Args[0], wf, guard);
                    return AndAlso(l, SpecUnder(l, and.Args[1], guard, wf));
                }
                case KOp { Op: "||" } or:
                {
                    var l = Spec(or.Args[0], wf, guard);
                    return OrElse(l, SpecUnder(Not(l), or.Args[1], guard, wf));
                }
                case KOp { Op: "old" } old:
                {
                    // (what it needs to be well-defined, it needs in the old state too)
                    var inner = new List<MExpr>();
                    var v = Spec(old.Args[0], inner, new List<MExpr>());
                    foreach (var c in inner)
                    {
                        AddWellDefinedness(Old(c), wf, guard, _askedBy.TryGetValue(c, out var by) ? Old(by) : null);
                    }
                    return Old(v);
                }
                // (a value defined only where its condition holds: a float cast to an integer, which must fit)
                case KOp { Op: "$need" } nd:
                {
                    AddWellDefinedness(Spec(nd.Args[0], wf, guard), wf, guard);
                    return Spec(nd.Args[1], wf, guard);
                }
                // (where a function's body doesn't throw: none of its throws reached, the functions it reads in their domains)
                case KOp { Op: "$domain" } dom:
                {
                    var (collecting, known) = (_domain, _facts.ToList());
                    _domain = new List<MExpr>();
                    try
                    {
                        Spec(dom.Args[0], new List<MExpr>(), new List<MExpr>());
                        return _domain.Count == 0 ? MLit.True : And(_domain);
                    }
                    finally
                    {
                        _domain = collecting;
                        _facts.Clear();
                        _facts.AddRange(known);
                    }
                }
                case KOp { Op: "streq" } eq:
                {
                    var (l, r) = (Spec(eq.Args[0], wf, guard), Spec(eq.Args[1], wf, guard));
                    if (!l.Mentions(_bound) && !r.Mentions(_bound))
                    {
                        _facts.Add(Extensional(l, r));
                    }
                    return Eq(l, r);
                }
                case KOp op:
                {
                    var args = op.Args.Select(a => Spec(a, wf, guard)).ToArray();
                    // (& and | of bools: both sides evaluated)
                    return new MOp(op.Op == "&" ? "&&" : op.Op == "|" ? "||" : op.Op, args);
                }
                case KArith ar: // (/ and %: the rest is mathematics already)
                {
                    var l = Spec(ar.Left, wf, guard);
                    var r = Spec(ar.Right, wf, guard);
                    if (!r.IsNonzeroLiteral)
                    {
                        AddWellDefinedness(Ne(r, MLit.Zero), wf, guard);
                    }
                    return IsDecimal(ar.Type) ? DecimalQuotient(ar.Op, l, r) : new MOp(ar.Op == "/" ? "div" : "rem", l, r);
                }
                case KIfc si:
                {
                    var x = Spec(si.Of, wf, guard);
                    var i = si.Index == null ? null : Spec(si.Index, wf, guard);
                    var count = MathTypes.IfcRead(x, null, si.Element);
                    AddWellDefinedness(i == null ? NotNull(x) : AndAlso(NotNull(x), AndAlso(Le(MLit.Zero, i), Lt(i, count))), wf, guard);
                    return i == null ? count : MathTypes.IfcRead(x, i, si.Element);
                }
                case KLet let:
                {
                    var value = Spec(let.Value, wf, guard);
                    int from = wf.Count, facts = _facts.Count, domainFrom = _domain?.Count ?? 0;
                    var name = Opened();
                    var body = Spec(let.BodyAt(name), wf, guard);
                    // (what makes the body well-defined, and what it knows, are of the local's value too)
                    var bound = new Dictionary<string, MExpr> { [name] = value };
                    for (int k = from; k < wf.Count; k++)
                    {
                        wf[k] = wf[k].Substitute(bound);
                    }
                    for (int k = domainFrom; _domain != null && k < _domain.Count; k++)
                    {
                        _domain[k] = _domain[k].Substitute(bound);
                    }
                    for (int k = facts; k < _facts.Count; k++)
                    {
                        _facts[k] = _facts[k].Substitute(bound);
                    }
                    // (a fact of the local's value that now names a quantifier's variable isn't one of the state: its
                    // quantifier states it of each value, where it closes)
                    for (int k = _facts.Count - 1; k >= facts; k--)
                    {
                        if (_facts[k].Mentions(_bound))
                        {
                            _boundFacts.Add(_facts[k]);
                            _facts.RemoveAt(k);
                        }
                    }
                    return body.Substitute(bound);
                }
                case KMultiset ms:
                {
                    // (well-defined within the array: 0 <= n <= a.Length; its contents as of where it's read)
                    var a = Spec(ms.Array, wf, guard);
                    var n = Spec(ms.Count, wf, guard);
                    AddWellDefinedness(AndAlso(AndAlso(NotNull(a), Le(MLit.Zero, n)), Le(n, Length(a))), wf, guard);
                    MExpr fuel = new MOp("$LS", new MLit("$LZ"));
                    return new MOp("$bag", fuel, MathTypes.FromRow(Sel(Elements(ms.ArrayType), a), ((IArrayTypeSymbol)ms.ArrayType).ElementType), n);
                }
                case KElem { Model: string model } le:
                {
                    // (a collection's element, of its model: where its indexer's precondition holds)
                    var a = Spec(le.Array, wf, guard);
                    var i = Spec(le.Index, wf, guard);
                    var read = Sel(model, a, i);
                    AddWellDefinedness(le.Domain != null
                        ? AndAlso(NotNull(a), Sel(le.Domain, a, i))
                        : AndAlso(AndAlso(NotNull(a), Le(MLit.Zero, i)), Lt(i, Sel(SizeMap, a))), wf, guard, read);
                    Kept(MathTypes.FromItem(read, le.ItemType), le.ItemType);
                    return read;
                }
                case KElem el:
                {
                    var a = Spec(el.Array, wf, guard);
                    var i = Spec(el.Index, wf, guard);
                    var read = el.String ? new MOp("sat", a, i) : Sel(Elements(el.ArrayType), a, i);
                    AddWellDefinedness(el.Unchecked ? (el.NoNull ? MLit.True : NotNull(a)) : AndAlso(AndAlso(NotNull(a), Le(MLit.Zero, i)), Lt(i, new MOp(el.String ? "slen" : "len", a))), wf, guard, read);
                    if (el.String)
                    {
                        return read;
                    }
                    var element = MathTypes.FromItem(read, ((IArrayTypeSymbol)el.ArrayType).ElementType);
                    Kept(element, ((IArrayTypeSymbol)el.ArrayType).ElementType);
                    return element;
                }
                case KDataField df:
                {
                    var v = Spec(df.Value, wf, guard);
                    if (!df.Struct)
                    {
                        AddWellDefinedness(NotNull(v), wf, guard);
                    }
                    return new MOp(df.Function, v);
                }
                case KCast cast:
                {
                    var v = Spec(cast.Value, wf, guard);
                    var test = Spec(cast.Test, wf, guard);
                    AddWellDefinedness(test, wf, guard);
                    if (cast.Domain)
                    {
                        InDomain(test, guard);
                    }
                    return v;
                }
                case KLen len:
                {
                    var a = Spec(len.Array, wf, guard);
                    AddWellDefinedness(NotNull(a), wf, guard);
                    return new MOp(len.String ? "slen" : "len", a);
                }
                case KFnCall { Stub: true } st:
                {
                    MExpr receiver = null;
                    if (st.Receiver != null)
                    {
                        receiver = Spec(st.Receiver, wf, guard);
                        if (!st.Callee.ContainingType.IsValueType)
                        {
                            AddWellDefinedness(NotNull(receiver), wf, guard);
                        }
                    }
                    var args = st.Args.Select(a => Spec(a, wf, guard)).ToArray();
                    var given = StubGiven(st.Callee, receiver, args);
                    var saved = _facts.ToList();
                    foreach (var r in _program.Signature(st.Callee).Requires)
                    {
                        AddWellDefinedness(Spec(r.Expr, out _).Substitute(given), wf, guard);
                    }
                    _facts.Clear();
                    _facts.AddRange(saved);
                    Founded(st, receiver, args, w => AddWellDefinedness(w, wf, guard));
                    _p.AddStub(st.Callee);
                    return StubApp(st, receiver, args);
                }
                case KAcc acc:
                {
                    var o = Spec(acc.Obj, wf, guard);
                    return _held ? Held(o) : MLit.True;
                }
                case KFieldAcc fa:
                {
                    var o = Spec(fa.Obj, wf, guard);
                    return _held ? CanWrite(o, fa.Field) : MLit.True;
                }
                case KCells cl:
                {
                    var a = Spec(cl.Arr, wf, guard);
                    var lo = Spec(cl.Lo, wf, guard);
                    var hi = Spec(cl.Hi, wf, guard);
                    // (in hand, as a condition: a method that keeps no cell permissions holds every cell)
                    if (!_held || !_p.UsesCells)
                    {
                        return MLit.True;
                    }
                    var i = new MVar("i$");
                    return MQuant.ForAll(
                        "i$",
                        Implication(AndAlso(Le(lo, i), Lt(i, hi)), Ge(Cell(a, i), Amount(cl.Read))));
                }
                case KInst inst:
                {
                    var q = Instance(inst.Pred, inst.Args.Select(a => Spec(a, wf, guard)).ToArray());
                    return _held ? Ge(Sel("pinst", q), MLit.One) : MLit.True;
                }
                case KField fd:
                {
                    if (fd.Instance == null)
                    {
                        var sv = Sel(FieldMap(fd.Field), MLit.Null);
                        if (ReadNonNull(fd.Field))
                        {
                            _facts.Add(MathTypes.NoNulls(sv, FieldType(fd.Field)));
                        }
                        return sv;
                    }
                    var o = Spec(fd.Instance, wf, guard);
                    if (!fd.OnThis && !fd.NoNull)
                    {
                        AddWellDefinedness(NotNull(o), wf, guard);
                    }
                    var v = Sel(FieldMap(fd.Field), o);
                    if (ReadNonNull(fd.Field) && !(_p.IsCtor && fd.OnThis))
                    {
                        // (of a quantifier's variable: a fact of each value of it, stated where its quantifier closes)
                        (o.Mentions(_bound) ? _boundFacts : _facts).Add(Implies(NotNull(o), MathTypes.NoNulls(v, FieldType(fd.Field))));
                    }
                    // (this constructor's object, where it is built already: in the body, whose state the flag is of)
                    else if (ReadNonNull(fd.Field) && _p.ThisEscapes && _inBody)
                    {
                        _facts.Add(Implies(new MVar(BuiltFlag), MathTypes.NoNulls(v, FieldType(fd.Field))));
                    }
                    if (IsRef(FieldType(fd.Field)) && !o.Mentions(_bound))
                    {
                        _facts.Add(Allocated(o, v));
                    }
                    if (BuiltBefore(fd.Field, o, v) is MExpr before)
                    {
                        (o.Mentions(_bound) ? _boundFacts : _facts).Add(before);
                    }
                    Kept(v, FieldType(fd.Field));
                    return v;
                }
                case KQuant q when q.Range == null:
                {
                    // (over all of its type: a delegate's arguments)
                    var name = Opened();
                    var opened = q.OpenedAt(name);
                    _bound.Add(name);
                    try
                    {
                        var body = Spec(opened.body, new List<MExpr>(), new List<MExpr>());
                        var trigger = opened.trigger?.Select(t => Spec(t, new List<MExpr>(), new List<MExpr>())).ToArray();
                        return MQuant.Of(q, name, null, body, trigger);
                    }
                    finally
                    {
                        _bound.Remove(name);
                        _boundFacts.RemoveAll(f => f.Mentions(new HashSet<string> { name }));
                    }
                }
                case KQuant q:
                {
                    var name = Opened();
                    var opened = q.OpenedAt(name);
                    // (Range is lo <= q && q < hi, from Lowering)
                    var lo = Spec(((KOp)((KOp)opened.range).Args[0]).Args[0], wf, guard);
                    var hi = Spec(((KOp)((KOp)opened.range).Args[1]).Args[1], wf, guard);
                    var range = AndAlso(Le(lo, new MVar(name)), Lt(new MVar(name), hi));
                    // (its body well-defined over the range: each condition quantified the same way)
                    var inner = new List<MExpr>();
                    _bound.Add(name);
                    MExpr body;
                    MExpr[] trigger = null;
                    try
                    {
                        body = Spec(opened.body, inner, new List<MExpr> { range });
                        trigger = opened.trigger?.Select(t => Spec(t, new List<MExpr>(), new List<MExpr>())).ToArray();
                    }
                    finally
                    {
                        _bound.Remove(name);
                    }
                    // (what reading its body lets one assume of its variable, a field not nullable isn't null: of each
                    // value in its range)
                    var its = new HashSet<string> { name };
                    foreach (var f in _boundFacts.Where(f => f.Mentions(its)).ToList())
                    {
                        _boundFacts.Remove(f);
                        var each = MQuant.ForAll(name, f, range);
                        (each.Mentions(_bound) || range.Mentions(_bound) ? _boundFacts : _facts).Add(each);
                    }
                    foreach (var c in inner)
                    {
                        // (asked where the read it is of is made: that read is its trigger. With none, the solver takes
                        // an index's arithmetic for one (4 * k), which every such product in the proof matches)
                        var by = _askedBy.TryGetValue(c, out var read) && read.Mentions(its) && MayTrigger(read) ? new[] { read.CloseOver(name) } : null;
                        AddWellDefinedness(by == null ? MQuant.ForAll(name, c) : new MQuant(true, "int", null, c.CloseOver(name), by), wf, guard);
                    }
                    if (!range.Mentions(_bound))
                    {
                        Unfoldings(name, range, body);
                    }
                    return MQuant.Of(q, name, range, body, trigger);
                }
                case KFnCall fn:
                {
                    MExpr receiver = null;
                    if (fn.Receiver != null)
                    {
                        receiver = Spec(fn.Receiver, wf, guard);
                        if (!fn.ReceiverIsThis && !IsStruct(fn.Callee.ContainingType))
                        {
                            AddWellDefinedness(NotNull(receiver), wf, guard);
                        }
                    }
                    var args = fn.Args.Select(a => Spec(a, wf, guard)).ToArray();
                    return FunctionApp(fn, receiver, args, cond => AddWellDefinedness(cond, wf, guard), cond => InDomain(cond, guard));
                }
                default: throw new NotTranslated("in a specification: " + e.GetType().Name);
            }
        }

        private MExpr SpecUnder(MExpr g, KExpr x, List<MExpr> guard, List<MExpr> wf)
        {
            guard.Add(g);
            try
            {
                return Spec(x, wf, guard);
            }
            finally
            {
                guard.RemoveAt(guard.Count - 1);
            }
        }

        /// <summary>The read a condition makes well-defined (an element at an index), where it was asked by one.</summary>
        private readonly System.Runtime.CompilerServices.ConditionalWeakTable<MExpr, MExpr> _askedBy = new System.Runtime.CompilerServices.ConditionalWeakTable<MExpr, MExpr>();

        /// <summary>A read a trigger may be: of variables, sums and products.</summary>
        private static bool MayTrigger(MExpr read) => read.Subterms().All(x => x is MLit or MVar or MOp { Op: "old" or "sel" or "sat" or "+" or "-" or "*" });

        /// <summary>A condition of being well-defined, under the guards it is read under; <paramref name="by"/>: the read that asks it.</summary>
        private void AddWellDefinedness(MExpr cond, List<MExpr> wf, List<MExpr> guard, MExpr by = null)
        {
            var asked = guard.Count == 0 ? cond : Implies(And(guard), cond);
            if (by != null && !(asked is MLit))
            {
                _askedBy.AddOrUpdate(asked, by);
            }
            wf.Add(asked);
        }


        /// <summary>Where a function's domain is being read ("$domain" of its body): what it has found so far, each under its guards.</summary>
        private List<MExpr> _domain;

        /// <summary>The functions whose domains are being read (one that calls itself is in its domain where it gets there).</summary>
        private readonly HashSet<IMethodSymbol> _domainOf = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);

        private void InDomain(MExpr cond, List<MExpr> guard) => _domain?.Add(guard.Count == 0 ? cond : Implies(And(guard), cond));

        /// <summary>
        /// Where a function's axioms hold: its arguments are of its parameters' types, which is what its body is verified
        /// assuming of them at entry (as Dafny's axioms are guarded by $Is). An argument that isn't has some value, unknown.
        /// </summary>
        private List<MExpr> Domain(KProcedure p)
        {
            var m = p.Method;
            var all = new List<MExpr>();
            if (!_program.IsFunction(m) || p.IsPredicate)
            {
                return all;
            }
            if (!m.IsStatic && !m.ContainingType.IsValueType)
            {
                all.Add(NotNull(new MVar("this")));
            }
            else if (!m.IsStatic)
            {
                all.AddRange(MathTypes.NotNullParts(new MVar("this"), m.ContainingType));
            }
            foreach (var x in m.Parameters.Where(x => x.RefKind != RefKind.Out))
            {
                all.AddRange(MathTypes.OfParameter(new MVar(Local(x)), x));
            }
            all.AddRange(p.ValidParameters.Select(v => Spec(v, out _)));
            return all;
        }

        /// <summary>A function's application, its receiver and arguments made: what it needs, its precondition at them, and (a function that may throw) its domain.</summary>
        private MExpr FunctionApp(KFnCall fn, MExpr receiver, MExpr[] args, Action<MExpr> need, Action<MExpr> inDomain = null)
        {
            // (a constructor's object, handed over before it is built, is no object of its class yet: the function, whose
            // facts are of those, is of it where it is one, and else of none)
            if (_p.IsCtor && args.Append(receiver).Any(a => a != null && a.Mentions(This)))
            {
                var built = IsBuilt(UnderInvariant?.Invoke(fn.Callee) == true);
                if (!(built is MLit { Text: "true" }))
                {
                    need(built);
                    var self = new Dictionary<string, MExpr> { ["this"] = Ite(built, new MVar("this"), MLit.Null) };
                    receiver = receiver?.Substitute(self);
                    args = args.Select((a, k) => IsRef(fn.Callee.Parameters[k].Type) ? a.Substitute(self) : a).ToArray();
                }
            }
            // (well-defined where its precondition holds, at the arguments)
            var given = Given(fn.Callee, receiver, args);
            var saved = _facts.ToList();
            var sig = _program.Signature(fn.Callee);
            var defined = receiver == null || IsStruct(fn.Callee.ContainingType) ? new List<MExpr>() : new List<MExpr> { NotNull(receiver) };
            defined.AddRange(Domain(sig).Select(d => d.Substitute(given)));
            foreach (var r in sig.Requires)
            {
                var pre = Spec(r.Expr, out _).Substitute(given);
                defined.Add(pre);
                need(pre);
            }
            Founded(fn, receiver, args, need);
            // (and, of one that may throw, where it doesn't: a part of the domain of a function that reads it, too)
            if (sig.Partial && sig.FunctionBody != null && _domainOf.Add(fn.Callee))
            {
                try
                {
                    var domain = Spec(new KOp("$domain", sig.FunctionBody), out _).Substitute(given);
                    defined.Add(domain);
                    need(domain);
                    inDomain?.Invoke(domain);
                }
                finally
                {
                    _domainOf.Remove(fn.Callee);
                }
            }
            _facts.Clear();
            _facts.AddRange(saved);
            // (over a predicate: its value is of the instance's snapshot)
            if (_program.OverPredicate(fn.Callee) is (IMethodSymbol pred, int[] map))
            {
                return new MFnApp
                {
                    Callee = fn.Callee,
                    Function = FunctionName(fn.Callee),
                    Args = args,
                    Snap = Snap(pred, map, args),
                };
            }
            // (the fields it reads are the procedure's too: what's known of them, a reference field's object allocated, holds)
            foreach (var ff in _program.FunctionFieldSymbols(fn.Callee))
            {
                _p.AddField(ff);
            }
            var app = new MFnApp
            {
                Callee = fn.Callee,
                Function = FunctionName(fn.Callee),
                Fields = _program.FunctionFields(fn.Callee),
                Args = (receiver == null ? args : new[] { receiver }.Concat(args)).ToArray(),
            };
            ResultFacts(fn.Callee, app, defined);
            return app;
        }

        /// <summary>
        /// A data value that code made (kept in memory, or what a function gives where it is defined) is valid: its
        /// invariants were proved where it was built. (Not in what an invariant is made of, which is what is proved there.)
        /// </summary>
        private void Kept(MExpr v, ITypeSymbol type, MExpr where = null)
        {
            if (type == null || !HasInvariants(type) || UnderInvariant?.Invoke(_p.Method) == true)
            {
                return;
            }
            var def = DataTypes.Def(type);
            _p.AddDataType(def);
            foreach (var c in KernelTypes.Data.KnownCases(def))
            {
                _p.AddDataType(c);
            }
            _p.AddValid(def);
            var valid = OrElse(IsNull(v), new MOp(ValidName(type), v));
            (v.Mentions(_bound) ? _boundFacts : _facts).Add(where == null ? valid : Implies(where, valid));
        }

        private static readonly HashSet<string> This = new HashSet<string> { "this" };

        /// <summary>
        /// What a function's application lets one assume where it is defined: its value has its type, not null where
        /// that says so, as its call's result has in code. Not of a constructor's own object before it is built.
        /// </summary>
        private void ResultFacts(IMethodSymbol callee, MExpr app, List<MExpr> defined)
        {
            Kept(app, callee.ReturnType, And(defined));
            if (!IsNullable(callee.ReturnType) || !NotNullResult(callee))
            {
                return;
            }
            var fact = Implies(And(defined), NotNull(app));
            if (!(_p.IsCtor && app.Mentions(This)))
            {
                (app.Mentions(_bound) ? _boundFacts : _facts).Add(fact);
            }
            else if (_p.ThisEscapes && _inBody)
            {
                _facts.Add(Implies(new MVar(BuiltFlag), fact));
            }
        }
    }
}
