using System;
using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Code: run-time expressions as mathematics, their checks first (null, bounds, division, overflow, conversions).</summary>
    internal sealed partial class Checks
    {
        /// <summary>Code's checks, each under the guard (where the code is evaluated at all).</summary>
        private MExpr Guarded(MExpr guard, Func<MExpr> code)
        {
            var outer = _out;
            _out = new List<MStmt>();
            MExpr v;
            try
            {
                v = code();
            }
            finally
            {
                var inner = _out;
                _out = outer;
                foreach (var s in inner)
                {
                    Emit(s switch
                    {
                        MAssert a => MAssert.Of(Implication(guard, a.Cond), a.Check, notAssumedAfter: a.NotAssumedAfter),
                        MAssume { Always: true } a => a,
                        MAssume a => MAssume.Of(Implication(guard, a.Cond), a.Why),
                        _ => s,
                    });
                }
            }
            return v;
        }

        // ------------------------------------------------------------------ code

        /// <summary>An expression at run time as mathematics, its checks emitted first, in the order C# evaluates.</summary>
        private MExpr Code(KExpr e)
        {
            switch (e)
            {
                case null: return null;
                case KLit _: case KVar _: case KFnApp _: return MathTerms.Math(e);
                case KMapLambda lam:
                {
                    var name = Opened();
                    return MMapLambda.Of(name, lam.Type, Code(lam.BodyAt(name)));
                }
                case KOp { Op: "scat" } cat:
                {
                    var (l, r) = (Code(cat.Args[0]), Code(cat.Args[1]));
                    // (a concatenation too long for a string throws: the path ends. Not a [Pure] function's or a proof's, which
                    // is said to have a value of every argument)
                    if (!(_p.Ghost || _p.Contract.IsPure || _p.Contract.IsLemma))
                    {
                        Assume(Le(Plus(new MOp("sl", l), new MOp("sl", r)), MLit.Of(int.MaxValue)), Why.Path);
                    }
                    return new MOp("scat", l, r);
                }
                case KOp { Op: "streq" } eq:
                {
                    var (l, r) = (Code(eq.Args[0]), Code(eq.Args[1]));
                    Assume(Extensional(l, r), Why.Library);
                    return Eq(l, r);
                }
                // (a function's domain: a specification's, whatever reads it)
                case KOp { Op: "$domain" }:
                    return Spec(e, out _);
                // (what a part needs is asked where that part is the one read)
                case KOp { Op: "ite" } ite:
                {
                    var c = Code(ite.Args[0]);
                    return MOp.Ite(c, Guarded(c, () => Code(ite.Args[1])), Guarded(Not(c), () => Code(ite.Args[2])));
                }
                case KOp op: return new MOp(op.Op, op.Args.Select(Code).ToArray());
                case KIfc ic:
                {
                    var x = Code(ic.Of);
                    var i = ic.Index == null ? null : Code(ic.Index);
                    Assert(NotNull(x), NullAt(ic.At, ic.OfAt, $"'{ic.OfAt}' might be null in '{ic.At}'"));
                    MExpr count = MathTypes.IfcRead(x, null, ic.Element);
                    if (ic.Fresh)
                    {
                        var c = Fresh("int");
                        Assume(Le(MLit.Zero, c), Why.Library);
                        count = c;
                    }
                    if (i == null)
                    {
                        return count;
                    }
                    Assert(AndAlso(Le(MLit.Zero, i), Lt(i, count)), At("CSV1003", ic.At, $"index in '{ic.At}' might be out of range"));
                    var item = ic.Fresh ? Fresh(TypeOf(ic.Element)) : MathTypes.IfcRead(x, i, ic.Element);
                    // (an element of a non-nullable reference type isn't null, as C#'s nullable analysis has it)
                    if (MathTypes.SaysHeld(ic.Element))
                    {
                        Assume(MathTypes.Held(item, ic.Element), Why.Stored);
                    }
                    return item;
                }
                case KMultiset ms:
                {
                    var a = Code(ms.Array);
                    var n = Code(ms.Count);
                    Assert(NotNull(a), At("CSV1013", ms.At, $"'{ms.At}' might dereference null"));
                    Assert(AndAlso(Le(MLit.Zero, n), Le(n, Length(a))), At("CSV1003", ms.At, $"'{ms.At}' might not be within the array"));
                    MExpr fuel = new MOp("$LS", new MLit("$LZ"));
                    return new MOp("$bag", fuel, MathTypes.FromRow(Sel(Elements(ms.ArrayType), a), ((IArrayTypeSymbol)ms.ArrayType).ElementType), n);
                }
                case KElem { String: true } sc: return StringChar(sc, Code(sc.Array), Code(sc.Index));
                case KElem el:
                {
                    var a = Code(el.Array);
                    var i = Code(el.Index);
                    return Elem(el, a, i, el.Alongside);
                }
                case KDataField df:
                {
                    var v = Code(df.Value);
                    if (!df.Struct)
                    {
                        Assert(NotNull(v), NullAt(df.At, df.ValueAt, $"'{df.ValueAt}' might be null in '{df.At}'"));
                    }
                    return new MOp(df.Function, v);
                }
                // (a throw expression is a specification's, where its guards say when: code's throws are its flow graph's)
                case KCast { Domain: true } thrown:
                    throw new NotTranslated($"'{thrown.At}' where code evaluates it as a value");
                case KCast cast:
                {
                    // (in code, a failing cast throws, which ends the path; a proof must show it doesn't)
                    var v = Code(cast.Value);
                    var test = Code(cast.Test);
                    if (_p.Ghost || _p.Contract.IsPure || _p.Contract.IsLemma)
                    {
                        Assert(test, At("CSV1011", cast.At, $"cast '{cast.At}' might fail"));
                    }
                    else
                    {
                        Assume(test, Why.Path);
                    }
                    return v;
                }
                case KLen len: return Len(len, Code(len.Array));
                case KQuant q when q.Range is KOp { Op: "&&" }:
                {
                    // its bounds evaluated, then its body's checks, each for every value in its range (and under the guards in it)
                    var name = Opened();
                    var opened = q.OpenedAt(name);
                    var range = (KOp)opened.range;
                    var lo = Code(((KOp)range.Args[0]).Args[0]);
                    var hi = Code(((KOp)range.Args[1]).Args[1]);
                    var v = new MVar(name);
                    var mathRange = AndAlso(Le(lo, v), Lt(v, hi));
                    var outer = _out;
                    _out = new List<MStmt>();
                    MExpr body;
                    _inQuantifier++;
                    try
                    {
                        body = CWalk(opened.body, mathRange);
                    }
                    finally
                    {
                        _inQuantifier--;
                        var inner = _out;
                        _out = outer;
                        foreach (var s in inner)
                        {
                            Emit(s switch
                            {
                                MAssert a => MAssert.Of(MQuant.ForAll(name, a.Cond), a.Check, notAssumedAfter: a.NotAssumedAfter),
                                MAssume { Always: true } a when !a.Cond.Mentions(new HashSet<string> { name }) => a,
                                MAssume a => MAssume.Of(MQuant.ForAll(name, a.Cond), a.Why),
                                _ => throw new NotTranslated("a quantifier whose body changes state"),
                            });
                        }
                    }
                    return MQuant.Of(q, name, mathRange, body);
                }
                case KFnCall fc when !fc.Stub:
                {
                    // a function's application in code (in a quantifier, a function's body): its precondition checked there
                    // (CSV1001), its value the function's
                    var receiver = fc.Receiver == null ? null : Code(fc.Receiver);
                    var args = fc.Args.Select(Code).ToArray();
                    var wf = new List<MExpr>();
                    if (receiver != null && !fc.ReceiverIsThis && !IsStruct(fc.Callee.ContainingType))
                    {
                        wf.Add(NotNull(receiver));
                    }
                    var app = FunctionApp(fc, receiver, args, wf.Add);
                    _facts.Clear();
                    foreach (var w in wf)
                    {
                        Assert(w, w.Subterms().Any(_founded.Contains)
                            ? NotFounded(fc.At)
                            : At("CSV1001", fc.At, $"precondition of '{fc.Callee.Name}' might not hold in '{fc.At}'"));
                    }
                    return app;
                }
                case KFnCall { Stub: true } st:
                {
                    // a library member's call: its receiver not null, its precondition holding (CSV1001); its value the function's
                    MExpr receiver = null;
                    if (st.Receiver != null)
                    {
                        receiver = Code(st.Receiver);
                        if (!st.Callee.ContainingType.IsValueType)
                        {
                            Assert(NotNull(receiver), NullAt(st.At, st.ReceiverAt, $"'{st.ReceiverAt}' might be null in '{st.At}'"));
                        }
                    }
                    var args = st.Args.Select(Code).ToArray();
                    var given = StubGiven(st.Callee, receiver, args);
                    foreach (var r in _program.Signature(st.Callee).Requires)
                    {
                        var pre = Spec(r.Expr, out _).Substitute(given);
                        _facts.Clear();
                        Assert(pre, At("CSV1001", st.At, $"'{st.At}' might throw: its precondition {(r.Guard == null ? $"'{r.At}'" : $"({r.Guard})")} might not hold"));
                    }
                    // (one the program's own members may answer, this among them)
                    Founded(st, receiver, args, w =>
                    {
                        _facts.Clear();
                        Assert(w, NotFounded(st.At));
                    });
                    _p.AddStub(st.Callee);
                    return StubApp(st, receiver, args);
                }
                case KArith ar: return Arith(ar, Code(ar.Left), Code(ar.Right));
                case KConv cv: return Convert(cv, Code(cv.Value));
                case KField fd: return Field(fd, fd.Instance == null ? null : Code(fd.Instance));
                default: throw new NotTranslated("in code: " + e.GetType().Name);
            }
        }

        /// <summary>A string's character s[i]: s not null, i within it.</summary>
        private MExpr StringChar(KElem sc, MExpr s, MExpr i)
        {
            Assert(NotNull(s), NullAt(sc.At, sc.ArrayAt, $"'{sc.ArrayAt}' might be null in '{sc.At}'"));
            Assert(AndAlso(Le(MLit.Zero, i), Lt(i, new MOp("slen", s))), At("CSV1003", sc.At, $"index in '{sc.At}' might be out of range"));
            return new MOp("sat", s, i);
        }

        /// <summary>An array's element a[i]: a not null, i within it (where it's checked); alongside other code, a cell held.</summary>
        private MExpr Elem(KElem el, MExpr a, MExpr i, KExpr alongside)
        {
            if (el.Unchecked)
            {
                if (!el.NoNull)
                {
                    Assert(NotNull(a), NullAt(el.At, el.ArrayAt, $"'{el.ArrayAt}' might be null in '{el.At}'"));
                }
            }
            else
            {
                InBounds(a, i, el.At, el.ArrayAt);
            }
            // (alongside other code, under cell permissions: read only what it holds)
            if (alongside != null && _p.UsesCells)
            {
                Assert(Implication(Code(alongside), Gt(Cell(a, i), MLit.NoPermission)),
                    At("CSV1016", el.At, $"'{el.At}' reads a cell this code has no Spec.Acc or Spec.AccRead for, and it runs alongside other code that could be writing it"));
            }
            var ev = MathTypes.FromItem(Sel(Elements(el.ArrayType), a, i), ((IArrayTypeSymbol)el.ArrayType).ElementType);
            // (an allocated array's element is an allocated object, as a field's value is; of its class's invariant)
            if (IsRefArray(el.ArrayType))
            {
                if (MathTypes.OfElementKind(ev, ((IArrayTypeSymbol)el.ArrayType).ElementType) is MExpr kind)
                {
                    Assume(kind, Why.Typed);
                }
                Assume(Allocated(a, ev), Why.Stored);
                ObjectInvariant(ev, ((IArrayTypeSymbol)el.ArrayType).ElementType);
            }
            return ev;
        }

        /// <summary>An array's or a string's length: not null.</summary>
        private MExpr Len(KLen len, MExpr a)
        {
            Assert(NotNull(a), NullAt(len.At, len.ArrayAt, $"'{len.ArrayAt}' might be null in '{len.At}'"));
            return new MOp(len.String ? "slen" : "len", a);
        }

        /// <summary>A field's value: of o (null for a static field), not null where it's read; what its type says of it.</summary>
        private MExpr Field(KField fd, MExpr o)
        {
            if (fd.Instance == null)
            {
                var sv = Sel(FieldMap(fd.Field), MLit.Null);
                if (ReadNonNull(fd.Field))
                {
                    Assume(MathTypes.NoNulls(sv, FieldType(fd.Field)), Why.Stored);
                }
                return sv;
            }
            if (!fd.OnThis && !fd.NoNull)
            {
                Assert(NotNull(o), NullAt(fd.At, fd.InstanceAt, $"'{fd.InstanceAt}' might be null in '{fd.At}'"));
            }
            // (a function with Spec.Reads reads only objects in it, as of entry: CSV1017)
            if (_p.ReadsFrame != null && !fd.Field.IsStatic)
            {
                Assert(Sel("r$entry", o), At("CSV1017", fd.At, $"'{fd.At}' reads an object that is not in Spec.Reads"));
            }
            // (a query of an [Owned] class reads only its own tree)
            else if (_p.TreeReads && !fd.Field.IsStatic)
            {
                Assert(Eq(Sel("$root", o), Sel("$root", new MVar("this"))), At("CSV1017", fd.At, $"'{fd.At}' reads an object that is not in Spec.Reads"));
            }
            // (in a predicate's body: read only what a Spec.Acc to its left holds, so it can't change while folded)
            if (_p.IsPredicate)
            {
                Assert(CanWrite(o, fd.Field), At("CSV1016", fd.At, $"'{fd.At}' reads an object this predicate has no Spec.Acc for (to its left): its value could change while the predicate is folded"));
            }
            var v = Sel(FieldMap(fd.Field), o);
            // (a non-nullable field of a built object: not this one's, while its constructor builds it. True in every
            // state, as the type says: not under a quantifier's range, whose variable it doesn't mention, where the
            // solver would have no term to instantiate it with)
            if (ReadNonNull(fd.Field) && !(_p.IsCtor && fd.OnThis))
            {
                Emit(MAssume.Of(Implies(NotNull(o), MathTypes.NoNulls(v, FieldType(fd.Field))), Why.Stored, always: true));
            }
            else if (ReadNonNull(fd.Field))
            {
                AssumeBuilt(fd.Field);
            }
            // (a readonly array only its initializer sets: of the initializer's length, in a built object)
            if (InitializedLength(fd.Field) is int length && !(_p.IsCtor && fd.OnThis))
            {
                Emit(MAssume.Of(Implies(NotNull(o), AndAlso(NotNull(v), Eq(Length(v), MLit.Of(length)))), Why.Stored, always: true));
            }
            // (a field of an allocated object refers to an allocated object)
            if (IsRef(FieldType(fd.Field)))
            {
                Emit(MAssume.Of(Allocated(o, v), Why.Stored, always: true));
            }
            if (BuiltBefore(fd.Field, o, v) is MExpr before)
            {
                Emit(MAssume.Of(before, Why.Invariant));
            }
            ObjectInvariant(v, FieldType(fd.Field));
            return v;
        }

        private void InBounds(MExpr a, MExpr i, SyntaxNode at, SyntaxNode arrayAt)
        {
            Assert(NotNull(a), NullAt(at, arrayAt, $"'{arrayAt}' might be null in '{at}'"));
            Assert(AndAlso(Le(MLit.Zero, i), Lt(i, Length(a))), At("CSV1003", at, $"index in '{at}' might be out of range"));
        }

        /// <summary>
        /// Integer arithmetic at run time: division by zero is an obligation; overflow is one in the default context,
        /// ends the path in a checked one (it throws), as MinValue / -1 does anywhere, and wraps around in an
        /// unchecked one (two's complement); ghost code's is mathematics.
        /// </summary>
        private MExpr Arith(KArith ar, MExpr l, MExpr r)
        {
            if (ar.Op == "/" || ar.Op == "%")
            {
                Assert(Ne(r, MLit.Zero), At("CSV1009", ar.At, $"division by zero in '{ar.At}'"));
                if (IsDecimal(ar.Type))
                {
                    return DecimalQuotient(ar.Op, l, r);
                }
                if (ar.ThrowsTo != null)
                {
                    Emit(new MFork
                    {
                        Overflow = Not(AndAlso(Eq(l, MathTypes.Number(Range(ar.Type).lo)), Eq(r, MLit.MinusOne))),
                        Target = ar.ThrowsTo,
                    });
                }
                // (MinValue / -1 throws in .NET, checked or not: a [Pure] member or lemma may not throw, so it's reported there)
                var minOverMinus1 = Not(AndAlso(Eq(l, MathTypes.Number(Range(ar.Type).lo)), Eq(r, MLit.MinusOne)));
                if (_program.CheckOverflow && (_p.Contract.IsPure || _p.Contract.IsLemma) && ar.Mode != KMode.Math)
                {
                    Assert(minOverMinus1, At("CSV1010", ar.At, $"arithmetic '{ar.At}' might overflow {ar.Type.Name}"));
                }
                else
                {
                    Assume(minOverMinus1, Why.Path);
                }
                return new MOp(ar.Op == "/" ? "div" : "rem", l, r);
            }
            var value = new MOp(ar.Op, l, r);
            return Fit(value, ar.Type, ar.Mode, ar.ThrowsTo, ar.At, $"arithmetic '{ar.At}' might overflow {ar.Type.Name}");
        }

        /// <summary>l / r of decimals, $dq of the exact quotient (in units, l * 10^28 / r); l % r, exact.</summary>
        internal static MExpr DecimalQuotient(string op, MExpr l, MExpr r) =>
            op == "/" ? new MOp("$dq", Times(l, MathTypes.Number(Lowering.DecimalOne)), r) : new MOp("rem", l, r);

        /// <summary>An explicit conversion between integer types: as arithmetic where it narrows; a widening one is the value.</summary>
        private MExpr Convert(KConv cv, MExpr value)
        {
            if (Lowering.Widens(cv.From, cv.To))
            {
                return value;
            }
            return Fit(value, cv.To, cv.Mode, cv.ThrowsTo, cv.At, $"conversion '{cv.At}' might overflow {cv.To.Name}");
        }

        private MExpr Fit(MExpr value, ITypeSymbol type, KMode mode, string throwsTo, SyntaxNode at, string message)
        {
            // (checked: out of range, it throws an OverflowException, which the handlers may catch)
            if (throwsTo != null && mode == KMode.Checked)
            {
                Emit(new MFork
                {
                    Overflow = MathTypes.InRange(value, type),
                    Target = throwsTo,
                });
            }
            switch (mode)
            {
                case KMode.Unchecked: return MathTypes.Wrap(value, type);
                case KMode.Math: return value;
                case KMode.Default when _program.CheckOverflow:
                // (checked, in a [Pure] member or a lemma: it may not throw, so the overflow is reported)
                case KMode.Checked when _program.CheckOverflow && (_p.Contract.IsPure || _p.Contract.IsLemma):
                    Assert(MathTypes.InRange(value, type), At("CSV1010", at, message));
                    return value;
                default:
                    Assume(MathTypes.InRange(value, type), Why.Path);
                    return value;
            }
        }
    }
}
