using System;
using System.Linq;
using Microsoft.CodeAnalysis;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Predicates: a predicate body's own check (self-framing, well-definedness).</summary>
    internal sealed partial class Checks
    {
        /// <summary>
        /// A predicate's own check: its body read left to right, as code (its arithmetic and reads checked, each under
        /// the conditions before it), each read of a field needing a Spec.Acc to its left (CSV1016).
        /// </summary>
        private void RunPredicate()
        {
            // (its one block, b0, empty: what the check makes is all of it)
            _m.Blocks = _p.Blocks.Select(b => MBlock.Of(b.Label, b.Ordinal, jump: b.Jump)).ToList();
            _out = _m.Blocks[0].Stmts;
            Emit(MAssign.Of("perm", new MLit("(lambda o: Ref :: false)")));
            _p.UsesCells = _program.UsesPermissions;
            _p.UsesFields = _program.UsesFieldPermissions;
            if (_p.UsesFields)
            {
                Emit(MAssign.Of("fperm", new MLit("(lambda y$: Ref :: (lambda k$: int :: false))")));
            }
            if (_p.UsesCells)
            {
                Emit(MAssign.Of("cells", new MLit("(lambda x$: Ref :: (lambda i$: int :: 0.0))")));
            }
            CWalk(_p.FunctionBody, MLit.True);
            _m.Obligations = _m.Blocks[0].Stmts.Count(s => s is MAssert a && a.Check != null);
        }

        private MExpr CWalk(KExpr e, MExpr guard)
        {
            switch (e)
            {
                case KOp { Op: "&&" } and:
                {
                    var l = CWalk(and.Args[0], guard);
                    var r = CWalk(and.Args[1], Conj(guard, l));
                    return Conj(l, r);
                }
                case KOp { Op: "||" } or:
                {
                    var l = CWalk(or.Args[0], guard);
                    var r = CWalk(or.Args[1], Conj(guard, Not(l)));
                    return OrElse(l, r);
                }
                case KOp { Op: "ite" } ite:
                {
                    var c = CWalk(ite.Args[0], guard);
                    var t = CWalk(ite.Args[1], Conj(guard, c));
                    var f = CWalk(ite.Args[2], Conj(guard, Not(c)));
                    return Ite(c, t, f);
                }
                case KAcc acc:
                {
                    var o = CWalk(acc.Obj, guard);
                    // (no permission to null is ever held)
                    Assume(Implication(guard, NotNull(o)), Why.Linear);
                    SetPerm(o, OrElse(Held(o), guard));
                    return MLit.True;
                }
                case KInst inst:
                    foreach (var a in inst.Args)
                    {
                        CWalk(a, guard);
                    }
                    return MLit.True;
                case KFieldAcc fa:
                {
                    var o = CWalk(fa.Obj, guard);
                    Assume(Implication(guard, NotNull(o)), Why.Linear);
                    if (_p.UsesFields)
                    {
                        SetField(o, fa.Field, OrElse(FieldHeld(o, fa.Field), guard));
                    }
                    return MLit.True;
                }
                case KCells cl:
                {
                    var c = new MCells
                    {
                        Arr = CWalk(cl.Arr, guard),
                        Lo = CWalk(cl.Lo, guard),
                        Hi = CWalk(cl.Hi, guard),
                        Read = cl.Read,
                        At = cl.At,
                    };
                    if (cl.Read)
                    {
                        Assert(MLit.False, At("CSV1016", cl.At, "a predicate holds whole permissions: Spec.AccRead is for contracts"));
                    }
                    if (_p.UsesCells)
                    {
                        ChangeCells(guard, c, "+");
                    }
                    return MLit.True;
                }
                // (a collection's element, of its model, xs[i] in a quantifier that code evaluates: the collection not
                // null, the index within it or the key in it, as its indexer needs; an element of a non-nullable
                // reference type isn't null, as where code reads one)
                case KElem { Model: string model } le:
                {
                    var a = CWalk(le.Array, guard);
                    var i = CWalk(le.Index, guard);
                    return Guarded(guard, () =>
                    {
                        var within = le.Domain != null ? Sel(le.Domain, a, i) : AndAlso(Le(MLit.Zero, i), Lt(i, Sel(KernelTypes.SizeMap, a)));
                        Assert(NotNull(a), NullAt(le.At, le.ArrayAt, $"'{le.ArrayAt}' might be null in '{le.At}'"));
                        Assert(within,
                            le.Domain != null ? At("CSV1001", le.At, $"'{le.At}' might throw: its key might not be in '{le.ArrayAt}'") : At("CSV1003", le.At, $"index in '{le.At}' might be out of range"));
                        var item = Sel(model, a, i);
                        if (le.ItemType != null && KernelTypes.IsNullable(le.ItemType) && KernelTypes.NotNullable(le.ItemType))
                        {
                            // (of the element itself, whatever the conditions it is read under: a fact of each index)
                            Emit(MAssume.Of(Implies(AndAlso(NotNull(a), within), NotNull(item)), Why.Nullable, always: true));
                        }
                        return item;
                    });
                }
                case KElem el:
                {
                    var a = CWalk(el.Array, guard);
                    var i = CWalk(el.Index, guard);
                    var v = Guarded(guard, () => el.String ? StringChar(el, a, i) : Elem(el, a, i, alongside: null));
                    if (_p.UsesCells && !el.String)
                    {
                        Assert(Implication(guard, Gt(Cell(a, i), MLit.NoPermission)), At("CSV1016", el.At, $"'{el.At}' reads a cell this predicate has no Spec.Acc for (to its left): its value could change while the predicate is folded"));
                    }
                    return v;
                }
                case KOp op:
                    return new MOp(op.Op, op.Args.Select(a => CWalk(a, guard)).ToArray());
                case KLit _: case KVar _: return MathTerms.Math(e);
                case KMapLambda lam:
                {
                    var name = Opened();
                    return MMapLambda.Of(name, lam.Type, CWalk(lam.BodyAt(name), guard));
                }
                case KField fd: return Guarded(guard, () => Field(fd, fd.Instance == null ? null : CWalk(fd.Instance, guard)));
                case KQuant q: return Guarded(guard, () => Code(q));
                case KFnCall fn: return Guarded(guard, () => Code(fn));
                case KLen len: return Guarded(guard, () => Len(len, CWalk(len.Array, guard)));
                // (a predicate's body sees no exceptions: its arithmetic throws nowhere)
                case KArith ar: return Guarded(guard, () => Arith(ar, CWalk(ar.Left, guard), CWalk(ar.Right, guard)));
                default: throw new NotTranslated("in a predicate's body: " + e.GetType().Name);
            }
        }
    }
}
