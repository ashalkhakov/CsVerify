// Written for this repository, to show the visitor pattern verified as it is usually written: double dispatch through
// Accept, the meaning of a tree a [Pure] member of its nodes, and each visitor proved by itself, from what the
// interfaces promise. Nothing is added to the program for the proof but its contracts.
using CsVerify;

namespace VisitorsSample
{
    /// <summary>An arithmetic expression. Its value is what every rewriting must keep; the arithmetic wraps around.</summary>
    public abstract class Expr
    {
        [Pure] public abstract int Value();
        public abstract Expr Accept(IRewriter rewriter);
    }

    /// <summary>A visitor that gives a new expression for each it visits.</summary>
    public interface IRewriter
    {
        Expr VisitNum(Num e);
        Expr VisitNeg(Neg e);
        Expr VisitAdd(Add e);
        Expr VisitMul(Mul e);
    }

    /// <summary>
    /// Accept gives an expression of the same value. It has no Spec.Modifies, so it changes nothing there was: that is
    /// why a value known before a visit is known after it.
    /// </summary>
    [ContractClassFor(typeof(Expr))]
    internal abstract class ExprContract : Expr
    {
        public override Expr Accept(IRewriter rewriter)
        {
            Spec.Ensures<Expr>(r => r.Value() == Value());
            return this;
        }
    }

    /// <summary>What a rewriter promises: the same value, and to change nothing.</summary>
    [ContractClassFor(typeof(IRewriter))]
    internal abstract class RewriterContract : IRewriter
    {
        public Expr VisitNum(Num e) { Spec.Ensures<Expr>(r => r.Value() == e.Value()); return e; }
        public Expr VisitNeg(Neg e) { Spec.Ensures<Expr>(r => r.Value() == e.Value()); return e; }
        public Expr VisitAdd(Add e) { Spec.Ensures<Expr>(r => r.Value() == e.Value()); return e; }
        public Expr VisitMul(Mul e) { Spec.Ensures<Expr>(r => r.Value() == e.Value()); return e; }
    }

    public sealed class Num : Expr
    {
        public readonly int N;
        public Num(int n) { Spec.Ensures(N == n); N = n; }
        [Pure] public override int Value() => N;
        public override Expr Accept(IRewriter rewriter) => rewriter.VisitNum(this);
    }

    public sealed class Neg : Expr
    {
        public readonly Expr Of;
        public Neg(Expr of) { Spec.Ensures(Of == of); Of = of; }
        [Pure] public override int Value() => unchecked(-Of.Value());
        public override Expr Accept(IRewriter rewriter) => rewriter.VisitNeg(this);
    }

    public sealed class Add : Expr
    {
        public readonly Expr Left, Right;
        public Add(Expr left, Expr right) { Spec.Ensures(Left == left && Right == right); Left = left; Right = right; }
        [Pure] public override int Value() => unchecked(Left.Value() + Right.Value());
        public override Expr Accept(IRewriter rewriter) => rewriter.VisitAdd(this);
    }

    public sealed class Mul : Expr
    {
        public readonly Expr Left, Right;
        public Mul(Expr left, Expr right) { Spec.Ensures(Left == left && Right == right); Left = left; Right = right; }
        [Pure] public override int Value() => unchecked(Left.Value() * Right.Value());
        public override Expr Accept(IRewriter rewriter) => rewriter.VisitMul(this);
    }

    /// <summary>Computes what is constant.</summary>
    public sealed class FoldConstants : IRewriter
    {
        public Expr VisitNum(Num e) => e;

        public Expr VisitNeg(Neg e)
        {
            var of = e.Of.Accept(this);
            return of is Num n ? new Num(unchecked(-n.N)) : new Neg(of);
        }

        public Expr VisitAdd(Add e)
        {
            var left = e.Left.Accept(this);
            var right = e.Right.Accept(this);
            return left is Num l && right is Num r ? new Num(unchecked(l.N + r.N)) : new Add(left, right);
        }

        public Expr VisitMul(Mul e)
        {
            var left = e.Left.Accept(this);
            var right = e.Right.Accept(this);
            return left is Num l && right is Num r ? new Num(unchecked(l.N * r.N)) : new Mul(left, right);
        }
    }

    /// <summary>Drops what makes no difference: x + 0, 0 + x, x * 1, 1 * x and --x.</summary>
    public sealed class DropIdentities : IRewriter
    {
        public Expr VisitNum(Num e) => e;

        public Expr VisitNeg(Neg e)
        {
            var of = e.Of.Accept(this);
            return of is Neg twice ? twice.Of : new Neg(of);
        }

        public Expr VisitAdd(Add e)
        {
            var left = e.Left.Accept(this);
            var right = e.Right.Accept(this);
            if (left is Num l && l.N == 0) return right;
            if (right is Num r && r.N == 0) return left;
            return new Add(left, right);
        }

        public Expr VisitMul(Mul e)
        {
            var left = e.Left.Accept(this);
            var right = e.Right.Accept(this);
            if (left is Num l && l.N == 1) return right;
            if (right is Num r && r.N == 1) return left;
            return new Mul(left, right);
        }
    }

    public static class Optimizer
    {
        /// <summary>Two passes, whoever wrote them: the value is kept, as each of them promises.</summary>
        public static Expr Run(Expr e, IRewriter first, IRewriter second)
        {
            Spec.Modifies(ObjSet.Empty); // so what its caller knows of other expressions, it still does
            Spec.Ensures<Expr>(r => r.Value() == e.Value());
            return e.Accept(first).Accept(second);
        }

        /// <summary>One pass over and over, while it is worth it: the number of times is of no interest to the proof.</summary>
        public static Expr Repeat(Expr e, IRewriter pass, int times)
        {
            Spec.Modifies(ObjSet.Empty);
            Spec.Ensures<Expr>(r => r.Value() == e.Value());
            var result = e;
            for (int i = 0; i < times; i++)
            {
                Spec.Invariant(result.Value() == e.Value());
                result = result.Accept(pass);
            }
            return result;
        }

        public static int Example()
        {
            Spec.Ensures<int>(r => r == 7);
            // (3 + 4) + 0
            Expr e = new Add(new Add(new Num(3), new Num(4)), new Num(0));
            return Run(e, new DropIdentities(), new FoldConstants()).Value();
        }
    }
}
