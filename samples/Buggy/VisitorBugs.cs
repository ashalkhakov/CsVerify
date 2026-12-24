using CsVerify;

namespace Samples.Buggy
{
    public abstract class Term
    {
        [Pure] public abstract int Value();
        public abstract Term Accept(ITermRewriter rewriter);
    }

    public interface ITermRewriter
    {
        Term VisitConst(Const t);
        Term VisitTimes(Times t);
    }

    [ContractClassFor(typeof(Term))]
    internal abstract class TermContract : Term
    {
        public override Term Accept(ITermRewriter rewriter) { Spec.Ensures<Term>(r => r.Value() == Value()); return this; }
    }

    [ContractClassFor(typeof(ITermRewriter))]
    internal abstract class TermRewriterContract : ITermRewriter
    {
        public Term VisitConst(Const t) { Spec.Ensures<Term>(r => r.Value() == t.Value()); return t; }
        public Term VisitTimes(Times t) { Spec.Ensures<Term>(r => r.Value() == t.Value()); return t; }
    }

    public sealed class Const : Term
    {
        public readonly int N;
        public Const(int n) { Spec.Ensures(N == n); N = n; }
        [Pure] public override int Value() => N;
        public override Term Accept(ITermRewriter rewriter) => rewriter.VisitConst(this);
    }

    public sealed class Times : Term
    {
        public readonly Term Left, Right;
        public Times(Term left, Term right) { Spec.Ensures(Left == left && Right == right); Left = left; Right = right; }
        [Pure] public override int Value() => unchecked(Left.Value() * Right.Value());
        public override Term Accept(ITermRewriter rewriter) => rewriter.VisitTimes(this);
    }

    // BUG: 0 * x is 0, not x (CSV1002)
    public sealed class DropZeros : ITermRewriter
    {
        public Term VisitConst(Const t) => t;

        public Term VisitTimes(Times t)
        {
            var left = t.Left.Accept(this);
            var right = t.Right.Accept(this);
            if (left is Const c && c.N == 0) return right;
            return new Times(left, right);
        }
    }

    // BUG: a visitor that keeps count, where its interface promises that a visit changes nothing (CSV1017)
    public sealed class CountConstants : ITermRewriter
    {
        public int Count;

        public Term VisitConst(Const t) { Count = unchecked(Count + 1); return t; }
        public Term VisitTimes(Times t) => t;
    }

    // BUG: the meaning of a link is that of the next one, and nothing says that the links end: a ring has none (CSV1011)
    public sealed class ChainNode : Term
    {
        public Term? Next;
        [Pure] public override int Value() => Next == null ? 0 : unchecked(Next.Value() + 1);
        public override Term Accept(ITermRewriter rewriter) => this;
    }
}
