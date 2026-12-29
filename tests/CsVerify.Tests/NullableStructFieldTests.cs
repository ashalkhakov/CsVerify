using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>A field of a nullable struct that holds a non-nullable reference may be null: only a value it has holds one.</summary>
    public class NullableStructFieldTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
using System; using System.Linq;
public readonly record struct Cash(decimal Amount, string Unit);
public sealed class A
{
    public Cash? C { get; private set; }
    public Cash D { get; private set; }
    static Cash? S;
    static Cash? Always = new Cash(1m, ""x"");
    A(Cash? c, Cash d) { Spec.Ensures(C == c); C = c; D = d; }

    static void GoodNull(Cash d) { var a = new A(null, d); Spec.Assert(a.C == null); }
    void GoodSet(Cash c) { Spec.Ensures(C == c); C = c; }
    void GoodClear() { Spec.Ensures(C == null); C = null; }
    int GoodUnit() { Spec.Ensures<int>(r => C == null || r == C.Value.Unit.Length); return C == null ? 0 : C.Value.Unit.Length; }
    void GoodHeld() { Spec.Ensures(D.Unit != null); }

    static void BadMade(Cash d) { var a = new A(null, d); Spec.Assert(false); }
    void BadSet(Cash c) { Spec.Ensures(C == c); C = null; }
    void BadClear() { Spec.Ensures(false); Spec.Ensures(C == null); C = null; }
    static A BadReturned(decimal u, Cash d) { Spec.Ensures<A>(r => u > 0m && r.C == null); return new A(null, d); }
    static void BadStatic(Cash c) { Spec.Ensures(S == c); S = null; }
    static void BadStaticMade(Cash c) { Spec.Ensures(Always == c); Always = null; }
    static void BadAny(A[] xs) { Spec.Requires(xs.Length > 0 && Spec.Forall(0, xs.Length, i => xs[i].C == null)); Spec.Assert(false); }
    void BadHasOne() { Spec.Ensures(C != null); }
}
public sealed class B
{
    public Cash? C; public string N;
    public B() { N = ""n""; C = null; Look(this); }
    static void Look(B b) { }
}
"));

        [Theory]
        [InlineData("A.GoodNull")]
        [InlineData("A.GoodSet")]
        [InlineData("A.GoodClear")]
        [InlineData("A.GoodUnit")]
        [InlineData("A.GoodHeld")]
        [InlineData("B..ctor")]
        public void ItMayBeNull(string method) => Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));

        [Theory]
        [InlineData("A.BadMade")]
        [InlineData("A.BadSet")]
        [InlineData("A.BadClear")]
        [InlineData("A.BadReturned")]
        [InlineData("A.BadStatic")]
        [InlineData("A.BadStaticMade")]
        [InlineData("A.BadAny")]
        [InlineData("A.BadHasOne")]
        public void ANullIsNoContradiction(string method) => Assert.NotEmpty(Run.Value.Errors(method));
    }
}
