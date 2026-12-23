using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// What a function's axioms say is so: only where it is defined, and not in the proof of what they say. Each program here
    /// was once verified, or its like was.
    /// </summary>
    public class FunctionAxiomTests
    {
        private const string Row = @"
[Owned] public sealed class Row { public int[] A; public Row(int[] a) { Spec.Ensures(A == a); A = a; } }
public static class W {
[Predicate] public static bool Full(Row r) => r != null && Spec.Acc(r) && r.A != null && Spec.Acc(r.A) && Spec.Forall(0, r.A.Length, i => r.A[i] >= 5);
[Pure] public static int Count(Row r) { Spec.Requires(Full(r)); Spec.Ensures((int n) => n >= 0); Spec.Unfold(Full(r)); return r.A.Length; }
[Pure] public static int At(Row r, int i) { Spec.Requires(Full(r) && 0 <= i && i < Count(r)); Spec.Ensures((int v) => v >= 5); Spec.Unfold(Full(r)); return r.A[i]; }
[Pure] public static int Big(Row r, int i) { Spec.Requires(Full(r) && 0 <= i && i < Count(r) && i < 9); Spec.Unfold(Full(r)); return i * 100000000; }
";

        private static string[] Of(string code, string method) => Harness.Verify(code + "}").Errors(method);

        [Theory]
        [InlineData("static void M(Row r, int i) { Spec.Requires(Full(r)); if (i < 0) { Spec.Assert(!(i >= 0 && At(r, i) == 3)); Spec.Assert(false); } }")]
        [InlineData("static void M(Row r, int i) { Spec.Requires(Full(r)); if (i > 1000) { Spec.Assert(!(i < 9 && 0 <= i && i < Count(r) && Big(r, i) == 3)); Spec.Assert(false); } }")]
        [InlineData("static void M(Row r) { Spec.Requires(Full(r) && Count(r) > 0); Spec.Unfold(Full(r)); r.A[0] = 1; Spec.Assert(false); }")]
        public void OverAPredicate_WhereItsPreconditionHolds(string method) => Assert.Equal(new[] { "CSV1004" }, Of(Row + method, "M"));

        [Fact]
        public void OverAPredicate_ItsPostconditionsAreKnownInALoop() =>
            Assert.Empty(Of(Row + @"static void M(Row r) { Spec.Requires(Full(r) && Count(r) == 4); Spec.Ensures(Full(r) && Count(r) == 4 && At(r, 2) >= 5); int n = 0;
                while (n < 3) { Spec.Invariant(Full(r) && Count(r) == 4 && 0 <= n && n <= 3); int v = At(r, n); Spec.Assert(v >= 5 && v == At(r, n)); n++; } }", "M"));

        [Theory]
        [InlineData("[Pure] static int M(Row r, int i) { Spec.Requires(Full(r) && 0 <= i && i < Count(r)); Spec.Ensures((int v) => v >= 6); Spec.Unfold(Full(r)); return r.A[i]; }", "CSV1002")]
        [InlineData("[Pure] static int M(Row r, int i) { Spec.Requires(Full(r) && 0 <= i && i < Count(r)); Spec.Ensures((int v) => v == M(r, i) && v >= 6); Spec.Unfold(Full(r)); return r.A[i]; }", "CSV1002")]
        [InlineData("[Pure] static int M(Row r, int i) { Spec.Requires(Full(r) && 0 <= i && i < Count(r)); Spec.Ensures((int v) => v >= 6); return At(r, i); }", "CSV1002")]
        [InlineData("[Pure] static int M(Row r, int i) { Spec.Requires(Full(r) && 0 <= i && i < Count(r)); Spec.Ensures((int v) => v >= 6); Spec.Assert(M(r, i) >= 6); Spec.Unfold(Full(r)); return r.A[i]; }", "CSV1012")]
        public void OverAPredicate_ItsPostconditionDoesntProveItself(string method, string error) => Assert.Contains(error, Of(Row + method, "M"));

        [Theory]
        // (in an assertion of its body)
        [InlineData("[Pure] static int M(int n) { Spec.Requires(n >= 0); Spec.Decreases(n); Spec.Ensures((int v) => v >= 6); Spec.Assert(M(n) >= 6); return n; }", "CSV1012")]
        // (through a lemma it calls)
        [InlineData("[Pure] static int F(int n) { Spec.Requires(n >= 0); Spec.Decreases(n, 1); Spec.Ensures((int v) => v >= 6); M(n); return n; } " +
                    "[Lemma, System.Diagnostics.Conditional(\"CSVERIFY_SPEC\")] static void M(int n) { Spec.Requires(n >= 0); Spec.Decreases(n, 0); Spec.Ensures(F(n) >= 6); }", "CSV1012")]
        // (a definition that contradicts itself)
        [InlineData("[GhostFunction] static bool M(int n) { Spec.Requires(n >= 0); return Spec.Forall(0, n + 1, k => !M(k)); }", "CSV1011")]
        [InlineData("[GhostFunction] static bool M(int n) { Spec.Requires(n >= 0); Spec.Decreases(n); return Spec.Forall(0, n + 1, k => !M(k)); }", "CSV1008")]
        [InlineData("[Pure] static int M(int n) { Spec.Requires(n >= 0); Spec.Ensures((int v) => v == M(n) && v >= 6); return n; }", "CSV1002")]
        public void AUseInAProofOfItself_IsAtASmallerMeasure(string methods, string error) => Assert.Equal(new[] { error }, Of("public static class W { " + methods, "M"));

        [Theory]
        [InlineData("[Pure] static int M(int n) { Spec.Requires(n >= 0); Spec.Decreases(n); Spec.Ensures((int v) => v >= 0 && (n == 0 || M(n - 1) >= 0) && M(n) == v); return n == 0 ? 0 : M(n - 1); }")]
        [InlineData("[GhostFunction] static bool M(int n) { Spec.Requires(n >= 0); Spec.Decreases(n); return Spec.Forall(0, n, k => !M(k)); }")]
        public void AUseAtASmallerMeasure_IsFine(string methods) => Assert.Empty(Of("public static class W { " + methods, "M"));
    }
}
