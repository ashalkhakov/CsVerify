using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// The solver's arithmetic is linear, as ATS's constraint solver's is: it isn't given what a product of two
    /// variables or a quotient by one is. What is linear of them is known; a proof that needs more states it, with
    /// <c>CsVerify.Arith</c>'s lemmas; a proof that fails over one is reported, not searched for until the time is up.
    /// </summary>
    public class LinearArithmeticTests
    {
        private const string Usings = "using System; using System.Collections.Generic; using System.Linq; using CsVerify;\n";

        private const string Source = @"public static class T
{
    // (what is linear of a product: its sign; and of two ints, that it is a long)
    public static long Square(int side) { Spec.Ensures<long>(r => r >= 0); return checked((long)side * side); }
    // (what is linear of a quotient and a remainder: their signs and bounds)
    public static int Bucket(int hash, int[] table)
    {
        Spec.Requires(table.Length > 0 && hash >= 0);
        Spec.Ensures<int>(r => 0 <= r && r < table.Length);
        return hash % table.Length;
    }
    public static int Share(int total, int parts)
    {
        Spec.Requires(total >= 0 && parts > 0);
        Spec.Ensures<int>(r => 0 <= r && r <= total);
        return total / parts;
    }
    // (a dividend nearer zero than the divisor)
    public static void Small(int n, int b) { Spec.Requires(0 <= n && n < b); Spec.Assert(n % b == n && n / b == 0); }
    // (where a proof speaks of both, they make up the dividend)
    public static void Parts(int a, int b)
    {
        Spec.Requires(b != 0 && a > int.MinValue);
        Spec.Assert(a == b * (a / b) + a % b);
    }
    // (by a constant, and by a variable the proof knows to be one: what C# computes)
    public static int Half(int a) { Spec.Requires(a >= 0); Spec.Ensures<int>(r => 2 * r <= a && a < 2 * r + 2); return a / 2; }
    public static int Known() { Spec.Ensures<int>(r => r == -3); int x = -7; int y = 2; Spec.Assert(x % y == -1); return x / y; }
    // (a nonlinear fact, stated)
    public static int Area(int w, int h)
    {
        Spec.Requires(0 <= w && w <= 1000 && 0 <= h && h <= 1000);
        Spec.Ensures<int>(r => 0 <= r && r <= 1000000);
        Arith.MulMonotone(w, h, 1000, 1000);
        return w * h;
    }
    public static int AreaNotStated(int w, int h)
    {
        Spec.Requires(0 <= w && w <= 1000 && 0 <= h && h <= 1000);
        Spec.Ensures<int>(r => 0 <= r && r <= 1000000);
        return w * h;
    }
    public static void Exact(int a, int b)
    {
        Spec.Requires(a == 7 * b && b > 0 && b < 1000);
        Arith.DivOfMultiple(7, b);
        Spec.Assert(a / b == 7);
    }
    public static void ExactNotStated(int a, int b)
    {
        Spec.Requires(a == 7 * b && b > 0 && b < 1000);
        Spec.Assert(a / b == 7);
    }
    // (the guard a digit's shift is written with: value * b + d fits where value <= (max - d) / b)
    public static int Shift(int value, int b, int d)
    {
        Spec.Requires(2 <= b && b <= 16 && 0 <= d && d < b && 0 <= value && value <= (int.MaxValue - d) / b);
        Spec.Ensures<int>(r => r >= 0);
        Arith.MulMonotone(value, b, (int.MaxValue - d) / b, b);
        Arith.DivRem(int.MaxValue - d, b);
        Arith.MulSign(value, b);
        return checked(value * b + d);
    }
    // (a proof that fails over a quotient by a variable ends)
    public static int Unbounded(List<int> ys, int x) { Spec.Requires(x > 0); return ys.Where(y => y / x > 1).Sum(y => y > 1000 ? 0 : y); }
}";

        // (a number the program writes is a literal, as Dafny's: by what the proof knows to be one, a product and a
        // quotient are linear, wherever the number is written)
        private const string Literals = @"public sealed class Sq
{
    public readonly int Side;
    public Sq(int side) { Spec.Ensures(Side == side); Side = side; }
    public long Area() { Spec.Ensures<long>(r => r == (long)Side * Side); return (long)Side * Side; }
}
public static class L
{
    [GhostFunction]
    public static int Pow(int b, int e) { Spec.Requires(e >= 0); Spec.Decreases(e); return e == 0 ? 1 : b * Pow(b, e - 1); }
    public static int Step() { Spec.Ensures<int>(r => r == 4); return 4; }
    // (passed to what is called)
    public static void Passed() { var s = new Sq(3); long a = s.Area(); Spec.Assert(a == 9); }
    // (in the contract of what is called)
    public static void Returned(int x) { Spec.Requires(0 <= x && x <= 1000); int y = Step(); Spec.Assert(x / y <= 250); }
    // (one of two)
    public static void Either(int x, bool c) { Spec.Requires(0 <= x && x <= 1000); int y = c ? 2 : 4; Spec.Assert(2 * (x / y) <= x); }
    // (in a function's definition: b^0 is 1, and b * 1 is b)
    public static void Defined(int b) { Spec.Requires(-100 <= b && b <= 100); Spec.Assert(b * Pow(b, 0) == b); }
    // (no number: one of a range)
    public static void Ranged(int x, int y) { Spec.Requires(0 <= x && x <= 1000 && 2 < y && y < 5); Spec.Assert(2 * (x / y) <= x); }
}";

        private static string[] Errors(VerificationResult r, string name) =>
            r.Methods.Single(m => m.Name == name).Diagnostics.Where(d => d.IsError).Select(d => d.Id).ToArray();

        [Fact]
        public void AProductOfVariablesAndAQuotientByOne_AreWhatAProofStatesOfThem()
        {
            var r = Engine.VerifySources(new[] { ("Test.cs", Usings + Source) }, new VerifierOptions());
            Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
            foreach (var m in new[] { "T.Square", "T.Bucket", "T.Share", "T.Small", "T.Parts", "T.Half", "T.Known", "T.Area", "T.Exact", "T.Shift" })
            {
                Assert.True(Errors(r, m).Length == 0, m + ": " + string.Join(", ", Errors(r, m)));
            }
            Assert.Contains("CSV1002", Errors(r, "T.AreaNotStated"));
            Assert.Equal(new[] { "CSV1004" }, Errors(r, "T.ExactNotStated"));
            Assert.Equal(new[] { "CSV1001" }, Errors(r, "T.Unbounded"));
        }

        [Fact]
        public void ByANumberTheProgramWrites_AProductAndAQuotientAreLinear()
        {
            var r = Engine.VerifySources(new[] { ("Test.cs", Usings + Literals) }, new VerifierOptions());
            Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
            foreach (var m in new[] { "Sq.Area", "L.Passed", "L.Returned", "L.Either", "L.Defined" })
            {
                Assert.True(Errors(r, m).Length == 0, m + ": " + string.Join(", ", Errors(r, m)));
            }
            Assert.Equal(new[] { "CSV1004" }, Errors(r, "L.Ranged"));
        }

        [Fact]
        public void AFunctionOfLiterals_IsComputed()
        {
            // (Dafny's literal axioms: a recursive function applied to literals unfolds without fuel, and what it is
            // applied to in its body is literals again. Of the parameters its measure is of, or of them all)
            var r = Harness.Verify(@"public static class F
{
    [GhostFunction] public static int Pow(int b, int e) { Spec.Requires(e >= 0); Spec.Decreases(e); return e == 0 ? 1 : b * Pow(b, e - 1); }
    [GhostFunction] public static int Fib(int n) { Spec.Requires(n >= 0); Spec.Decreases(n); return n < 2 ? n : Fib(n - 1) + Fib(n - 2); }
    [GhostFunction] public static int Ack(int m, int n)
    {
        Spec.Requires(m >= 0 && n >= 0);
        Spec.Ensures<int>(r => r >= 0);
        Spec.Decreases(m, n);
        return m == 0 ? n + 1 : n == 0 ? Ack(m - 1, 1) : Ack(m - 1, Ack(m, n - 1));
    }
    [GhostFunction] public static int Sum(int[] a, int n) { Spec.Requires(0 <= n && n <= a.Length); Spec.Decreases(n); return n == 0 ? 0 : Sum(a, n - 1) + a[n - 1]; }
    public static void Powers(int b) { Spec.Assert(Pow(2, 10) == 1024); Spec.Assert(Pow(b, 3) == b * b * b); }
    public static void Fibs() { Spec.Assert(Fib(10) == 55); }
    public static void Nested() { Spec.Assert(Fib(Fib(5)) == 5); }
    public static void Acks() { Spec.Assert(Ack(2, 1) == 5); }
    public static void Sums(int[] a) { Spec.Requires(a.Length == 5 && Spec.Forall(0, 5, i => a[i] == i)); Spec.Assert(Sum(a, 5) == 10); }
    public static void Wrong() { Spec.Assert(Pow(2, 10) == 1000); }
    public static void Unknown(int n) { Spec.Requires(n >= 5); Spec.Assert(Fib(n) >= 5); }
}");
            foreach (var m in new[] { "F.Powers", "F.Fibs", "F.Nested", "F.Acks", "F.Sums" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("F.Wrong"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("F.Unknown"));
        }

        [Fact]
        public void TheLemmasOfProductsAndQuotients_AreProved()
        {
            // (CsVerify.Arith's lemmas are trusted where a proof calls them, and proved here, as Dafny's library is
            // verified once with nonlinear arithmetic on and used with it off: the file as shipped, each lemma
            // [Nonlinear] in place of [Trusted])
            var shipped = System.IO.File.ReadAllText(System.IO.Path.Combine(Harness.RepoRoot(), "src", "CsVerify.Spec", "Arith.cs"));
            Assert.Contains("[Lemma, Trusted, Conditional(Spec.Symbol)]", shipped);
            var proved = "using CsVerify;\n" + shipped.Replace("[Lemma, Trusted, Conditional(Spec.Symbol)]", "[Lemma, Nonlinear, Conditional(Spec.Symbol)]")
                .Replace("namespace CsVerify", "namespace CsVerify.Proved");
            Assert.DoesNotContain("Trusted", proved);
            var r = Engine.VerifySources(new[] { ("Arith.cs", proved) }, new VerifierOptions());
            Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
            var lemmas = r.Methods.Where(m => m.Name.StartsWith("Arith.") || m.Name.Contains(".Arith.")).ToList();
            Assert.Equal(System.Text.RegularExpressions.Regex.Matches(shipped, @"\[Lemma, Trusted,").Count, lemmas.Count);
            foreach (var m in lemmas)
            {
                Assert.True(!m.Diagnostics.Any(d => d.IsError), m.Name + ": " + string.Join(", ", m.Diagnostics.Where(d => d.IsError).Select(d => d.Id)));
            }
        }

        [Fact]
        public void WithTheSolversNonlinearArithmetic_LessIsStated()
        {
            // (--nonlinear-arithmetic: the solver is given what a product and a quotient are, and reasons about them itself)
            var r = Engine.VerifySources(new[] { ("Test.cs", Usings + Source) }, new VerifierOptions { NonlinearArithmetic = true });
            Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
            foreach (var m in new[] { "T.Bucket", "T.Share", "T.Small", "T.Parts", "T.Half", "T.Known", "T.Area", "T.AreaNotStated", "T.Exact", "T.ExactNotStated" })
            {
                Assert.True(Errors(r, m).Length == 0, m + ": " + string.Join(", ", Errors(r, m)));
            }
        }
    }
}
