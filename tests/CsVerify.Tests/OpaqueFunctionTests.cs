using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// An [Opaque] function, Dafny's: where it is applied its contract is known and its definition is not, until
    /// Spec.Reveal names it; from there on, on that path, the definition is known as any function's is.
    /// </summary>
    public class OpaqueFunctionTests
    {
        private const string Source = @"using CsVerify;
public static class T
{
    [GhostFunction, Opaque]
    public static int Twice(int x)
    {
        Spec.Ensures<int>(r => x < 0 || r >= x);
        return x + x;
    }

    [GhostFunction, Opaque]
    public static int Sum(int n)
    {
        Spec.Requires(n >= 0);
        Spec.Decreases(n);
        return n == 0 ? 0 : n + Sum(n - 1);
    }

    [GhostFunction]
    public static int Four(int x) => Twice(Twice(x));

    public static void Hidden(int x) { Spec.Assert(Twice(x) == x + x); }
    public static void Shown(int x) { Spec.Reveal(Twice); Spec.Assert(Twice(x) == x + x); }
    // (its contract is known where its definition isn't)
    public static void ByContract(int x) { Spec.Requires(x >= 0); Spec.Assert(Twice(x) >= x); }
    // (from the statement on, and on its path)
    public static void Before(int x) { Spec.Assert(Twice(x) == x + x); Spec.Reveal(Twice); }
    public static void OnOnePath(int x, bool b)
    {
        if (b) { Spec.Reveal(Twice); }
        Spec.Assert(Twice(x) == x + x);
    }
    // (in another function's definition it is as hidden, and as revealed)
    public static void Through(int x) { Spec.Reveal(Twice); Spec.Assert(Four(x) == 4 * x); }
    public static void ThroughHidden(int x) { Spec.Assert(Four(x) == 4 * x); }
    // (a recursive one: revealed, it unfolds as any other, and is computed of numbers the program writes)
    public static void SumHidden() { Spec.Assert(Sum(3) == 6); }
    public static void SumShown() { Spec.Reveal(Sum); Spec.Assert(Sum(3) == 6); }
    public static void SumStep(int n) { Spec.Requires(n > 0); Spec.Reveal(Sum); Spec.Assert(Sum(n) == n + Sum(n - 1)); }
    // (a lemma reveals it for its own proof: its caller gets what the lemma says, and the definition stays hidden)
    [Lemma, System.Diagnostics.Conditional(Spec.Symbol)]
    public static void TwiceIsEven(int x)
    {
        Spec.Ensures(Twice(x) % 2 == 0);
        Spec.Reveal(Twice);
    }
    public static void ByLemma(int x) { TwiceIsEven(x); Spec.Assert(Twice(x) % 2 == 0); }
    public static void ByLemmaAlone(int x) { TwiceIsEven(x); Spec.Assert(Twice(x) == x + x); }
    // (a generic one, revealed by its name with any type argument)
    [GhostFunction, Opaque]
    public static int Len<E>(E[] a) => a.Length;
    public static void LenHidden(int[] a) { Spec.Assert(Len(a) == a.Length); }
    public static void LenShown(int[] a) { Spec.Reveal(Len<int>); Spec.Assert(Len(a) == a.Length); }
}
// (a function that runs: a call in code gives its value, the function's, and no more of its definition than a specification has)
public sealed class Box
{
    public int N;
    [Pure, Opaque]
    public int Next() { Spec.Requires(N < 1000); return N + 1; }
    public int Called() { Spec.Requires(N < 1000); Spec.Ensures<int>(r => r == Next()); return Next(); }
    public int CalledHidden() { Spec.Requires(N < 1000); Spec.Ensures<int>(r => r == N + 1); return Next(); }
    public int CalledShown() { Spec.Requires(N < 1000); Spec.Ensures<int>(r => r == N + 1); Spec.Reveal(Next); return Next(); }
}";

        private const string Misused = @"using CsVerify;
public static class U
{
    [GhostFunction]
    public static int Plain(int x) => x + 1;
    [Opaque]
    public static int Code(int x) { if (x > 0) { return 1; } return 0; }
    public static void RevealsPlain(int x) { Spec.Reveal(Plain); }
}";

        private static string[] Errors(VerificationResult r, string name) =>
            r.Methods.Single(m => m.Name == name).Diagnostics.Where(d => d.IsError).Select(d => d.Id).ToArray();

        [Fact]
        public void AnOpaqueFunctionsDefinition_IsKnownWhereItIsRevealed()
        {
            var r = Engine.VerifySources(new[] { ("Test.cs", Source) }, new VerifierOptions());
            Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
            foreach (var m in new[] { "T.Twice", "T.Sum", "T.Four", "T.Shown", "T.ByContract", "T.Through", "T.SumShown", "T.SumStep", "T.TwiceIsEven", "T.ByLemma", "T.Len", "T.LenShown",
                                      "Box.Next", "Box.Called", "Box.CalledShown" })
            {
                Assert.True(Errors(r, m).Length == 0, m + ": " + string.Join(", ", Errors(r, m)));
            }
            foreach (var m in new[] { "T.Hidden", "T.Before", "T.OnOnePath", "T.ThroughHidden", "T.SumHidden", "T.ByLemmaAlone", "T.LenHidden" })
            {
                Assert.Equal(new[] { "CSV1004" }, Errors(r, m));
            }
            Assert.Equal(new[] { "CSV1002" }, Errors(r, "Box.CalledHidden"));
        }

        [Fact]
        public void OpaqueIsOfAFunction_AndRevealNamesOne()
        {
            var r = Engine.VerifySources(new[] { ("Test.cs", Misused) }, new VerifierOptions());
            Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
            Assert.Equal(new[] { "CSV1902" }, Errors(r, "U.Code"));
            Assert.Equal(new[] { "CSV1902" }, Errors(r, "U.RevealsPlain"));
        }
    }
}
