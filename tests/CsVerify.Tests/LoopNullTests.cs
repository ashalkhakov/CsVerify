using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A local a loop writes whose type may be null, as a var's always is: not null after the loop where every value it
    /// is given isn't, which is proved and not taken from C#'s flow analysis.
    /// </summary>
    public class LoopNullTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
using System.Collections.Generic; using System.Linq;
public sealed record Day(int On, bool? Hit);
public sealed record Streak(int Length, int? Since) { public static readonly Streak None = new(0, null); }
public static class Streaks
{
    public static Streak Each(IEnumerable<Day> days) { var run = Streak.None; foreach (var d in days) { if (d.Hit == true) { run = new Streak(1, d.On); } } return run; }
    public static Streak Sorted(IEnumerable<Day> days)
    {
        var run = Streak.None;
        foreach (var d in days.OrderByDescending(w => w.On)) { switch (d.Hit) { case null: continue; case true: run = new Streak(1, run.Since ?? d.On); continue; default: return run; } }
        return run;
    }
    public static Streak Counted(int n) { Streak? run = new Streak(0, null); for (int i = 0; i < n; i++) { run = new Streak(i, null); } return run; }
    public static Streak Nested(int n) { var run = Streak.None; while (n > 0) { n--; for (int i = 0; i < n; i++) { run = new Streak(i, null); } } return run; }
    public static Streak? Last(IEnumerable<Day> days) { Streak? run = null; foreach (var d in days) { run = new Streak(1, d.On); } return run; }

    public static Streak Lost(int n, Streak? other) { var run = Streak.None; for (int i = 0; i < n; i++) { run = other!; } return run; }
    public static Streak Unset(int n, Streak? other) { var run = other!; for (int i = 0; i < n; i++) { run = new Streak(i, null); } return run; }
    public static Streak Out(int n) { var run = Streak.None; for (int i = 0; i < n; i++) { Clear(out run); } return run!; }
    private static void Clear(out Streak? run) { run = null; }
}"));

        [Theory]
        [InlineData("Streaks.Each")]
        [InlineData("Streaks.Sorted")]
        [InlineData("Streaks.Counted")]
        [InlineData("Streaks.Nested")]
        [InlineData("Streaks.Last")]
        public void GivenOnlyValues_IsNotNullAfterTheLoop(string method)
        {
            Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));
        }

        [Theory]
        [InlineData("Streaks.Lost")]
        [InlineData("Streaks.Unset")]
        [InlineData("Streaks.Out")]
        public void GivenNull_IsReported(string method)
        {
            Assert.NotEmpty(Run.Value.Errors(method));
        }
    }
}
