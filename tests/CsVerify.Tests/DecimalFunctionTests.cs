using Xunit;

namespace CsVerify.Tests
{
    /// <summary>Math's and decimal's functions of decimals: what is known of each result, and what isn't.</summary>
    public class DecimalFunctionTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
public sealed record Price(decimal Amount);
public static class D
{
    public static decimal UpToWhole(decimal d) { Spec.Ensures<decimal>(r => r >= 0m && r < 1m); return Math.Ceiling(d) - d; }
    public static decimal NoMoreThanLeft(decimal held, decimal sold) { Spec.Ensures<decimal>(r => r >= 0m && (r == 0m || r <= held - sold)); return Math.Max(0m, Math.Round(held - sold, 4, MidpointRounding.ToZero)); }
    public static decimal Smaller(decimal a, decimal b) { Spec.Ensures<decimal>(r => r <= a && r <= b && (r == a || r == b)); return Math.Min(a, b); }
    public static decimal Size(decimal d) { Spec.Ensures<decimal>(r => r >= 0m && (r == d || r == -d)); return Math.Abs(d); }
    public static decimal NearlyTo2(decimal d) { Spec.Ensures<decimal>(r => r - d <= 0.01m && d - r <= 0.01m); return decimal.Round(d, 2, MidpointRounding.ToEven); }
    public static decimal KeepsSign(decimal d) { Spec.Requires(d >= 0m); Spec.Ensures<decimal>(r => r >= 0m); return decimal.Round(d * 0.0015m, 2); }
    public static void Whole(decimal d) { var f = Math.Floor(d); Spec.Assert(f % 1m == 0m && f <= d && d - f < 1m); }
    public static Price Rounded(decimal d) => new(decimal.Round(d, 2));
    public static Price Larger(decimal d) => new(Math.Max(d, 0m));

    public static void BadDown(decimal d) { Spec.Assert(Math.Round(d, 2) <= d); }
    public static void BadSame(decimal d) { Spec.Assert(Math.Round(d, 2) == d); }
    public static void BadAbove(decimal d) { Spec.Assert(Math.Ceiling(d) > d); }
    public static void BadNear(decimal d) { Spec.Assert(d - Math.Round(d, 1) <= 0.01m); }
    public static void BadAll(decimal d) { var r = Math.Round(d, 2, MidpointRounding.ToZero); var c = Math.Ceiling(d); var a = Math.Abs(d); Spec.Assert(false); }
    public static decimal BadPlaces(decimal d, int n) => Math.Round(d, n);
}
"));

        [Theory]
        [InlineData("D.UpToWhole")]
        [InlineData("D.NoMoreThanLeft")]
        [InlineData("D.Smaller")]
        [InlineData("D.Size")]
        [InlineData("D.NearlyTo2")]
        [InlineData("D.KeepsSign")]
        [InlineData("D.Whole")]
        [InlineData("D.Rounded")]
        [InlineData("D.Larger")]
        public void WhatTheResultIs_IsKnown(string method)
        {
            Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));
        }

        [Theory]
        [InlineData("D.BadDown", "CSV1004")]
        [InlineData("D.BadSame", "CSV1004")]
        [InlineData("D.BadAbove", "CSV1004")]
        [InlineData("D.BadNear", "CSV1004")]
        [InlineData("D.BadAll", "CSV1004")]
        [InlineData("D.BadPlaces", "CSV1001")]
        public void WhatItNeedNotBe_IsReported(string method, string id)
        {
            Assert.Equal(new[] { id }, Run.Value.Errors(method));
        }
    }
}
