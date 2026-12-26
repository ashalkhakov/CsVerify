using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A set or a dictionary made with a comparer: StringComparer.Ordinal compares strings as the default does; of one
    /// that compares otherwise, a write is known at its own key only, since it may change what others answer.
    /// </summary>
    public class ComparerTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
using System.Collections.Generic; using System.Linq;
public static class Codes
{
    private static readonly HashSet<string> Open = new(StringComparer.OrdinalIgnoreCase) { ""a"", ""b"" };
    private static readonly Dictionary<string, int> Map = new(StringComparer.OrdinalIgnoreCase) { [""a""] = 1 };
    public static bool IsOpen(string? s) { Spec.Ensures<bool>(r => !r || s != null); return s != null && Open.Contains(s); }
    public static void OrdinalKnows() { var h = new HashSet<string>(StringComparer.Ordinal); h.Add(""x""); Spec.Assert(h.Contains(""x"") && !h.Contains(""X"")); }
    public static void DefaultKnows() { var h = new HashSet<string>(); h.Add(""x""); Spec.Assert(h.Contains(""x"") && !h.Contains(""X"")); }
    public static void OtherKnowsItsOwn() { var h = new HashSet<string>(StringComparer.OrdinalIgnoreCase); h.Add(""x""); Spec.Assert(h.Contains(""x"") && h.Count == 1); }
    public static void BadOther() { var h = new HashSet<string>(StringComparer.OrdinalIgnoreCase); h.Add(""x""); Spec.Assert(!h.Contains(""X"")); }
    public static void BadGiven(HashSet<string> h) { Spec.Requires(!h.Contains(""X"")); h.Add(""x""); Spec.Assert(!h.Contains(""X"")); }
    public static void BadDict() { var d = new Dictionary<string, int>(StringComparer.OrdinalIgnoreCase); d[""X""] = 1; d[""x""] = 2; Spec.Assert(d[""X""] == 1); }
    public static void DictKnows() { var d = new Dictionary<string, int>(StringComparer.Ordinal); d[""X""] = 1; d[""x""] = 2; Spec.Assert(d[""X""] == 1 && d.Count == 2); }
    private static readonly Dictionary<string, string> Fields = new(StringComparer.OrdinalIgnoreCase) { { ""Name"", ""a"" }, { ""LastName"", ""b"" }, { ""MiddleName"", ""c"" } };
    public static void OfAnotherLength() { var h = new HashSet<string>(StringComparer.OrdinalIgnoreCase); h.Add(""x""); h.Add(""xy""); Spec.Assert(h.Contains(""x"") && !h.Contains(""xyz"") && h.Count == 2); }
    public static void BadOfAnotherLength() { var h = new HashSet<string>(StringComparer.InvariantCultureIgnoreCase); h.Add(""x""); Spec.Assert(!h.Contains(""xy"")); }
    public static void BadTwice() { var d = new Dictionary<string, int>(StringComparer.OrdinalIgnoreCase) { { ""Name"", 1 }, { ""name"", 2 } }; }
    public static void Ints() { var d = new HashSet<int>(); d.Add(1); Spec.Assert(!d.Contains(2)); }
    public static void BadCopy(HashSet<string> h) { Spec.Requires(h.Contains(""X"")); var c = new HashSet<string>(h); Spec.Assert(c.Contains(""X"")); }
    public static void Copy() { var h = new HashSet<string>(); h.Add(""X""); var c = new HashSet<string>(h); Spec.Assert(c.Contains(""X"") && !c.Contains(""x"")); }
    public static void BadCopyOther() { var h = new HashSet<string>(); h.Add(""X""); var c = new HashSet<string>(h, StringComparer.OrdinalIgnoreCase); Spec.Assert(!c.Contains(""x"")); }
    public static void Many(HashSet<string> h) { h.Add(""x""); h.Add(""y""); Spec.Assert(h.Contains(""y"")); }
    public static void BadCopySize() { var h = new HashSet<string>(); h.Add(""X""); h.Add(""x""); var c = new HashSet<string>(h, StringComparer.OrdinalIgnoreCase); Spec.Assert(c.Count == 2); }
}
"));

        [Theory]
        [InlineData("Codes.IsOpen")]
        [InlineData("Codes.OrdinalKnows")]
        [InlineData("Codes.DefaultKnows")]
        [InlineData("Codes.OtherKnowsItsOwn")]
        [InlineData("Codes.DictKnows")]
        [InlineData("Codes.Ints")]
        [InlineData("Codes.OfAnotherLength")]
        [InlineData("Codes.Copy")]
        [InlineData("Codes.Many")]
        [InlineData("Codes..cctor")]
        public void WhatHoldsWhateverTheComparer_IsProved(string method)
        {
            Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));
        }

        [Theory]
        [InlineData("Codes.BadOther")]
        [InlineData("Codes.BadOfAnotherLength")]
        [InlineData("Codes.BadGiven")]
        [InlineData("Codes.BadDict")]
        [InlineData("Codes.BadCopy")]
        [InlineData("Codes.BadCopyOther")]
        [InlineData("Codes.BadCopySize")]
        public void WhatAnotherComparerBreaks_IsReported(string method)
        {
            Assert.Contains("CSV1004", Run.Value.Errors(method));
        }

        [Fact]
        public void AKeyThatMayBeThere_IsNotAddedAgain() => Assert.Equal(new[] { "CSV1001" }, Run.Value.Errors("Codes.BadTwice"));

        [Fact]
        public void AComparerOfTheProgram_IsNotVerified()
        {
            var r = Harness.Verify(@"using System.Collections.Generic;
public sealed class Mod : IEqualityComparer<int> { public bool Equals(int a, int b) => a % 2 == b % 2; public int GetHashCode(int a) => a % 2; }
public static class Uses { public static void F() { var h = new HashSet<int>(new Mod()); h.Add(1); Spec.Assert(!h.Contains(3)); } }");
            Assert.Equal(new[] { "CSV1902" }, r.Errors("Uses.F"));
        }
    }
}
