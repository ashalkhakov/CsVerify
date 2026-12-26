using System.IO;
using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>samples/EntityFramework: the good one verifies, and each planted bug of the buggy one is reported.</summary>
    public class EfSampleTests
    {
        private static VerificationResult VerifySamples(string dir)
        {
            var root = Path.Combine(Harness.RepoRoot(), "samples", "EntityFramework", dir);
            var sep = Path.DirectorySeparatorChar;
            var files = Directory.EnumerateFiles(root, "*.cs", SearchOption.AllDirectories)
                .Where(f => !f.Contains($"{sep}obj{sep}") && !f.Contains($"{sep}bin{sep}"));
            return EfHarness.ModelBuilt(Engine.VerifyFiles(files, EfHarness.Options()));
        }

        [Fact]
        public void GoodSample_Verifies()
        {
            var r = VerifySamples("Good");
            Assert.True(r.Success, string.Join("\n", r.Diagnostics));
            Assert.Empty(r.Diagnostics);
        }

        [Fact]
        public void GoodSample_VerifiesAlongsideOtherRuns()
        {
            // (runs at once, as parallel tests are: each program's compilations bind the same symbols, the Spec library's
            // not retargeted by another's)
            var bad = new System.Collections.Concurrent.ConcurrentBag<string>();
            System.Threading.Tasks.Parallel.For(0, 16, new System.Threading.Tasks.ParallelOptions { MaxDegreeOfParallelism = 8 }, i =>
            {
                var r = VerifySamples("Good");
                if (!r.Success)
                {
                    bad.Add(string.Join(" | ", r.Diagnostics.Select(d => d.Message)));
                }
                System.GC.Collect();
            });
            Assert.True(bad.IsEmpty, bad.Count + ": " + bad.FirstOrDefault());
        }

        [Fact]
        public void BuggySample_IsFlagged()
        {
            var r = VerifySamples("Buggy");
            Assert.Equal(new[] { "CSV1031" }, r.Errors("AnyLowStock"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("ByName"));
            Assert.Equal(new[] { "CSV1032" }, r.Errors("CountScarce"));
            Assert.Equal(new[] { "CSV1032" }, r.Errors("CountLabelled"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("Restock"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("AttachTwice"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("Retry"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("Zero"));
            Assert.Equal(new[] { "CSV1034" }, r.Errors("Bump"));
            Assert.Equal(new[] { "CSV1035" }, r.Errors("Split"));
            Assert.Equal(new[] { "CSV1035" }, r.Errors("Nested"));
            Assert.Equal(new[] { "CSV1036", "CSV1036" }, r.Errors("Both"));
            Assert.Equal(new[] { "CSV1036" }, r.Errors("Background"));
            // (an entity's invariant: CouponBugs.cs)
            Assert.Equal(new[] { "CSV1015" }, r.Errors("HalfUsed"));
            Assert.Equal(new[] { "CSV1015" }, r.Errors("AddedWrong"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("UsedOfAny"));
            Assert.Equal(new[] { "CSV1015" }, r.Errors("Expire"));
            // (queries built in steps: SearchBugs.cs)
            Assert.Equal(new[] { "CSV1002" }, r.Errors("InStock"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Listed"));
            Assert.Equal(new[] { "CSV1031" }, r.Errors("Cheapest"));
            Assert.Equal(new[] { "CSV1032" }, r.Errors("Bargains"));
            Assert.Equal(new[] { "CSV1013" }, r.Errors("Chosen"));
        }
    }
}
