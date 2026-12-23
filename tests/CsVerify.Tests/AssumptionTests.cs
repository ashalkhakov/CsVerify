using System;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using CsVerify.Verifier.Boogie;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>Every assumption the verifier makes names what it rests on (Why), and docs/soundness.md says what that is.</summary>
    public class AssumptionTests
    {
        [Fact]
        public void EachReason_IsInTheSoundnessPage()
        {
            var page = File.ReadAllText(Path.Combine(Harness.RepoRoot(), "docs", "soundness.md"));
            // (the table's header is a row of it too)
            var rows = Regex.Matches(page.Substring(page.IndexOf("## What each assumption rests on", StringComparison.Ordinal)), @"(?m)^\| `(\w+)` \|").Select(m => m.Groups[1].Value).Skip(1);
            Assert.Equal(Enum.GetNames(typeof(Why)).OrderBy(x => x, StringComparer.Ordinal), rows.OrderBy(x => x, StringComparer.Ordinal));
        }
    }
}
