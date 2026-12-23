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
            var rows = Regex.Matches(page.Substring(page.IndexOf("## What the verifier assumes, and who proves it", StringComparison.Ordinal)), @"(?m)^\| `(\w+)` \|").Select(m => m.Groups[1].Value).Skip(1);
            Assert.Equal(Enum.GetNames(typeof(Why)).OrderBy(x => x, StringComparer.Ordinal), rows.OrderBy(x => x, StringComparer.Ordinal));
        }

        /// <summary>The assumptions (A1) and gaps (N1) that code and pages cite by number are the page's.</summary>
        [Fact]
        public void EachNumberCited_IsOnTheSoundnessPage()
        {
            var root = Harness.RepoRoot();
            var page = File.ReadAllText(Path.Combine(root, "docs", "soundness.md"));
            var defined = Regex.Matches(page, @"\*\*([AN]\d+)\. ").Select(m => m.Groups[1].Value).ToList();
            // (each once, in order)
            Assert.Equal(Enumerable.Range(1, 11).Select(i => "A" + i).Concat(Enumerable.Range(1, 4).Select(i => "N" + i)), defined);
            var files = Directory.GetFiles(Path.Combine(root, "docs"), "*.md").Concat(Directory.GetFiles(Path.Combine(root, "src"), "*.cs", SearchOption.AllDirectories));
            foreach (var file in files.Where(f => !f.Contains(Path.DirectorySeparatorChar + "obj" + Path.DirectorySeparatorChar)))
            {
                foreach (Match cited in Regex.Matches(File.ReadAllText(file), @"soundness\.md[),][^.\n]{0,12}?\b([AN]\d+)\b|\(([AN]\d+)\)|\[([AN]\d+)\]\(soundness"))
                {
                    var number = cited.Groups.Cast<Group>().Skip(1).First(g => g.Success).Value;
                    Assert.True(defined.Contains(number), $"{Path.GetFileName(file)} cites {number}, which soundness.md doesn't have");
                }
            }
        }
    }
}
