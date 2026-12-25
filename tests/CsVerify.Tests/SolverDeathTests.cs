using System;
using System.IO;
using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A solver that dies during a run (#58): what it was checking is not verified, the rest goes on, and the run ends.
    /// Before, Boogie waited for ever on a dead solver's answer, and once every solver's slot was lost so, the run hung.
    /// </summary>
    public class SolverDeathTests
    {
        private const string Methods = @"public static class Sums
{
    public static int A(int a) { Spec.Requires(a > 0 && a < 1000); Spec.Ensures(Spec.Result<int>() == a); var s = 0; for (var k = 0; k < a; k++) { Spec.Invariant(s == k && k <= a); s += 1; } return s; }
    public static int B(int a) { Spec.Requires(a > 0 && a < 1000); Spec.Ensures(Spec.Result<int>() == a + 1); var s = 1; for (var k = 0; k < a; k++) { Spec.Invariant(s == k + 1 && k <= a); s += 1; } return s; }
    public static int C(int a, int b) { Spec.Requires(a >= 0 && a < 1000 && b >= 0 && b < 1000); Spec.Ensures(Spec.Result<int>() >= a); return b > a ? b : a; }
}";

        /// <summary>Z3, through a proxy that passes on this many lines of its output, then kills it and ends.</summary>
        private static string DyingZ3(int lines)
        {
            var z3 = Z3.Find(null);
            var path = Path.Combine(Path.GetTempPath(), $"csverify-dying-z3-{lines}-{Guid.NewGuid():N}.pl");
            File.WriteAllText(path, $@"#!/usr/bin/perl
use IPC::Open2;
my $pid = open2(my $out, my $in, '{z3}', @ARGV);
if (fork() == 0) {{ close STDOUT; close $out; $SIG{{PIPE}} = sub {{ exit }}; while (<STDIN>) {{ print $in $_; $in->flush; }} exit; }}
close $in; $| = 1; my $n = 0;
while (<$out>) {{ print; last if ++$n >= {lines}; }}
kill 9, $pid; exit;
");
            File.SetUnixFileMode(path, UnixFileMode.UserRead | UnixFileMode.UserWrite | UnixFileMode.UserExecute);
            return path;
        }

        private static VerificationResult Run(int lines) =>
            Engine.VerifySources(new[] { ("Test.cs", Harness.Usings + Methods) }, new VerifierOptions { Z3Path = DyingZ3(lines), Cores = 2 });

        [Fact]
        public void ASolverThatDies_LeavesItsChecksNotVerified_AndTheRunEnds()
        {
            if (OperatingSystem.IsWindows())
            {
                return;
            }
            var r = Run(3);
            foreach (var m in new[] { "A", "B", "C" })
            {
                Assert.Equal(new[] { "CSV1902" }, r.Errors(m));
                Assert.DoesNotContain("Boogie failed", r.Explain(m));
                var unit = r.Methods.Single(x => x.Name == "Sums." + m);
                Assert.True(unit.Obligations > 0);
                Assert.Equal(0, unit.Proved);
            }
        }

        [Fact]
        public void ASolverThatDies_IsStartedAgain()
        {
            if (OperatingSystem.IsWindows())
            {
                return;
            }
            var r = Run(20);
            foreach (var m in new[] { "A", "B", "C" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
        }

        /// <summary>Z3, started only after a while: until then, nothing written to it is read.</summary>
        private static string LateZ3(int seconds)
        {
            var z3 = Z3.Find(null);
            var path = Path.Combine(Path.GetTempPath(), $"csverify-late-z3-{Guid.NewGuid():N}");
            if (OperatingSystem.IsWindows())
            {
                File.WriteAllText(path += ".cmd", $"@ping -n {seconds + 1} 127.0.0.1 >nul <nul\r\n@\"{z3}\" %*\r\n");
                return path;
            }
            File.WriteAllText(path, $"#!/bin/sh\nsleep {seconds}\nexec '{z3}' \"$@\"\n");
            File.SetUnixFileMode(path, UnixFileMode.UserRead | UnixFileMode.UserWrite | UnixFileMode.UserExecute);
            return path;
        }

        [Fact]
        public void TheTimeLimit_IsTheSolversOwn_NotThatOfWritingTheConditionOut()
        {
            // (handing a condition over takes as long as the program is large, and as the machine is busy; the limit is
            // on proving it. Enough methods that what is written fills the pipe)
            var many = string.Concat(Enumerable.Range(0, 60).Select(i =>
                $"public sealed class P{i} {{ public int V{i}; public string N{i} = \"{i}\"; public int Up(int by) {{ Spec.Requires(by >= 0 && by < 9 && V{i} >= 0 && V{i} < 9); Spec.Ensures(Spec.Result<int>() >= V{i}); return V{i} + by; }} }}\n"));
            var r = Engine.VerifySources(new[] { ("Test.cs", Harness.Usings + Methods + many) }, new VerifierOptions { Z3Path = LateZ3(3), Cores = 2, TimeoutMs = 1000 });
            foreach (var m in new[] { "A", "B", "C", "P0.Up", "P59.Up" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
        }
    }
}
