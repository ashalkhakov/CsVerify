using System;
using System.Diagnostics;
using System.IO;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A solution or a project on csverify's command line is built, and each of its projects verified as its build
    /// describes it (Solutions): with its references, without the CsVerify package, but a test project.
    /// </summary>
    public sealed class SolutionTests : IDisposable
    {
        private readonly string _dir = Directory.CreateTempSubdirectory("csverify solution ").FullName;

        public SolutionTests()
        {
            // (nothing of a directory above)
            Write("Directory.Build.props", "<Project />");
            Write("Directory.Build.targets", "<Project />");
            Write("Lib/Lib.csproj", Project(""));
            Write("Lib/Rows.cs", "namespace Lib; public static class Rows { public static int Last(int[] a) => a[a.Length - 1]; }");
            Write("App/App.csproj", Project("<ItemGroup><ProjectReference Include=\"../Lib/Lib.csproj\" /></ItemGroup>"));
            Write("App/Uses.cs", "namespace App; public static class Uses { public static int LastOrZero(int[] a) => a.Length > 0 ? Lib.Rows.Last(a) : 0; }");
            Write("Checks/Checks.csproj", Project("<PropertyGroup><IsTestProject>true</IsTestProject></PropertyGroup>"));
            Write("Checks/Planted.cs", "public static class Planted { public static int Third(int[] a) => a[2]; }");
            Write("All.slnx", "<Solution><Project Path=\"App/App.csproj\" /><Project Path=\"Lib/Lib.csproj\" /><Project Path=\"Checks/Checks.csproj\" /></Solution>");
        }

        public void Dispose() => Directory.Delete(_dir, recursive: true);

        [Fact]
        public void EachProjectOfASolution_IsVerified_ButTestProjects()
        {
            // (App compiles only with its reference to Lib, and is verified though Lib fails)
            var (exit, output) = Run("-v", "All.slnx");
            Assert.True(exit == 1, output);
            Assert.Contains("Rows.cs(1,", output);
            Assert.Contains("error CSV1003", output);
            Assert.Contains("ok   Uses.LastOrZero", output);
            Assert.DoesNotContain("Planted", output);
            Assert.Contains("csverify: 1 of 2 methods verified", output);
        }

        [Fact]
        public void TheOptionsGiven_AndAProjectsOwn_Apply()
        {
            Write("Lib/Lib.csproj", Project("<PropertyGroup><CsVerifyArgs>--checks \"overflow\"</CsVerifyArgs></PropertyGroup>"));
            var (exit, output) = Run("App/App.csproj");
            Assert.True(exit == 0, output);
            Write("Lib/Lib.csproj", Project(""));
            (exit, output) = Run("--checks", "overflow", "All.slnx");
            Assert.True(exit == 0, output);
            Assert.Contains("checks: overflow", output);
        }

        [Fact]
        public void ASolutionThatDoesNotBuild_IsNotVerified()
        {
            Write("App/Uses.cs", "broken");
            var (exit, output) = Run("All.slnx");
            Assert.True(exit == 1, output);
            Assert.Contains("Uses.cs(1,", output);
            Assert.Contains("doesn't build; nothing verified", output);
        }

        [Fact]
        public void AProjectLeftOut_AndErasingASolution_AreUsageErrors()
        {
            var (exit, output) = Run("Checks/Checks.csproj");
            Assert.True(exit == 2, output);
            Assert.Contains("no C# project to verify", output);
            (exit, output) = Run("erase", "--out", "out", "All.slnx");
            Assert.True(exit == 2, output);
            Assert.Contains("-p:CsVerifyErase=true", output);
        }

        private static string Project(string more) =>
            $"<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net10.0</TargetFramework><Nullable>enable</Nullable></PropertyGroup>{more}</Project>";

        private void Write(string path, string text)
        {
            path = Path.Combine(_dir, path);
            Directory.CreateDirectory(Path.GetDirectoryName(path));
            File.WriteAllText(path, text);
        }

        private (int exit, string output) Run(params string[] args)
        {
            var start = new ProcessStartInfo("dotnet") { WorkingDirectory = _dir, RedirectStandardOutput = true, RedirectStandardError = true };
            start.ArgumentList.Add(typeof(Solutions).Assembly.Location);
            foreach (var a in args)
            {
                start.ArgumentList.Add(a);
            }
            using var p = Process.Start(start);
            var errors = p.StandardError.ReadToEndAsync();
            var output = p.StandardOutput.ReadToEnd();
            p.WaitForExit();
            return (p.ExitCode, output + errors.Result);
        }
    }
}
