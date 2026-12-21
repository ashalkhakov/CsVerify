using System;
using System.Diagnostics;
using System.IO;
using System.Linq;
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
        public void TheProjectsSymbols_AreTheVerifiers_EachProjectsItsOwn()
        {
            // (the code under a symbol of DefineConstants, or of the SDK's, is compiled, so it is verified; Lib's
            // Extra is there by Lib's symbol, and its broken member isn't by App's)
            Write("Lib/Lib.csproj", Project("<PropertyGroup><DefineConstants>$(DefineConstants);LIB</DefineConstants></PropertyGroup>"));
            Write("Lib/Rows.cs", @"namespace Lib;
public static class Rows
{
#if LIB
    public static int Extra() => 1;
#endif
#if FOO
    public static Missing Broken() => null;
#endif
}");
            Write("App/App.csproj", Project("<PropertyGroup><DefineConstants>$(DefineConstants);FOO,BAR</DefineConstants></PropertyGroup>" +
                                            "<ItemGroup><ProjectReference Include=\"../Lib/Lib.csproj\" /></ItemGroup>"));
            Write("App/Uses.cs", @"namespace App;
public static class D
{
#if FOO
    public static int First(int[] a) => a[0];
#endif
#if NET10_0_OR_GREATER && BAR
    public static int Second(int[] a) => a[1];
#endif
#if LIB
    public static int Third(int[] a) => a[2];
#endif
    public static int Zero() => 0 * Lib.Rows.Extra();
}");
            var (exit, output) = Run("-v", "App/App.csproj");
            Assert.True(exit == 1, output);
            Assert.Contains("Uses.cs(5,", output);
            Assert.Contains("Uses.cs(8,", output);
            Assert.Contains("FAIL D.First", output);
            Assert.Contains("FAIL D.Second", output);
            Assert.Contains("ok   D.Zero", output);
            Assert.DoesNotContain("Third", output);
        }

        [Fact]
        public void ABuild_VerifiesAgain_WhenWhatItVerifiedChanges()
        {
            // (the contracts of two versions of a package, both older than the first run)
            const string stub = "using CsVerify; [ContractsFor(typeof(Lib.Rows))] static class RowsContracts { public static int Last(int[] a) { Spec.Ensures<int>(r => r >= FLOOR); return FLOOR; } }";
            Write("contracts/1/Rows.cs", stub.Replace("FLOOR", "0"));
            Write("contracts/2/Rows.cs", stub.Replace("FLOOR", "-1"));
            foreach (var version in new[] { "1", "2" })
            {
                File.SetLastWriteTimeUtc(Path.Combine(_dir, "contracts", version, "Rows.cs"), new DateTime(2020, 1, 1, 0, 0, 0, DateTimeKind.Utc));
            }
            var output = Path.GetDirectoryName(typeof(Solutions).Assembly.Location);
            Write("App/App.csproj", Project("<PropertyGroup><Contracts Condition=\"'$(Contracts)' == ''\">1</Contracts><DefineConstants>$(DefineConstants);$(More)</DefineConstants></PropertyGroup>" +
                "<ItemGroup><Compile Include=\"../contracts/$(Contracts)/Rows.cs\" /><ProjectReference Include=\"../Lib/Lib.csproj\" />" +
                $"<Reference Include=\"{typeof(CsVerify.Spec).Assembly.Location}\" /></ItemGroup><Import Project=\"{output}/build/CsVerify.Verifier.targets\" />"));
            Write("App/Uses.cs", @"using CsVerify;
namespace App;
public static class Uses
{
    public static int Last(int[] a) { Spec.Ensures<int>(r => r >= 0); return Lib.Rows.Last(a); }
#if MORE
    public static int First(int[] a) => a[0];
#endif
}");
            void Verifies(string summary, params string[] options)
            {
                var (exit, text) = Dotnet(options.Prepend("-nodeReuse:false").Prepend("-p:CsVerifyEnabled=true").Prepend("App").Prepend("build").ToArray());
                Assert.True((exit == 0) == !(summary ?? "").Contains("CSV"), text);
                if (summary == null)
                {
                    Assert.DoesNotContain("csverify:", text);
                }
                else
                {
                    Assert.Contains(summary, text);
                }
            }
            Verifies("csverify: 1 of 1 methods verified");
            Verifies(null);
            // another version of the package, and a failure isn't forgotten
            Verifies("error CSV1002", "-p:Contracts=2");
            Verifies("error CSV1002", "-p:Contracts=2");
            Verifies("csverify: 1 of 1 methods verified");
            // a symbol, an option
            Verifies("error CSV1003", "-p:More=MORE");
            Verifies("checks: null", "-p:CsVerifyArgs=--checks null");
            Verifies("csverify: 1 of 1 methods verified");
            Verifies(null);
            // a file of the same path put back from a copy, older than the run
            Write("contracts/1/Rows.cs", stub.Replace("FLOOR", "-1"));
            File.SetLastWriteTimeUtc(Path.Combine(_dir, "contracts", "1", "Rows.cs"), new DateTime(2019, 1, 1, 0, 0, 0, DateTimeKind.Utc));
            Verifies("error CSV1002");
        }

        [Fact]
        public void ABuildsErrors_AreAtTheCode_AndSayWhyNothingIsVerified()
        {
            var output = Path.GetDirectoryName(typeof(Solutions).Assembly.Location);
            Write("App/App.csproj", Project($"<ItemGroup><Reference Include=\"{typeof(CsVerify.Spec).Assembly.Location}\" /></ItemGroup>" +
                $"<Import Project=\"{output}/build/CsVerify.Verifier.targets\" />" +
                "<Target Name=\"Next\" AfterTargets=\"CsVerify\"><Message Importance=\"high\" Text=\"what follows ran\" /></Target>"));
            // (a call on two lines: its error on one, from the call's start to its end)
            Write("App/Uses.cs", @"using CsVerify;
namespace App;
public static class Uses
{
    static int Half(int n) { Spec.Requires(n > 0); return n / 2; }
    public static int Use(int m)
    {
        return Half(
            m);
    }
}");
            string Fails(params string[] options)
            {
                var (exit, text) = Dotnet(options.Prepend("-nodeReuse:false").Prepend("-tl:off").Prepend("-p:CsVerifyEnabled=true").Prepend("App").Prepend("build").ToArray());
                Assert.True(exit == 1, text);
                Assert.DoesNotContain("MSB3073", text);
                Assert.DoesNotContain("what follows ran", text);
                return text;
            }
            // (and again: a failed run isn't up to date)
            for (int i = 0; i < 2; i++)
            {
                var text = Fails();
                Assert.Contains(Path.Combine("App", "Uses.cs") + "(8,16,9,15): error CSV1001: 'Half( m)'", text);
                Assert.Contains("App.csproj : error CSV1000: App is not verified: the verifier's other errors say where in the code", text);
            }
            // the verifier doesn't verify: the error is what it says, or what dotnet says of a tool that isn't installed
            var unknown = Fails("-p:CsVerifyArgs=--nope");
            Assert.Contains("failed with exit code 2: csverify: unknown option --nope", unknown);
            var missing = Fails("-p:CsVerifyCommand=dotnet csverify-not-installed");
            Assert.Contains("error CSV1000: App is not verified: 'dotnet csverify-not-installed' failed with exit code 1 (install the tool: dotnet tool install dotnet-csverify): ", missing);
            missing = Fails("-p:CsVerifyCommand=dotnet csverify-not-installed", "-p:CsVerifyErase=true");
            Assert.Contains("error CSV1000: App's proofs are not erased: 'dotnet csverify-not-installed' failed", missing);
            // from the command line: where it starts, on one line too
            var (code, printed) = Run("App/Uses.cs");
            Assert.True(code == 1, printed);
            Assert.Contains("Uses.cs(8,16): error CSV1001: 'Half( m)'", printed);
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

        private (int exit, string output) Run(params string[] args) => Dotnet(args.Prepend(typeof(Solutions).Assembly.Location).ToArray());

        private (int exit, string output) Dotnet(params string[] args)
        {
            var start = new ProcessStartInfo("dotnet") { WorkingDirectory = _dir, RedirectStandardOutput = true, RedirectStandardError = true };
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
