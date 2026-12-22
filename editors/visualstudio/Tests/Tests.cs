using System.Text.Json;
using Xunit;

namespace CsVerify.VisualStudio.Tests;

public class BuildOutputTests
{
    private sealed record Case(string Name, string[] Output, CaseFinding[] Findings, string[] Summaries);
    private sealed record CaseFinding(string? File, SourceRange? Range, string Severity, string Code, string Message);

    private static readonly Case[] Cases = JsonSerializer.Deserialize<Case[]>(
        File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "build-output.json")), JsonSerializerOptions.Web)!;

    public static IEnumerable<object[]> Names => Cases.SelectMany(c => new[] { "\n", "\r\n" }.Select(end => new object[] { c.Name, end }));

    /// <summary>The cases the VS Code extension's reader is tested on too.</summary>
    [Theory, MemberData(nameof(Names))]
    public void ReadsWhatTheVsCodeExtensionReads(string name, string lineEnd)
    {
        Case expected = Cases.Single(c => c.Name == name);
        BuildOutput actual = BuildOutput.Parse(string.Join(lineEnd, expected.Output));
        Assert.Equal(expected.Findings, actual.Findings.Select(f => new CaseFinding(f.File, f.Range, f.IsError ? "error" : "warning", f.Code, f.Message)));
        Assert.Equal(expected.Summaries, actual.Summaries);
    }

    [Fact]
    public void TheProjectWhoseBuildReportedIt()
    {
        BuildOutput output = BuildOutput.Parse(
            "/s/A.cs(1,2,1,3): error CSV1001: x [/s/A.csproj]\n" +
            "/s/A.cs(2,2,2,3): error CSV1001: y [/s/A.csproj::TargetFramework=net10.0]\n" +
            "/s/A.csproj : error CSV1000: z\n");
        Assert.Equal(["/s/A.csproj", "/s/A.csproj", null], output.Findings.Select(f => f.Project));
        Assert.Equal(["x", "y", "z"], output.Findings.Select(f => f.Message));
    }
}

public class OutcomeTests
{
    [Theory]
    [InlineData("  csverify: 3 of 3 methods verified, 4/4 obligations proved", 0, false, "Verified", "App: 3 of 3 methods verified, 4/4 obligations proved")]
    [InlineData("/s/App.csproj : error CSV1000: App is not verified: Z3 isn't found", 1, false, "Verified", "App: not verified")]
    [InlineData("/s/A.cs(1,1): error CS0103: x", 1, true, "DoesNotBuild", null)]
    [InlineData("  App -> App.dll", 0, true, "UpToDate", "App: up to date")]
    [InlineData("  App -> App.dll", 0, false, "NotUsed", null)]
    public void HowARunWent(string output, int exitCode, bool uses, string kind, string? text)
    {
        Outcome outcome = Outcome.Of("App", exitCode, BuildOutput.Parse(output), () => uses);
        Assert.Equal(kind, outcome.Kind.ToString());
        if (text != null)
            Assert.Equal(text, outcome.Text);
    }
}

public class BuildTests : IDisposable
{
    private readonly string _root = Directory.CreateTempSubdirectory("csverify-vs-").FullName;
    public void Dispose() => Directory.Delete(_root, recursive: true);

    private string Write(string text, params string[] path)
    {
        string file = Path.Combine([_root, .. path]);
        Directory.CreateDirectory(Path.GetDirectoryName(file)!);
        File.WriteAllText(file, text);
        return file;
    }

    [Fact]
    public void AFilesProjectIsTheNearest()
    {
        string app = Write("", "App", "App.csproj"), orders = Write("", "App", "Orders", "Orders.csproj");
        Assert.Equal(orders, Build.ProjectOf(Path.Combine(_root, "App", "Orders", "Lines.cs")));
        Assert.Equal(app, Build.ProjectOf(Path.Combine(_root, "App", "Sub", "NotYet", "Calls.cs")));
        Assert.Null(Build.ProjectOf(Path.Combine(_root, "Loose.cs")));
    }

    [Fact]
    public void AProjectUsesCsVerifyOnceItsTargetsRan()
    {
        string app = Write("", "App", "App.csproj");
        Assert.False(Build.UsesCsVerify(app));
        Write("", "App", "obj", "Debug", "net10.0", "csverify.inputs");
        Assert.True(Build.UsesCsVerify(app));
    }

    [Fact]
    public async Task RunsDotnetInTheProjectsFolder()
    {
        // (a project without CsVerify: only that the build runs, quoted path and extra arguments too, and what it prints is read)
        string project = Write("<Project><Target Name=\"Build\"><Message Importance=\"high\" Text=\"$(CsVerifyEnabled) $(Extra) caf&#233; $(MSBuildProjectName)\" /></Target>" +
            "<Target Name=\"Restore\" /></Project>", "with space", "App.csproj");
        List<string> lines = [];
        (string output, int exitCode) = await Build.RunAsync("dotnet", project, "\"-p:Extra=a b\"", lines.Add, default);
        Assert.True(exitCode == 0, output);
        Assert.Contains("true a b café App", output);
        Assert.Equal(output, string.Concat(lines.Select(l => l + "\n")));
    }

    [Fact]
    public async Task ADotnetThatIsntThereIsSaid()
    {
        (string output, int exitCode) = await Build.RunAsync("no-such-dotnet", Write("", "App.csproj"), "", _ => { }, default);
        Assert.Equal(-1, exitCode);
        Assert.StartsWith("no-such-dotnet: ", output);
    }
}

public class ResultsTests
{
    // (rooted on Windows too)
    private static readonly string Root = Path.GetFullPath("/s");
    private static string In(string name) => Path.Combine(Root, name);
    private static Finding Error(string file, string message, string? project) =>
        new(In(file), new SourceRange(1, 1, 1, 2), true, "CSV1001", message, project == null ? null : In(project));
    private static BuildOutput Run(params Finding[] findings) => new(findings, ["1 of 2 methods verified"]);

    [Fact]
    public void ARunReplacesTheProjectsLastOne()
    {
        var results = new Results();
        Assert.Equal([In("A.cs"), In("B.cs")], results.Apply(In("A.csproj"), Run(Error("A.cs", "x", "A.csproj"), Error("B.cs", "y", "A.csproj"))).Order());
        // (B.cs is clean now: its diagnostics are to be cleared)
        Assert.Equal([In("A.cs"), In("B.cs")], results.Apply(In("A.csproj"), Run(Error("A.cs", "z", "A.csproj"))).Order());
        Assert.Equal(["z"], results.On(In("A.cs")).Select(f => f.Message));
        Assert.Empty(results.On(In("B.cs")));
    }

    [Fact]
    public void AnotherProjectsStay()
    {
        var results = new Results();
        results.Apply(In("A.csproj"), Run(Error("A.cs", "x", "A.csproj")));
        Assert.Equal([In("B.cs")], results.Apply(In("B.csproj"), Run(Error("B.cs", "y", "B.csproj"))));
        Assert.Single(results.On(In("A.cs")));
    }

    [Fact]
    public void AReferencedProjectsAreItsOwn()
    {
        var results = new Results();
        // (B references A, and its build stops at A's errors; then A is fixed and verified by itself)
        results.Apply(In("A.csproj"), Run(Error("A.cs", "x", "A.csproj")));
        results.Apply(In("B.csproj"), Run(Error("A.cs", "x", "A.csproj")));
        Assert.Single(results.On(In("A.cs")));
        Assert.Equal([In("A.cs")], results.Apply(In("A.csproj"), Run()));
        Assert.Empty(results.On(In("A.cs")));
    }

    [Fact]
    public void ASolutionsRunReplacesAllAndAProjectsThenItsOwn()
    {
        var results = new Results();
        results.Apply(In("Old.csproj"), Run(Error("Old.cs", "x", "Old.csproj")));
        var project = new Finding(In("A.csproj"), null, true, "CSV1000", "not verified", null);
        results.Apply(In("All.slnx"), Run(Error("A.cs", "a", "A.csproj"), project, Error("B.cs", "b", "B.csproj")));
        Assert.Empty(results.On(In("Old.cs")));
        Assert.Single(results.On(In("A.csproj")));
        results.Apply(In("A.csproj"), Run());
        Assert.Empty(results.On(In("A.cs")));
        Assert.Empty(results.On(In("A.csproj")));
        Assert.Single(results.On(In("B.cs")));
        Assert.Equal([In("B.cs")], results.Clear());
        Assert.Empty(results.On(In("B.cs")));
    }
}

public class RunsTests
{
    [Fact]
    public async Task OneAtATimeAndOneMoreForWhatIsAskedMeanwhile()
    {
        List<string> ran = [];
        var first = new TaskCompletionSource();
        var started = new TaskCompletionSource();
        var runs = new Runs<string>(async target =>
        {
            ran.Add(target);
            started.TrySetResult();
            if (ran.Count == 1)
                await first.Task;
            return target;
        });
        Task a = runs.RequestAsync("A");
        await started.Task;
        Task again = runs.RequestAsync("A"), same = runs.RequestAsync("a"), b = runs.RequestAsync("B");
        Assert.Same(again, same);
        Assert.False(a.IsCompleted);
        first.SetResult();
        await Task.WhenAll(a, again, b);
        Assert.Equal(["A", "A", "B"], ran);
    }

    [Fact]
    public async Task SavesTogetherVerifyOnce()
    {
        List<string> ran = [];
        var done = new TaskCompletionSource();
        var runs = new Runs<string>(target => { ran.Add(target); done.TrySetResult(); return Task.FromResult(target); });
        for (int i = 0; i < 5; i++)
            runs.RequestSoon("A", TimeSpan.FromMilliseconds(200));
        await done.Task;
        await Task.Delay(400);
        Assert.Equal(["A"], ran);
        // (asked for on the command before the delay is over: at once, and not again)
        runs.RequestSoon("A", TimeSpan.FromMilliseconds(200));
        await runs.RequestAsync("A");
        await Task.Delay(400);
        Assert.Equal(["A", "A"], ran);
    }

    [Fact]
    public async Task ARunThatFailsDoesntStopTheNext()
    {
        var runs = new Runs<string>(target => target == "A" ? throw new InvalidOperationException("x") : Task.FromResult(target));
        Task a = runs.RequestAsync("A"), b = runs.RequestAsync("B");
        await Assert.ThrowsAsync<InvalidOperationException>(() => a);
        Assert.Equal("B", await ((Task<string>)b));
    }
}
