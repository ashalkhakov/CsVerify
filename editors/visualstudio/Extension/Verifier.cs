using System.Threading.Channels;
using Microsoft.ServiceHub.Framework;
using Microsoft.VisualStudio.Extensibility;
using Microsoft.VisualStudio.Extensibility.Documents;
using Microsoft.VisualStudio.Extensibility.Languages;
using Microsoft.VisualStudio.Extensibility.Shell;
using Microsoft.VisualStudio.ProjectSystem.Query;
using Microsoft.VisualStudio.RpcContracts.DiagnosticManagement;
using Microsoft.VisualStudio.RpcContracts.Documents;
using Range = Microsoft.VisualStudio.RpcContracts.Utilities.Range;

namespace CsVerify.VisualStudio;

/// <summary>Verifies projects and solutions, on a save or a command, and reports what the verifier says to Visual Studio.</summary>
internal sealed class Verifier : IDocumentEventsListener, IDisposable
{
    private readonly Runs<Outcome> _runs;
    private readonly Results _results = new();
    private readonly SemaphoreSlim _reporting = new(1);
    private readonly CancellationTokenSource _closing = new();
    /// <summary>The output pane's lines, in order: a build's come from its process's threads.</summary>
    private readonly Channel<string> _lines = Channel.CreateUnbounded<string>(new() { SingleReader = true });
    // (from StartAsync)
    private VisualStudioExtensibility _extensibility = null!;
    private DiagnosticsReporter _reporter = null!;
    private IDisposable? _documents;
    private ProjectQueryableSpace? _space;
    /// <summary>The solution open (null: none), and how many there were before it. Under _reporting.</summary>
    private string? _solution;
    private int _solutions;
    private bool _closed;

    public Verifier() => _runs = new Runs<Outcome>(RunAsync);

    /// <summary>
    /// Verifies a file's project when it is saved, from now on. (Not given to the constructor: what takes the extensibility
    /// object there is made anew for each command, and what was reported is one for all.)
    /// </summary>
    public async Task StartAsync(VisualStudioExtensibility extensibility, IServiceBroker broker, CancellationToken cancel)
    {
        _extensibility = extensibility;
        _reporter = extensibility.Languages().GetDiagnosticsReporter(nameof(CsVerifyExtension));
        _ = Task.Run(WriteLinesAsync, CancellationToken.None);
        _space = new ProjectQueryableSpace(broker, joinableTaskContext: null);
        _space.QueryableSpaceChanged += SolutionChangedAsync;
        // (no filter: it would be on the whole address, which may end in ?vs-version=4)
        _documents = await extensibility.Documents().SubscribeAsync(this, filterRegex: null, cancel);
    }

    /// <summary>Verifies the project or the solution, and says so if it couldn't be.</summary>
    public async Task VerifyAsync(string target, CancellationToken cancel)
    {
        Outcome outcome = await _runs.RequestAsync(target).WaitAsync(cancel);
        if (outcome.Kind is OutcomeKind.DoesNotBuild or OutcomeKind.NotUsed)
            await _extensibility.Shell().ShowPromptAsync(outcome.Text, PromptOptions.OK, cancel);
    }

    public async Task ClearAsync(CancellationToken cancel)
    {
        await _reporting.WaitAsync(cancel);
        try
        {
            await ClearReportedAsync(cancel);
        }
        finally
        {
            _reporting.Release();
        }
    }

    // (under _reporting)
    private async Task ClearReportedAsync(CancellationToken cancel)
    {
        foreach (string file in _results.Clear())
            await _reporter.ClearDiagnosticsAsync(new Uri(file), cancel);
    }

    /// <summary>A solution's errors go when it is closed. (Visual Studio 2022 removes them itself, 2026 doesn't.)</summary>
    private async Task SolutionChangedAsync(ProjectQueryableSpaceChangedEventArgs e)
    {
        await _reporting.WaitAsync(_closing.Token);
        try
        {
            // (it is also told of what changes in the same one)
            if (string.Equals(e.SolutionPath, _solution, StringComparison.OrdinalIgnoreCase))
                return;
            if (_solution != null)
            {
                _solutions++;
                await ClearReportedAsync(_closing.Token);
            }
            _solution = e.SolutionPath;
            _closed = _solution == null;
        }
        finally
        {
            _reporting.Release();
        }
    }

    /// <summary>
    /// Returns at once: Visual Studio's main thread waits for it, and reading a setting may need that thread (it hung).
    /// </summary>
    public Task SavedAsync(DocumentEventArgs e, CancellationToken cancel)
    {
        if (e.Moniker.IsFile && e.Moniker.LocalPath.EndsWith(".cs", StringComparison.OrdinalIgnoreCase))
            _ = Task.Run(() => SavedAsync(e.Moniker.LocalPath), CancellationToken.None);
        return Task.CompletedTask;
    }

    private async Task SavedAsync(string file)
    {
        if (Build.ProjectOf(file) is not { } project)
            return;
        try
        {
            SettingsExtensibility settings = _extensibility.Settings();
            if (!(await settings.ReadEffectiveValueAsync(SettingDefinitions.VerifyOnSave, _closing.Token)).ValueOrDefault(true))
                return;
            int delay = (await settings.ReadEffectiveValueAsync(SettingDefinitions.Delay, _closing.Token)).ValueOrDefault(500);
            _runs.RequestSoon(project, TimeSpan.FromMilliseconds(delay));
        }
        catch (Exception e) when (e is not OperationCanceledException)
        {
            // (nobody waits for a save's run to hear of it)
            Write($"{project} isn't verified: {e}");
        }
    }

    public Task OpenedAsync(DocumentEventArgs e, CancellationToken cancel) => Task.CompletedTask;
    public Task ClosedAsync(DocumentEventArgs e, CancellationToken cancel) => Task.CompletedTask;
    public Task SavingAsync(DocumentEventArgs e, CancellationToken cancel) => Task.CompletedTask;
    public Task RenamedAsync(RenamedDocumentEventArgs e, CancellationToken cancel) => Task.CompletedTask;
    public Task ShownAsync(DocumentEventArgs e, CancellationToken cancel) => Task.CompletedTask;
    public Task HiddenAsync(DocumentEventArgs e, CancellationToken cancel) => Task.CompletedTask;

    private async Task<Outcome> RunAsync(string target)
    {
        try
        {
            return await VerifyAndReportAsync(target);
        }
        catch (Exception e) when (e is not OperationCanceledException)
        {
            Write($"{target} isn't verified: {e}");
            throw;
        }
    }

    private async Task<Outcome> VerifyAndReportAsync(string target)
    {
        CancellationToken cancel = _closing.Token;
        int solution = Volatile.Read(ref _solutions);
        SettingsExtensibility settings = _extensibility.Settings();
        string dotnet = (await settings.ReadEffectiveValueAsync(SettingDefinitions.DotnetPath, cancel)).ValueOrDefault("dotnet");
        string extra = (await settings.ReadEffectiveValueAsync(SettingDefinitions.BuildArguments, cancel)).ValueOrDefault("");
        dotnet = dotnet == "" ? "dotnet" : dotnet;
        string name = Path.GetFileNameWithoutExtension(target);
        using ProgressReporter progress = await _extensibility.Shell().StartProgressReportingAsync($"CsVerify: verifying {name}", cancel);
        Write($"> {dotnet} {Build.Arguments(target, extra)}");
        (string text, int exitCode) = await Build.RunAsync(dotnet, target, extra, Write, cancel);
        BuildOutput output = BuildOutput.Parse(text);
        Outcome outcome = Outcome.Of(name, exitCode, output, () => Build.UsesCsVerify(target));
        Write($"({outcome.Text}; exit code {exitCode})");
        if (outcome.Kind == OutcomeKind.Verified)
            await ReportAsync(target, output, solution, cancel);
        return outcome;
    }

    private async Task ReportAsync(string target, BuildOutput output, int solution, CancellationToken cancel)
    {
        await _reporting.WaitAsync(cancel);
        try
        {
            // (its solution was closed since the save)
            if (_closed || solution != _solutions)
                return;
            foreach (string file in _results.Apply(target, output))
            {
                var uri = new Uri(file);
                await _reporter.ClearDiagnosticsAsync(uri, cancel);
                DocumentDiagnostic[] diagnostics = [.. _results.On(file).Select(f => DiagnosticOf(uri, f))];
                if (diagnostics.Length > 0)
                    await _reporter.ReportDiagnosticsAsync(diagnostics, cancel);
            }
        }
        finally
        {
            _reporting.Release();
        }
    }

    private static DocumentDiagnostic DiagnosticOf(Uri file, Finding f)
    {
        // (Visual Studio's are 0-based)
        Range range = f.Range is { } r ? new Range(r.StartLine - 1, r.StartColumn - 1, r.EndLine - 1, r.EndColumn - 1) : new Range(0, 0, 0, 0);
        return new DocumentDiagnostic(file, range, f.Message)
        {
            ErrorCode = f.Code,
            Severity = f.IsError ? DiagnosticSeverity.Error : DiagnosticSeverity.Warning,
            ProviderName = "CsVerify",
        };
    }

    private void Write(string line) => _lines.Writer.TryWrite(line);

    private async Task WriteLinesAsync()
    {
        using OutputChannel pane = await _extensibility.Views().Output.CreateOutputChannelAsync("CsVerify", _closing.Token);
        await foreach (string line in _lines.Reader.ReadAllAsync(_closing.Token))
            await pane.WriteLineAsync(line);
    }

    public void Dispose()
    {
        // (the build going on is stopped with Visual Studio)
        _closing.Cancel();
        _documents?.Dispose();
        _space?.Dispose();
        _reporter?.Dispose();
    }
}
