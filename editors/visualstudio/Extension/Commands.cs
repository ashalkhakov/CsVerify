using Microsoft.VisualStudio.Extensibility;
using Microsoft.VisualStudio.Extensibility.Commands;
using Microsoft.VisualStudio.Extensibility.Shell;
using Microsoft.VisualStudio.ProjectSystem.Query;

namespace CsVerify.VisualStudio;

internal static class Menus
{
    // (Solution Explorer's context menus, by the groups Visual Studio's own commands are in)
    private static readonly Guid Shell = new("{d309f791-903f-11d0-9efc-00a0c911004f}");
    internal static CommandPlacement OnProject => CommandPlacement.VsctParent(Shell, id: 518, priority: 0);
    internal static CommandPlacement OnSolution => CommandPlacement.VsctParent(Shell, id: 537, priority: 0);

    [VisualStudioContribution]
    public static MenuConfiguration CsVerify => new("CsVerify")
    {
        Placements = [CommandPlacement.KnownPlacements.ExtensionsMenu],
        Children =
        [
            MenuChild.Command<VerifyProjectCommand>(),
            MenuChild.Command<VerifySolutionCommand>(),
            MenuChild.Command<ClearCommand>(),
        ],
    };
}

[VisualStudioContribution]
internal class VerifyProjectCommand(VisualStudioExtensibility extensibility, Verifier verifier) : Command(extensibility)
{
    public override CommandConfiguration CommandConfiguration => new("Verify Project with CsVerify")
    {
        Placements = [Menus.OnProject],
        EnabledWhen = ActivationConstraint.SolutionState(SolutionState.Exists),
    };

    public override async Task ExecuteCommandAsync(IClientContext context, CancellationToken cancellationToken)
    {
        string? project = (await context.GetActiveProjectAsync(p => p.With(x => x.Path), cancellationToken))?.Path;
        if (project == null && await context.GetActiveTextViewAsync(cancellationToken) is { } view && view.Document.Uri.IsFile)
            project = Build.ProjectOf(view.Document.Uri.LocalPath);
        if (project == null || !project.EndsWith(".csproj", StringComparison.OrdinalIgnoreCase))
        {
            await Extensibility.Shell().ShowPromptAsync("Select a C# project, or a file of one, to verify.", PromptOptions.OK, cancellationToken);
            return;
        }
        await verifier.VerifyAsync(project, cancellationToken);
    }
}

[VisualStudioContribution]
internal class VerifySolutionCommand(VisualStudioExtensibility extensibility, Verifier verifier) : Command(extensibility)
{
    public override CommandConfiguration CommandConfiguration => new("Verify Solution with CsVerify")
    {
        Placements = [Menus.OnSolution],
        EnabledWhen = ActivationConstraint.SolutionState(SolutionState.Exists),
    };

    public override async Task ExecuteCommandAsync(IClientContext context, CancellationToken cancellationToken)
    {
        var solutions = await Extensibility.Workspaces().QuerySolutionAsync(s => s.With(x => x.Path), cancellationToken);
        string? path = solutions.FirstOrDefault()?.Path;
        if (string.IsNullOrEmpty(path) || !File.Exists(path))
        {
            await Extensibility.Shell().ShowPromptAsync("Save the solution to verify it.", PromptOptions.OK, cancellationToken);
            return;
        }
        await verifier.VerifyAsync(path, cancellationToken);
    }
}

[VisualStudioContribution]
internal class ClearCommand(VisualStudioExtensibility extensibility, Verifier verifier) : Command(extensibility)
{
    public override CommandConfiguration CommandConfiguration => new("Clear CsVerify Diagnostics");

    public override Task ExecuteCommandAsync(IClientContext context, CancellationToken cancellationToken) =>
        verifier.ClearAsync(cancellationToken);
}
