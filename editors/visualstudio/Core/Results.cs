namespace CsVerify.VisualStudio;

/// <summary>
/// The verifier's diagnostics as they stand, by file: a run's take the place of its last ones, and of those another run
/// reported on the same projects (a build verifies the projects its project references too).
/// </summary>
internal sealed class Results
{
    private sealed record Entry(string Run, string Project, string File, Finding Finding);

    private static readonly StringComparer Paths = StringComparer.OrdinalIgnoreCase;
    private List<Entry> _entries = [];

    /// <summary>Takes in a run's diagnostics; the files whose diagnostics may have changed.</summary>
    /// <param name="target">The project or the solution verified; a solution's run replaces everything.</param>
    public IReadOnlyCollection<string> Apply(string target, BuildOutput output)
    {
        string dir = Path.GetDirectoryName(target)!;
        List<Entry> added = [];
        foreach (Finding f in output.Findings)
        {
            // (one about no file is about what was verified)
            string file = f.File == null ? f.Project ?? target : Path.GetFullPath(f.File, dir);
            // (a project's own, CSV1000, has no project after it: it's its file)
            string project = f.Project ?? (file.EndsWith("proj", StringComparison.OrdinalIgnoreCase) ? file : target);
            added.Add(new Entry(target, project, file, f));
        }
        var projects = added.Select(e => e.Project).Append(target).ToHashSet(Paths);
        bool Replaced(Entry e) => !IsProject(target) || Paths.Equals(e.Run, target) || projects.Contains(e.Project);
        var files = _entries.Where(Replaced).Concat(added).Select(e => e.File).ToHashSet(Paths);
        _entries = [.. _entries.Where(e => !Replaced(e)), .. added];
        return files;
    }

    /// <summary>The file's diagnostics, each once.</summary>
    public IReadOnlyList<Finding> On(string file) =>
        [.. _entries.Where(e => Paths.Equals(e.File, file)).Select(e => e.Finding).DistinctBy(f => (f.Range, f.Code, f.Message))];

    /// <summary>Forgets them all; the files they were on.</summary>
    public IReadOnlyCollection<string> Clear()
    {
        var files = _entries.Select(e => e.File).ToHashSet(Paths);
        _entries = [];
        return files;
    }

    private static bool IsProject(string target) => target.EndsWith("proj", StringComparison.OrdinalIgnoreCase);
}
