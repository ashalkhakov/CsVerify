// What a build with CsVerifyEnabled=true prints, read: the verifier's diagnostics, in MSBuild's canonical format
// (file(line,col,endLine,endCol): error CSVnnnn: message [project]), and its summary lines. As the VS Code extension
// reads it (editors/vscode/src/output.ts): editors/testdata/build-output.json has the cases both are tested on.

using System.Globalization;
using System.Text.RegularExpressions;

namespace CsVerify.VisualStudio;

/// <summary>1-based, as MSBuild prints them; the end column is the one after the last character.</summary>
internal sealed record SourceRange(int StartLine, int StartColumn, int EndLine, int EndColumn);

/// <summary>A diagnostic of the verifier's.</summary>
/// <param name="File">As printed: absolute in a build; null for one about no file.</param>
/// <param name="Range">Null for one about a whole file (a project's CSV1000).</param>
/// <param name="Project">The project whose build reported it, if the line has it.</param>
internal sealed record Finding(string? File, SourceRange? Range, bool IsError, string Code, string Message, string? Project);

/// <summary>The verifier's part of a build's output.</summary>
/// <param name="Summaries">"4 of 5 methods verified, ...": one a run of the verifier (none where the build didn't verify).</param>
internal sealed partial record BuildOutput(IReadOnlyList<Finding> Findings, IReadOnlyList<string> Summaries)
{
    // (MSBuild's console logger prefixes a node's number, "3>", with several nodes; and suffixes the project, " [x.csproj]",
    // or " [x.csproj::TargetFramework=net10.0]" for one of several target frameworks)
    [GeneratedRegex(@"^\s*(?:\d+>)?(?<file>.*?)(?:\((?<line>\d+)(?:,(?<column>\d+)(?:,(?<endLine>\d+),(?<endColumn>\d+))?)?\))?\s*:\s+(?<severity>error|warning)\s+(?<code>CSV\d+)\s*:\s*(?<message>.*?)(?:\s+\[(?<project>[^\[\]]+?\.[a-z]+proj)(?:::[^\[\]]*)?\])?\s*$",
        RegexOptions.IgnoreCase | RegexOptions.CultureInvariant)]
    private static partial Regex Diagnostic();

    [GeneratedRegex(@"^\s*(?:\d+>)?\s*csverify: (\d+ of \d+ methods verified.*|\d+ compilation error.*)$", RegexOptions.CultureInvariant)]
    private static partial Regex Summary();

    /// <summary>
    /// Whether a diagnostic is the verifier's: its proofs (CSV1001 and on), the project's CSV1000, erasure's CSV2xxx. The
    /// analyzers' (CSV0001 to CSV0999) are the compiler's, which Visual Studio shows as you type.
    /// </summary>
    private static bool IsVerifiers(string code) => int.Parse(code.AsSpan(3), CultureInfo.InvariantCulture) >= 1000;

    public static BuildOutput Parse(string text)
    {
        var findings = new List<Finding>();
        var summaries = new List<string>();
        // (the errors may be repeated at the end; and a project of several target frameworks reports each once a framework)
        var seen = new HashSet<Finding>();
        foreach (string line in text.Split('\n'))
        {
            string l = line.TrimEnd('\r');
            Match s = Summary().Match(l);
            if (s.Success)
            {
                summaries.Add(s.Groups[1].Value);
                continue;
            }
            Match d = Diagnostic().Match(l);
            if (!d.Success || !IsVerifiers(d.Groups["code"].Value))
                continue;
            string file = d.Groups["file"].Value.Trim();
            string project = d.Groups["project"].Value;
            var finding = new Finding(file == "" ? null : file, RangeOf(d),
                d.Groups["severity"].Value.Equals("error", StringComparison.OrdinalIgnoreCase),
                d.Groups["code"].Value, d.Groups["message"].Value, project == "" ? null : project);
            // (once, whichever project's build says it: a file of two projects)
            if (seen.Add(finding with { Project = null }))
                findings.Add(finding);
        }
        return new BuildOutput(findings, summaries);
    }

    private static SourceRange? RangeOf(Match d)
    {
        if (!d.Groups["line"].Success)
            return null;
        int Number(string group, int otherwise) =>
            d.Groups[group].Success ? int.Parse(d.Groups[group].Value, CultureInfo.InvariantCulture) : otherwise;
        int line = Number("line", 1), column = Number("column", 1);
        return new SourceRange(line, column, Number("endLine", line), Number("endColumn", column));
    }
}
