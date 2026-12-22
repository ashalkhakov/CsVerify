// A project's or a solution's build with the verifier (CsVerifyEnabled=true), as a process, and the project a source
// file belongs to. As the VS Code extension does it (editors/vscode/src/build.ts).

using System.ComponentModel;
using System.Diagnostics;
using System.Text;

namespace CsVerify.VisualStudio;

internal static class Build
{
    /// <summary>The nearest .csproj in the file's folder or a folder above it; the first by name.</summary>
    public static string? ProjectOf(string file)
    {
        for (string? dir = Path.GetDirectoryName(Path.GetFullPath(file)); dir != null; dir = Path.GetDirectoryName(dir))
        {
            try
            {
                string? project = Directory.EnumerateFiles(dir, "*.csproj").Order(StringComparer.Ordinal).FirstOrDefault();
                if (project != null)
                    return project;
            }
            catch (Exception e) when (e is IOException or UnauthorizedAccessException)
            {
                // (a folder that can't be read: go on up)
            }
        }
        return null;
    }

    /// <summary>
    /// The arguments of the build: the project's own targets verify it, with its options, its tool and its cache. The
    /// extra ones are as the user wrote them, quotes and all.
    /// </summary>
    public static string Arguments(string target, string extra) =>
        // (no terminal logger, whose output isn't lines; no node left running when it's done; the errors once)
        ($"build \"{target}\" -p:CsVerifyEnabled=true -tl:off -nologo -v:m -clp:NoSummary -nodeReuse:false " + extra).TrimEnd();

    /// <summary>
    /// Whether the project's build reached the verifier's targets: they write csverify.inputs in obj/ (under its
    /// configuration and framework) when the project is to be verified, so a project without the CsVerify package has none.
    /// </summary>
    public static bool UsesCsVerify(string project)
    {
        string obj = Path.Combine(Path.GetDirectoryName(project)!, "obj");
        try
        {
            return Directory.Exists(obj) && Directory.EnumerateFiles(obj, "csverify.inputs",
                new EnumerationOptions { RecurseSubdirectories = true, MaxRecursionDepth = 3, IgnoreInaccessible = true }).Any();
        }
        catch (IOException)
        {
            return false;
        }
    }

    /// <summary>
    /// Runs the build to its end; its output (stdout and stderr, as the lines came) and its exit code, -1 when it can't be
    /// started. Cancelled, its processes are stopped.
    /// </summary>
    public static async Task<(string Output, int ExitCode)> RunAsync(string dotnet, string target, string extra,
        Action<string> onLine, CancellationToken cancel)
    {
        var start = new ProcessStartInfo(dotnet, Arguments(target, extra))
        {
            WorkingDirectory = Path.GetDirectoryName(target)!,
            UseShellExecute = false,
            CreateNoWindow = true,
            RedirectStandardOutput = true,
            RedirectStandardError = true,
            StandardOutputEncoding = Encoding.UTF8,
            StandardErrorEncoding = Encoding.UTF8,
        };
        var output = new StringBuilder();
        void Take(string? line)
        {
            if (line == null)
                return;
            lock (output)
            {
                output.Append(line).Append('\n');
                onLine(line);
            }
        }
        using var process = new Process { StartInfo = start };
        process.OutputDataReceived += (_, e) => Take(e.Data);
        process.ErrorDataReceived += (_, e) => Take(e.Data);
        try
        {
            process.Start();
        }
        catch (Win32Exception e)
        {
            Take($"{dotnet}: {e.Message}");
            return (output.ToString(), -1);
        }
        process.BeginOutputReadLine();
        process.BeginErrorReadLine();
        try
        {
            await process.WaitForExitAsync(cancel).ConfigureAwait(false);
        }
        catch (OperationCanceledException)
        {
            process.Kill(entireProcessTree: true);
            throw;
        }
        return (output.ToString(), process.ExitCode);
    }
}
