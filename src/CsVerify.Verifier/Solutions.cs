using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;

namespace CsVerify.Verifier
{
    /// <summary>The build of a solution or project given to csverify failed: its errors are printed, and nothing is verified.</summary>
    public sealed class BuildFailedException : Exception
    {
        public BuildFailedException(string message) : base(message)
        {
        }
    }

    /// <summary>
    /// A solution or a project on the command line: built, with each of its projects writing the
    /// arguments the verifier needs for it (build/CsVerify.Solution.targets): its sources, references and generators,
    /// as the compiler is given them.
    /// </summary>
    public static class Solutions
    {
        private static readonly string[] SolutionExtensions = { ".slnx", ".sln", ".slnf" };

        public static bool IsSolution(string path) => SolutionExtensions.Contains(Path.GetExtension(path), StringComparer.OrdinalIgnoreCase);

        public static bool IsSolutionOrProject(string path) =>
            IsSolution(path) || string.Equals(Path.GetExtension(path), ".csproj", StringComparison.OrdinalIgnoreCase);

        /// <summary>Builds a solution or project; the verifier's arguments for each project of it to verify, in the order of their names.</summary>
        public static List<List<string>> ProjectArguments(string path)
        {
            if (!File.Exists(path))
            {
                throw new FileNotFoundException("no such file: " + path);
            }
            var collected = Directory.CreateTempSubdirectory("csverify-").FullName;
            try
            {
                Build(Path.GetFullPath(path), collected);
                var projects = Directory.GetFiles(collected, "*.rsp").OrderBy(f => f, StringComparer.Ordinal).Select(ArgumentsOf).ToList();
                if (projects.Count == 0)
                {
                    throw new ArgumentException($"{path}: no C# project to verify (test projects and those that set CsVerifyExclude are left out)");
                }
                return projects;
            }
            finally
            {
                Directory.Delete(collected, recursive: true);
            }
        }

        private static List<string> ArgumentsOf(string file)
        {
            var args = ResponseFile.Expand(new[] { "@" + file }).ToList();
            var own = Path.ChangeExtension(file, ".args");
            if (File.Exists(own))
            {
                args.AddRange(SplitCommandLine(File.ReadAllText(own)));
            }
            return args;
        }

        /// <summary>A command line's arguments: separated by white space, but in quotes.</summary>
        internal static IEnumerable<string> SplitCommandLine(string text) =>
            Regex.Matches(text, "(?:\"[^\"]*\"|[^\\s\"])+").Select(m => m.Value.Replace("\"", ""));

        private static void Build(string path, string collected)
        {
            var host = Environment.ProcessPath;
            var start = new ProcessStartInfo(Path.GetFileNameWithoutExtension(host) == "dotnet" ? host : "dotnet") { UseShellExecute = false };
            foreach (var a in new[]
            {
                // (as dotnet build does, without its summary)
                "msbuild", path, "-restore", "-nologo", "-v:q", "-clp:ErrorsOnly;NoSummary", "-tl:off",
                // (no build node outlives the build, holding this process's output open)
                "-nodeReuse:false",
                "-p:CustomAfterMicrosoftCommonTargets=" + Path.Combine(AppContext.BaseDirectory, "build", "CsVerify.Solution.targets"),
                "-p:CsVerifyCollect=" + collected,
                // the build only builds: the program itself, not the erased one
                "-p:CsVerifyEnabled=false", "-p:CsVerifyErase=false", "-p:CsVerifyChecked=false"
            })
            {
                start.ArgumentList.Add(a);
            }
            // what the dotnet command that runs this process may have set for its own MSBuild
            foreach (var v in new[] { "MSBuildSDKsPath", "MSBuildExtensionsPath", "MSBUILD_EXE_PATH" })
            {
                start.Environment.Remove(v);
            }
            using var build = Process.Start(start);
            build.WaitForExit();
            if (build.ExitCode != 0)
            {
                throw new BuildFailedException($"{path} doesn't build; nothing verified");
            }
        }
    }
}
