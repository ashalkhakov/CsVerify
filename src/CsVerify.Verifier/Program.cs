using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

namespace CsVerify.Verifier
{
    public static class Program
    {
        private const string Usage = @"usage: csverify [options] <file.cs | directory | solution.slnx | project.csproj | @paths.rsp>...

Verifies CsVerify specifications (Spec.Requires/Ensures/Invariant/Decreases/Assert, lemmas, views) with Z3.
Directories are searched recursively for .cs files (bin/ and obj/ are skipped). A solution (.slnx, .sln, .slnf) or a
.csproj is built, and each of its projects verified with its references, but test projects and those that set
CsVerifyExclude; a project's own CsVerifyArgs apply, then the options given here.

options:
  --no-overflow       treat every integer as mathematical (unsound where code can overflow); by default
                      run-time arithmetic is C#'s: overflow is reported unless checked (throws) or
                      unchecked (wraps on purpose)
  --nullable <ctx>    nullable context: enable (default), disable, annotations, warnings; only
                      non-nullable reference types are known not to be null
  --timeout <ms>      per-query Z3 timeout (default 10000)
  --method-budget <ms> the most one method may take (all rounds); past it, the rest is not verified (default: none)
  --cores <n>         solvers run side by side (default: one a core, at most one per 4 GB of memory)
  --z3 <path>         Z3 executable (default: CSVERIFY_Z3, then PATH)
  --cache <file>      keep the methods proved in this file, and don't prove one again while nothing its proof
                      depends on has changed (the MSBuild target keeps it in obj/)
  --boogie-out <file> write the Boogie program it verifies
  --nonlinear-arithmetic  let the solver reason about products of two variables and quotients by one itself
                      (default: its arithmetic is linear, and a proof states the nonlinear facts it needs, Arith's lemmas)
  --assembly-name <name>  the program's assembly name (the project's, which the MSBuild target passes), so
                      that the internals InternalsVisibleTo grants it are visible
  -d <SYMBOL>         extra preprocessor symbol, or a list as DefineConstants has it (CSVERIFY_SPEC is always
                      defined): the program's; a referenced project has those its build describes
  -r <assembly.dll>   extra metadata reference
  -a <analyzer.dll>   run the source generators of this analyzer assembly on the program (generated
                      code is compiled, not verified)
  --analyzer-config <file>  an .editorconfig or .globalconfig the generators read
  --project-reference <file>  a referenced project, as its build describes it (repeatable; the MSBuild target
                      passes them): compiled as a project of its own, which the program's references, so
                      that its code is the program's; called by its contracts, not verified
  --only <text>       verify only the methods whose name (Type.Method, or Outer.Type.Method) contains the
                      text (repeatable); the others are called by their contracts, not verified
  -v                  list every method with its proved obligations, and the library contracts
                      ([ContractsFor] stubs, trusted) the proofs assumed
  --ef-static-model   read an EF Core model from the sources only, without loading the program to ask
                      EF for its own (which runs the contexts' constructors and model configuration)
  --native <file>     a native library the program's packages bring (repeatable; the MSBuild targets
                      pass them): what a database provider loads where EF's model is built
  --checks <kinds>    prove only these kinds of obligation, a comma-separated list of null, linear,
                      bounds, overflow, contracts (or all); the others are assumed, and counted.
                      Within a profile an unsupported construct is a warning, its value unknown, and
                      a method not verified (CSV1902) a warning too, counted
  --each              verify each argument as a program of its own (a comma joins paths into one), and
                      combine the results: for programs that cannot be compiled together
  --library-report    after the results, rank what the failures come from: library members without
                      contracts (by the failures they cause, and their calls), methods without
                      postconditions, loops without invariants; and the failures by kind, the
                      unsupported constructs and the unknown values
  -h, --help          this text

       csverify erase --out <dir> ...   writes the program with every proof erased (csverify erase -h)
       csverify spec --out <file> ...   writes a library's contracts as an assembly of their own (csverify spec -h)";

        /// <summary>
        /// Whether diagnostics are printed for MSBuild, with the end of the code they are about, in UTF-8: its targets ask for it. (By
        /// the environment, not an option: the package's targets may run an older tool, which would refuse the option)
        /// </summary>
        private static bool WithEnds => Environment.GetEnvironmentVariable("CSVERIFY_ERROR_END") == "1";

        /// <summary>The colours the console had when the run began (Windows, where they are the console's own state).</summary>
        private static (ConsoleColor text, ConsoleColor back)? _colors;

        /// <summary>
        /// The console's colours as they were. The build of a solution, and a program's own start that is run for its
        /// database model, write to the same console, and may leave it red for what csverify writes next.
        /// </summary>
        private static void RestoreColors()
        {
            try
            {
                if (_colors is var (text, back))
                {
                    if (Console.ForegroundColor != text || Console.BackgroundColor != back)
                    {
                        (Console.ForegroundColor, Console.BackgroundColor) = (text, back);
                    }
                }
                else
                {
                    Console.ResetColor();
                }
            }
            catch (IOException)
            {
                // (no console)
            }
        }

        private static TextWriter Utf8(Stream to) => TextWriter.Synchronized(new StreamWriter(to, new System.Text.UTF8Encoding(encoderShouldEmitUTF8Identifier: false)) { AutoFlush = true });

        public static int Main(string[] args)
        {
            if (OperatingSystem.IsWindows())
            {
                _colors = (Console.ForegroundColor, Console.BackgroundColor);
            }
            // (read by MSBuild, as UTF-8: the console's code page on Windows may lack a path's letters. The writers', not
            // Console.OutputEncoding, which would change the code page of the console the build runs in)
            if (WithEnds)
            {
                Console.SetOut(Utf8(Console.OpenStandardOutput()));
                Console.SetError(Utf8(Console.OpenStandardError()));
            }
            if (args.Length > 0 && args[0] == "erase")
            {
                return Erase(ResponseFile.Expand(args.Skip(1)).ToList());
            }
            if (args.Length > 0 && args[0] == "spec")
            {
                return WriteSpec(ResponseFile.Expand(args.Skip(1)).ToList());
            }
            // @file.rsp: a path, or an option and its value, per line (what the MSBuild target passes)
            args = ResponseFile.Expand(args).ToArray();
            try
            {
                var given = new Arguments();
                given.Parse(args);
                if (given.Help)
                {
                    Console.WriteLine(Usage);
                    return 0;
                }
                if (given.Inputs.Count == 0)
                {
                    Console.Error.WriteLine(Usage);
                    return 2;
                }

                var results = new List<VerificationResult>();
                foreach (var solution in given.Inputs.Where(Solutions.IsSolutionOrProject))
                {
                    foreach (var arguments in Solutions.ProjectArguments(solution))
                    {
                        // the project's options, then those given here
                        var project = new Arguments();
                        project.Parse(arguments);
                        var sources = project.Inputs.ToList();
                        project.Parse(args);
                        RestoreColors();
                        Console.WriteLine("csverify: verifying " + project.Options.AssemblyName);
                        results.Add(Verify(sources, project.Options));
                    }
                }
                var inputs = given.Inputs.Where(i => !Solutions.IsSolutionOrProject(i)).ToList();
                var programs = given.Each
                    ? inputs.Select(i => i.Split(',', StringSplitOptions.RemoveEmptyEntries)).ToList()
                    : inputs.Count > 0 ? new List<string[]> { inputs.ToArray() } : new List<string[]>();
                results.AddRange(programs.Select(p => Verify(p, given.Options)));
                var result = VerificationResult.Combine(results);
                var options = given.Options;

                RestoreColors();
                foreach (var d in result.Diagnostics)
                {
                    Console.WriteLine(d.Format(WithEnds));
                }
                if (given.Verbose)
                {
                    foreach (var m in result.Methods)
                    {
                        Console.WriteLine($"  {(m.Verified ? "ok  " : "FAIL")} {m.Name}: {m.Proved}/{m.Obligations} obligations proved, {(m.Cached ? "cached" : $"{m.Milliseconds / 1000.0:0.0} s")}");
                    }
                }
                // the stub contracts the proofs relied on: trusted, not proved
                if (given.Verbose)
                {
                    foreach (var a in result.Assumptions)
                    {
                        Console.WriteLine($"  assumed {a}");
                    }
                    Console.WriteLine("  time: " + string.Join(", ", result.Phases.Select(p => $"{p.phase} {p.ms / 1000.0:0.0} s")));
                }
                int failed = result.Methods.Count(m => !m.Verified);
                Console.WriteLine(result.CompilationErrors.Count > 0 && result.Methods.Count == 0
                    ? $"csverify: {result.CompilationErrors.Count} compilation error(s); nothing verified"
                    : $"csverify: {result.Methods.Count - failed} of {result.Methods.Count} methods verified, " +
                      $"{result.Methods.Sum(m => m.Proved)}/{result.Methods.Sum(m => m.Obligations)} obligations proved" +
                      (result.Assumptions.Count > 0 ? $", {result.Assumptions.Count} library contract(s) assumed" : "") +
                      (result.CompilationErrors.Count > 0 ? $"; {result.CompilationErrors.Count} compilation error(s), whose programs are not verified" : "") +
                      (options.CheckKinds != null ? $"; checks: {string.Join(",", Checks.All.Where(options.CheckKinds.Contains))}" +
                                                    $", {result.Methods.Sum(m => m.AssumedObligations)} obligation(s) outside them assumed" +
                                                    $", {result.Methods.Sum(m => m.Unmodeled)} construct(s) not modeled" +
                                                    $", {result.Methods.Count(m => m.NotVerified)} method(s) not verified" : ""));
                if (given.LibraryReport && result.CompilationErrors.Count == 0)
                {
                    Console.WriteLine();
                    Console.Write(LibraryReport.Render(result));
                }
                return result.Success ? 0 : 1;
            }
            catch (BuildFailedException e)
            {
                Console.Error.WriteLine("csverify: " + e.Message);
                return 1;
            }
            catch (Exception e) when (e is ArgumentException || e is FileNotFoundException || e is DirectoryNotFoundException || e is FormatException)
            {
                Console.Error.WriteLine("csverify: " + (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") != null ? e.ToString() : e.Message));
                return 2;
            }
        }

        private static VerificationResult Verify(IEnumerable<string> inputs, VerifierOptions options)
        {
            if (options.Cores == 0)
            {
                options.Cores = Boogie.BoogieRunner.DefaultCores;
            }
            return Engine.VerifyFiles(inputs.SelectMany(Expand).Distinct().ToList(), options);
        }

        /// <summary>The verifier's arguments: the command line's, or a project's of a solution.</summary>
        private sealed class Arguments
        {
            public readonly VerifierOptions Options = new VerifierOptions();
            public readonly List<string> Inputs = new List<string>();
            public bool Verbose, LibraryReport, Each, Help;

            /// <summary>Adds these arguments to those parsed before: a later value of an option replaces an earlier one's.</summary>
            public void Parse(IReadOnlyList<string> args)
            {
                for (int i = 0; i < args.Count; i++)
                {
                    switch (args[i])
                    {
                        case "--overflow":
                            Options.CheckOverflow = true;
                            break; // the default // the default
                        case "--no-overflow":
                            Options.CheckOverflow = false;
                            break;
                        case "--nullable":
                            Options.Nullable = (Microsoft.CodeAnalysis.NullableContextOptions)Enum.Parse(typeof(Microsoft.CodeAnalysis.NullableContextOptions), args[++i], ignoreCase: true);
                            break;
                        case "--timeout":
                            Options.TimeoutMs = int.Parse(args[++i]);
                            break;
                        case "--nonlinear-arithmetic":
                            Options.NonlinearArithmetic = true;
                            break;
                        case "--method-budget":
                            Options.MethodBudgetMs = int.Parse(args[++i]);
                            break;
                        case "--cores":
                            Options.Cores = int.Parse(args[++i]);
                            break;
                        case "--z3":
                            Options.Z3Path = args[++i];
                            break;
                        case "--cache":
                            Options.CachePath = args[++i];
                            break;
                        case "--boogie-out":
                            Options.BoogieOut = args[++i];
                            break;
                        case "--assembly-name":
                            Options.AssemblyName = args[++i];
                            break;
                        case "-d":
                            Options.AddDefine(args[++i]);
                            break;
                        case "-r":
                            Options.AddReference(args[++i]);
                            break;
                        case "--native":
                            Options.NativeLibraries.Add(args[++i]);
                            break;
                        case "-a":
                            Options.Analyzers.Add(args[++i]);
                            break;
                        case "--project-reference":
                            Options.ProjectReferences.Add(ProjectReference.Read(args[++i]));
                            break;
                        case "--analyzer-config":
                            Options.AnalyzerConfigs.Add(args[++i]);
                            break;
                        case "--only":
                            Options.AddOnly(args[++i]);
                            break;
                        case "-v":
                            Verbose = true;
                            break;
                        case "--library-report":
                            LibraryReport = true;
                            break;
                        case "--each":
                            Each = true;
                            break;
                        case "--ef-static-model":
                            Options.EfStaticModel = true;
                            break;
                        case "--checks":
                            Options.CheckKinds = Checks.Parse(args[++i]);
                            break;
                        case "-h": case "--help":
                            Help = true;
                            break;
                        default:
                            if (args[i].StartsWith("-"))
                            {
                                throw new ArgumentException("unknown option " + args[i]);
                            }
                            Inputs.Add(args[i]);
                            break;
                    }
                }
            }
        }

        private const string SpecUsage = @"usage: csverify spec --out <Library.Spec.dll> --library <Library.dll> --csverify <CsVerify.Spec.dll> --assembly-name <Library> [verifier options] <file.cs | directory | @paths.rsp>...

Writes a library's spec assembly: the contracts of its public members, from its sources, as [ContractsFor] stubs over
its assembly, for the programs that use it without its sources. Its source is written beside it (Library.Spec.cs). A
contract that can't be said in public terms is left out, with a warning (CSV1038). Nothing is verified: the library's
own verification does that. The MSBuild target runs this for a project that sets CsVerifySpecAssembly.";

        private static int WriteSpec(List<string> args)
        {
            try
            {
                string output = null, library = null, csverify = null;
                var rest = new List<string>();
                for (int i = 0; i < args.Count; i++)
                {
                    switch (args[i])
                    {
                        case "--out":
                            output = args[++i];
                            break;
                        case "--library":
                            library = args[++i];
                            break;
                        case "--csverify":
                            csverify = args[++i];
                            break;
                        default:
                            rest.Add(args[i]);
                            break;
                    }
                }
                var given = new Arguments();
                given.Parse(rest);
                if (given.Help)
                {
                    Console.WriteLine(SpecUsage);
                    return 0;
                }
                if (output == null || library == null || csverify == null || given.Inputs.Count == 0)
                {
                    Console.Error.WriteLine(SpecUsage);
                    return 2;
                }
                if (!given.Options.CheckOverflow)
                {
                    throw new ArgumentException("--no-overflow: what is proved of mathematical integers isn't so of the library's, and its users would rely on it");
                }
                var result = Engine.WriteSpecAssembly(given.Inputs.SelectMany(Expand).Distinct().Select(f => (f, File.ReadAllText(f))), given.Options, library, csverify, output);
                foreach (var d in result.Errors.Concat(result.LeftOut))
                {
                    Console.WriteLine(d.Format(WithEnds));
                }
                Console.WriteLine(result.Errors.Count > 0
                    ? $"csverify spec: {result.Errors.Count} compilation error(s); nothing written"
                    : $"csverify spec: {output}: the contracts of {result.Members.Count} member(s)" + (result.LeftOut.Count > 0 ? $"; {result.LeftOut.Count} left out" : ""));
                return result.Errors.Count > 0 ? 1 : 0;
            }
            catch (Exception e) when (e is ArgumentException || e is IOException || e is FormatException || e is UnauthorizedAccessException)
            {
                Console.Error.WriteLine("csverify: " + e.Message);
                return 2;
            }
        }

        private const string EraseUsage = @"usage: csverify erase --out <dir> [--checked] [--assembly-name <name>] [-r <reference.dll>]... [-a <analyzer.dll>]... [--analyzer-config <file>]... [-d <symbol>]... <file.cs | directory | @paths.rsp>...

Writes the program with all proofs erased (specifications, lemmas, ghost parameters, views) to <dir>, plus the
erased CsVerify runtime under <dir>/CsVerify.Runtime, and checks that it compiles without CsVerify: if it does
not, run-time code depends on ghost code (CSV2001). With -r, those references (minus the CsVerify assembly) are
used for the check; without, the shared framework. With -a, the source generators of those analyzer assemblies
run on the program and on the erased one (what they generate is not written: the compiler generates it again).

--checked   a checked build: the specifications that can run are kept as run-time checks (preconditions,
            postconditions, assertions, loop invariants, lock invariants, [Atomic] steps, lock levels), which
            throw SpecificationFailedException, or do what CsVerify.Checked.Failed says (docs/erasure.md).
--assembly-name <name>  the program's assembly name (the project's), so that the internals InternalsVisibleTo
            grants it are visible";

        private static int Erase(List<string> args)
        {
            string outDir = null;
            var references = new List<string>();
            var defines = new List<string>();
            var analyzers = new List<string>();
            var analyzerConfigs = new List<string>();
            var inputs = new List<string>();
            bool checkedBuild = false;
            string assemblyName = null;
            try
            {
                for (int i = 0; i < args.Count; i++)
                {
                    switch (args[i])
                    {
                        case "--out":
                            outDir = args[++i];
                            break;
                        case "--checked":
                            checkedBuild = true;
                            break;
                        case "--assembly-name":
                            assemblyName = args[++i];
                            break;
                        case "-r":
                            references.Add(args[++i]);
                            break;
                        // (the verifier's, for EF's model: nothing of the sources)
                        case "--native":
                            i++;
                            break;
                        case "-a":
                            analyzers.Add(args[++i]);
                            break;
                        case "--analyzer-config":
                            analyzerConfigs.Add(args[++i]);
                            break;
                        case "-d":
                            defines.AddRange(PreprocessorSymbols.Split(args[++i]));
                            break;
                        case "-h": case "--help":
                            Console.WriteLine(EraseUsage);
                            return 0;
                        default:
                            if (args[i].StartsWith("-"))
                            {
                                throw new ArgumentException("unknown option " + args[i]);
                            }
                            inputs.Add(args[i]);
                            break;
                    }
                }
                if (outDir == null || inputs.Count == 0)
                {
                    Console.Error.WriteLine(EraseUsage);
                    return 2;
                }
                var files = inputs.SelectMany(Expand).Distinct().ToList();
                var result = Erasure.Erase(files.Select(f => (f, File.ReadAllText(f))), references, defines, checkedBuild, analyzers, analyzerConfigs, assemblyName);
                if (Directory.Exists(outDir))
                {
                    Directory.Delete(outDir, recursive: true);
                }
                foreach (var f in result.Files)
                {
                    var path = Path.Combine(outDir, f.OutputName);
                    Directory.CreateDirectory(Path.GetDirectoryName(path));
                    File.WriteAllText(path, f.Text);
                }
                foreach (var d in result.Errors)
                {
                    Console.WriteLine(d.Format(WithEnds));
                }
                Console.WriteLine(result.Success
                    ? $"csverify erase: {result.Files.Count} files written to {outDir}; the {(checkedBuild ? "checked" : "erased")} program compiles"
                    : $"csverify erase: {result.Errors.Count} error(s)");
                return result.Success ? 0 : 1;
            }
            catch (Exception e) when (e is ArgumentException || e is FileNotFoundException || e is DirectoryNotFoundException || e is IOException)
            {
                Console.Error.WriteLine("csverify: " + e.Message);
                return 2;
            }
        }

        private static IEnumerable<string> Expand(string input)
        {
            // (csverify erase's, or one inside --each's commas: verified, they are built, Solutions.ProjectArguments)
            if (Solutions.IsSolution(input))
            {
                throw new ArgumentException($"{input}: a solution is not a program's sources; dotnet build {input} -p:CsVerifyErase=true erases the proofs of its projects");
            }
            if (input.EndsWith(".csproj", StringComparison.OrdinalIgnoreCase))
            {
                input = Path.GetDirectoryName(Path.GetFullPath(input));
            }
            if (File.Exists(input))
            {
                return new[] { Path.GetFullPath(input) };
            }
            if (!Directory.Exists(input))
            {
                throw new FileNotFoundException("no such file or directory: " + input);
            }
            var sep = Path.DirectorySeparatorChar;
            return Directory.EnumerateFiles(Path.GetFullPath(input), "*.cs", SearchOption.AllDirectories)
                .Where(p => !p.Contains($"{sep}bin{sep}") && !p.Contains($"{sep}obj{sep}"))
                .OrderBy(p => p, StringComparer.Ordinal);
        }
    }
}
