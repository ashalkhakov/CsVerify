using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text.RegularExpressions;
using System.Threading.Tasks;
using CsVerify.Verifier;
using CsVerify.Verifier.Boogie;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Xunit;
using Xunit.Abstractions;

namespace CsVerify.Tests.Fuzz
{
    /// <summary>
    /// Runs replayed. A program is run, and what its variables hold after each statement is noted. Then the verifier is asked
    /// to prove, of each such state, that the program is never in it. It must not: an assumption on the way that the run
    /// contradicts is what would prove it, whether the program's result shows it or not. The programs are the grids'
    /// (RuntimeGridTests) and the samples, each of whose methods is called with small arguments of its types.
    /// </summary>
    public class ReplayTests
    {
        private readonly ITestOutputHelper _out;
        public ReplayTests(ITestOutputHelper output) { _out = output; }

        [Theory]
        [InlineData(0)]
        [InlineData(1)]
        [InlineData(2)]
        public void Grids_AreInStatesNotProvedImpossible(int third)
        {
            List<RuntimeGridTests.Probe> Some(List<RuntimeGridTests.Probe> all, int count) => RuntimeGridTests.Sample(all, count);
            var programs = Some(RuntimeGridTests.Writes(), 30).Concat(Some(RuntimeGridTests.Equality(), 25)).Concat(Some(RuntimeGridTests.Promises(), 25))
                .Concat(Some(RuntimeGridTests.Starts(), 25)).Concat(Some(RuntimeGridTests.Filters(), 25)).Concat(Some(RuntimeGridTests.Covariance(), 25))
                .Concat(Some(RuntimeGridTests.Domains(), 25)).Concat(Some(RuntimeGridTests.Nulls(), 40)).Concat(Some(RuntimeGridTests.Reads(), 40))
                .Concat(RuntimeGridTests.Programs("StaysProved.txt")).Where((_, i) => i % 3 == third).ToList();
            var types = File.ReadAllText(RuntimeGridTests.Data("GridTypes.txt"));
            // (a grid has programs that aren't C#)
            var wrong = RuntimeGridTests.Compile(programs, types).GetDiagnostics().Where(d => d.Severity == DiagnosticSeverity.Error).Select(d => d.Location.SourceTree.FilePath).ToHashSet();
            var files = programs.Where((_, i) => !wrong.Contains("K" + i)).Select((p, i) => ($"K{i}.cs", RuntimeGridTests.Usings + RuntimeGridTests.Class("K" + i, p, $"return {p.Observed};", "object"))).ToList();
            var (states, asked) = Replay(files, new List<(string, string)> { ("types.cs", RuntimeGridTests.Usings + types) }, program =>
            {
                for (int i = 0; i < files.Count; i++)
                {
                    Call(program.GetType("K" + i).GetMethod("Run"), null, new object[0]);
                }
            }, perBatch: 25, timeoutMs: 4000);
            Assert.True(asked >= 100, $"only {asked} of {states} states");
        }

        /// <summary>Replayed.txt: programs that use the library and the language widely, a class each. Each verifies, and every one is asked about.</summary>
        [Fact]
        public void Programs_AreInStatesNotProvedImpossible()
        {
            var files = Regex.Split(File.ReadAllText(RuntimeGridTests.Data("Replayed.txt")).Replace("\r\n", "\n"), "^=== ", RegexOptions.Multiline).Skip(1).Select(p => p.Split('\n', 2))
                .Select(p => ($"{p[0]}.cs", $"{RuntimeGridTests.Usings}public static class {p[0]}\n{{\n{p[1]}}}\n")).ToList();
            var (states, asked) = Replay(files, new List<(string, string)>(), program => CallEach(program, string.Concat(files.Select(f => f.Item2))), perBatch: 20, timeoutMs: 4000, ends: true);
            Assert.Empty(_notAsked);
            Assert.True(asked >= states / 2, $"only {asked} of {states} states");
        }

        [Theory]
        [InlineData(0)]
        [InlineData(1)]
        [InlineData(2)]
        [InlineData(3)]
        public void Samples_AreInStatesNotProvedImpossible(int quarter)
        {
            var files = Samples();
            // (CSVERIFY_PROBES=regex: the files whose names match)
            var only = Environment.GetEnvironmentVariable("CSVERIFY_PROBES");
            var these = files.Where((f, i) => i % 4 == quarter && (only == null || Regex.IsMatch(f.Item1, only))).ToList();
            var (states, asked) = Replay(these, files.Except(these).ToList(), program => CallEach(program, string.Concat(these.Select(f => f.Item2))), perBatch: 100, timeoutMs: 3000, ends: true);
            Assert.True(asked >= 100 || only != null, $"only {asked} of {states} states");
        }

        private static List<(string, string)> Samples() =>
            Directory.GetFiles(Path.Combine(Harness.RepoRoot(), "samples", "Good"), "*.cs").OrderBy(f => f, StringComparer.Ordinal).Select(f => (Path.GetFileName(f), File.ReadAllText(f))).ToList();

        /// <summary>One place in a program: after a statement, or where a block starts; and what is seen there.</summary>
        private sealed class Seen
        {
            public int Id;
            public List<string> Expressions;
            /// <summary>What they were, the first time and the last (null where one couldn't be read).</summary>
            public List<object[]> States = new List<object[]>();
        }

        private const string AskedAt = "#nullable enable annotations\npublic static class At__ { public static int Id; [CsVerify.Pure] public static bool Null<T>(T? o) where T : class => o == null; }";

        private const string Log = "using System; using System.Collections.Generic;\npublic static class Seen__ { public static readonly List<(int, object[])> All = new List<(int, object[])>(); public static void At(int id, params Func<object>[] f) " +
                                   "{ var v = new object[f.Length]; for (int i = 0; i < f.Length; i++) { try { v[i] = f[i](); } catch (Exception) { } } lock (All) { if (All.Count < 200000) All.Add((id, v)); } } }";

        /// <summary>The solver gave no answer in the time it had.</summary>
        private static bool Undecided(VerificationDiagnostic d) => d.IsError && (d.Id is "CSV1900" or "CSV1901" || d.Id == "CSV1902" && d.Message.Contains("couldn't decide"));

        /// <summary>The files with an error of their own, which say nothing of what is assumed.</summary>
        private readonly List<string> _notAsked = new List<string>();

        private const int MostStates = 6;

        private const string Planted = "if (At__.Id == ";

        private (int states, int asked) Replay(List<(string path, string text)> replayed, List<(string path, string text)> support, Action<Assembly> run, int perBatch, int timeoutMs, bool ends = false)
        {
            AssumedAt.Noted ??= new ConcurrentDictionary<(string, int, MethodResult), bool>();
            var options = new CSharpParseOptions(LanguageVersion.Latest);
            SyntaxTree Parse((string path, string text) f) => CSharpSyntaxTree.ParseText(f.text.Replace("\r\n", "\n"), options, f.path);
            var trees = replayed.Select(Parse).ToList();
            var compilation = CSharpCompilation.Create("Replayed", trees.Concat(support.Select(Parse)), Engine.FrameworkReferences().Append(MetadataReference.CreateFromFile(typeof(Spec).Assembly.Location)),
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, checkOverflow: true, allowUnsafe: true, nullableContextOptions: NullableContextOptions.Enable));
            var places = new List<Seen>();
            var found = trees.Select(t => (tree: t, points: Points(t, compilation.GetSemanticModel(t), places))).ToList();
            var clock = System.Diagnostics.Stopwatch.StartNew();
            // (called directly: a method whose every precondition can be checked as it runs)
            _callable = trees.SelectMany(t => t.GetRoot().DescendantNodes().OfType<MethodDeclarationSyntax>()).Where(m => Checkable(m, compilation.GetSemanticModel(m.SyntaxTree)))
                .Select(m => (m.Parent as BaseTypeDeclarationSyntax)?.Identifier.Text + "." + m.Identifier.Text).ToHashSet();
            run(Running(found, support));
            _out.WriteLine($"{_seen.Count} states seen in {clock.ElapsedMilliseconds} ms");
            // (what was seen, of the program loaded last)
            var count = 0;
            var asked = 0;
            foreach (var place in _seen.GroupBy(x => x.Item1))
            {
                places[place.Key].States.Add(place.First().Item2);
                if (place.Count() > 1)
                {
                    places[place.Key].States.Add(place.Last().Item2);
                }
            }
            // (a method with many: some of them, spread over it; each is a search for a counterexample)
            foreach (var points in found.SelectMany(f => f.points.GroupBy(p => p.at.Ancestors().OfType<MethodDeclarationSyntax>().First())))
            {
                var states = points.Where(p => p.seen.States.Count > 0).SelectMany(p => p.seen.States.Select(v => (p.seen, v))).ToList();
                var kept = states.Where((_, i) => i * MostStates / states.Count != (i - 1) * MostStates / states.Count || i == 0 || states.Count <= MostStates).Select(x => x.v).ToHashSet();
                foreach (var p in points)
                {
                    p.seen.States.RemoveAll(v => !kept.Contains(v));
                }
            }
            // (a method no run was seen in: its end, in a state that says nothing. False may not be proved there)
            foreach (var (tree, points) in ends ? found : new List<(SyntaxTree, List<(StatementSyntax at, bool, Seen seen)>)>())
            {
                var seen = points.Where(p => p.seen.States.Count > 0).Select(p => p.at.Ancestors().OfType<MethodDeclarationSyntax>().First()).ToHashSet();
                points.AddRange(Ends(tree, compilation.GetSemanticModel(tree), places).Where(p => !seen.Contains(p.at.Parent.Parent)));
            }
            var impossible = new List<string>();
            var askedOf = new HashSet<MethodResult>();
            foreach (var batch in found.Chunk(perBatch))
            {
                var files = batch.Select(f => (path: f.tree.FilePath, text: Written(f.tree, f.points, s => string.Concat(s.States.Select((v, k) => $"{Planted}{2 * s.Id + k}) {{ CsVerify.Spec.Assert(!({Holds(s, v)})); }}\n"))))).ToList();
                var limits = new VerifierOptions { CheckOverflow = true, TimeoutMs = timeoutMs, MethodBudgetMs = timeoutMs };
                // (the types in these files; not those they use)
                limits.Only.AddRange(support.Count == 1 ? new string[0] : batch.SelectMany(f => f.tree.GetRoot().DescendantNodes()).OfType<BaseTypeDeclarationSyntax>().Select(t => t.Identifier.Text + ".").Distinct());
                VerificationResult result;
                BoogieRunner.EveryFailure = true;
                try
                {
                    result = Engine.VerifySources(files.Concat(support).Append(("At.cs", AskedAt)).ToList(), limits);
                }
                finally
                {
                    BoogieRunner.EveryFailure = false;
                }
                Assert.Empty(result.CompilationErrors);
                Assert.Null(result.BoogieFailure);
                foreach (var (path, text) in files)
                {
                    var lines = text.Split('\n');
                    count += lines.Count(l => l.StartsWith(Planted));
                    bool AtPlanted(VerificationDiagnostic d) => lines[d.Span.StartLinePosition.Line].StartsWith(Planted);
                    var units = result.Methods.Where(m => m.Declared?.Split(':')[0] == path).ToList();
                    // (a file with an error of its own: what follows the error is said of a run without it)
                    var own = units.SelectMany(m => m.Diagnostics.Where(d => d.IsError && !Undecided(d) && !AtPlanted(d))).Concat(result.AnalyzerErrors.Where(e => Path.GetFileName(e.Span.Path) == path)).ToList();
                    if (own.Count > 0)
                    {
                        _notAsked.Add($"{path}: {own[0].Span.StartLinePosition.Line + 1}: {own[0].Id} {own[0].Message}");
                        _out.WriteLine("not asked: " + _notAsked[^1]);
                        continue;
                    }
                    var methods = CSharpSyntaxTree.ParseText(text, options).GetRoot().DescendantNodes().OfType<MethodDeclarationSyntax>().Select(m => (name: m.Identifier.Text, span: m.GetLocation().GetLineSpan())).ToList();
                    var of = units.Where(m => m.Declared.Split(':').Length == 2).ToLookup(m => int.Parse(m.Declared.Split(':')[1]) - 1);
                    var failed = units.SelectMany(m => m.Diagnostics).Where(d => d.IsError).Select(d => d.Span.StartLinePosition.Line).ToHashSet();
                    foreach (var (name, span) in methods)
                    {
                        var here = Enumerable.Range(span.StartLinePosition.Line, span.EndLinePosition.Line - span.StartLinePosition.Line + 1).ToList();
                        var unit = here.SelectMany(l => of[l]).FirstOrDefault(u => u.Name.Split('<')[0].EndsWith("." + name));
                        // (one not decided in time isn't proved)
                        if (unit == null || unit.NotVerified || unit.Diagnostics.Any(Undecided))
                        {
                            if (here.Any(l => lines[l].StartsWith(Planted)))
                            {
                                _out.WriteLine($"not decided: {path}: {name}{(unit == null ? " (no unit)" : "")}");
                            }
                            continue;
                        }
                        foreach (var l in here.Where(l => lines[l].StartsWith(Planted)))
                        {
                            asked++;
                            askedOf.Add(unit);
                            // (the solver may run out of time listing what fails: a state is impossible where that is proved of it alone)
                            if (!failed.Contains(l) && Impossible(files.Concat(support).ToList(), path, l, unit.Name))
                            {
                                impossible.Add($"{path}: {unit.Name}: {lines[l]}" + (replayed.Count > 100 ? "\n" + string.Join("\n", lines.Skip(3).Where(x => !x.StartsWith(Planted))) : $" (after: {lines.Take(l).Last(x => !x.StartsWith(Planted)).Trim()})"));
                            }
                        }
                    }
                }
            }
            _out.WriteLine($"{asked} states of {count} asked of, in {askedOf.Count} methods, {clock.ElapsedMilliseconds} ms");
            // (CSVERIFY_ASSUMED: the assumptions of the methods asked of, to a file)
            if (Environment.GetEnvironmentVariable("CSVERIFY_ASSUMED") is { } to)
            {
                File.AppendAllLines(to, AssumedAt.Noted.Keys.Where(k => k.of != null && askedOf.Contains(k.of)).Select(k => $"{k.file}:{k.line}").Distinct());
            }
            Assert.True(impossible.Count == 0, $"{impossible.Count} states a run was in, proved impossible:\n\n" + string.Join("\n\n", impossible.Take(10)));
            return (count, asked);
        }

        /// <summary>Is one planted state, alone, proved impossible?</summary>
        private static bool Impossible(List<(string path, string text)> files, string path, int line, string method)
        {
            var alone = files.Select(f => (f.path, text: string.Join("\n", f.text.Split('\n').Select((x, i) => x.StartsWith(Planted) && (f.path != path || i != line) ? "" : x)))).Append(("At.cs", AskedAt)).Select(f => (path: f.Item1, text: f.Item2)).ToList();
            var limits = new VerifierOptions { CheckOverflow = true, TimeoutMs = 20000 };
            limits.Only.Add(method);
            // (CSVERIFY_REPLAY_SAVE=directory: each program asked alone, its Boogie program and its result)
            var to = Environment.GetEnvironmentVariable("CSVERIFY_REPLAY_SAVE") is { } root ? Directory.CreateDirectory(Path.Combine(root, $"{method}.{line}")).FullName : null;
            limits.BoogieOut = to == null ? null : Path.Combine(to, "program.bpl");
            var units = Engine.VerifySources(alone, limits).Methods.Where(m => m.Declared?.Split(':')[0] == path).ToList();
            if (to != null)
            {
                alone.ForEach(f => File.WriteAllText(Path.Combine(to, f.path), f.text));
                File.WriteAllText(Path.Combine(to, "result.txt"), string.Join("\n", units.Select(m => $"{m.Name} {m.Declared} {m.Verified} {m.Proved}/{m.Obligations} " + string.Join("; ", m.Diagnostics.Select(d => d.Id + " " + d.Message)))));
            }
            return units.Count > 0 && units.All(m => m.Verified);
        }

        private HashSet<string> _callable;

        /// <summary>No precondition of a method, and no parameter, is of proofs alone.</summary>
        private static bool Checkable(MethodDeclarationSyntax m, SemanticModel model) =>
            !m.DescendantNodes().OfType<InvocationExpressionSyntax>().Where(i => i.Expression.ToString() == "Spec.Requires")
                .SelectMany(i => i.ArgumentList.DescendantNodes().OfType<InvocationExpressionSyntax>()).Select(i => model.GetSymbolInfo(i).Symbol)
                .Any(f => f == null || f.GetAttributes().Any(a => a.AttributeClass.Name is "GhostFunctionAttribute" or "PredicateAttribute" or "ModelAttribute" or "InvariantAttribute") ||
                          f.ContainingType.Name == "Spec" && f.Name is not ("Forall" or "Exists" or "Acc" or "AccRead" or "Fresh")) &&
            !m.ParameterList.Parameters.Any(p => model.GetTypeInfo(p.Type).Type is { } t && (t.ContainingNamespace?.Name == "CsVerify" || t.GetAttributes().Any(a => a.AttributeClass.Name is "LinearAttribute" or "OwnedAttribute")));

        private List<(int, object[])> _seen = new List<(int, object[])>();

        /// <summary>The program that notes what it sees, as it runs: erased, with the specifications that can run checked.</summary>
        private Assembly Running(List<(SyntaxTree tree, List<(StatementSyntax at, bool before, Seen seen)> points)> found, List<(string path, string text)> support)
        {
            // (what only proofs have can't be seen at run time: a place that names it is left out)
            for (int tries = 0; ; tries++)
            {
                var files = found.Select(f => (f.tree.FilePath, Written(f.tree, f.points, s => $"Seen__.At({s.Id}{string.Concat(s.Expressions.Select(e => $", () => (object)({e})"))});", split: true))).ToList();
                var erased = Erasure.Erase(files.Concat(support.Select(f => (f.path, Written(CSharpSyntaxTree.ParseText(f.text), new List<(StatementSyntax, bool, Seen)>(), null, split: true)))).Append(("Seen.cs", Log)).Append(("At.cs", AskedAt)), Array.Empty<string>(), Array.Empty<string>(), checkedBuild: true);
                var emitted = CSharpCompilation.Create("Replayed" + Guid.NewGuid().ToString("N"), erased.Files.Select(f => CSharpSyntaxTree.ParseText(f.Text, new CSharpParseOptions(LanguageVersion.Latest), f.OutputName)),
                    Engine.FrameworkReferences(), new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, checkOverflow: true, allowUnsafe: true));
                var bytes = new MemoryStream();
                var result = emitted.Emit(bytes);
                if (result.Success)
                {
                    var program = Assembly.Load(bytes.ToArray());
                    _seen = (List<(int, object[])>)program.GetType("Seen__").GetField("All").GetValue(null);
                    return program;
                }
                var wrong = result.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error).ToList();
                var ids = wrong.Select(d => Regex.Match(d.Location.SourceTree.GetText().Lines[d.Location.GetLineSpan().StartLinePosition.Line].ToString(), @"Seen__\.At\((\d+)")).Where(m => m.Success).Select(m => int.Parse(m.Groups[1].Value)).ToHashSet();
                Assert.True(ids.Count > 0 && tries < 8, string.Join("\n", wrong.Take(5)));
                found.ForEach(f => f.points.RemoveAll(p => ids.Contains(p.seen.Id)));
            }
        }

        /// <summary>Each method of a program that has its type in a source, called with a few arguments of its types; what it threw doesn't matter (a precondition not met, mostly).</summary>
        private void CallEach(Assembly program, string source)
        {
            var names = CSharpSyntaxTree.ParseText(source).GetRoot().DescendantNodes().OfType<BaseTypeDeclarationSyntax>().Select(t => t.Identifier.Text).ToHashSet();
            foreach (var type in program.GetTypes().Where(t => names.Contains(t.Name) && !t.ContainsGenericParameters && !t.Name.Contains('<') && t.Name != "Seen__" && !(t.Namespace ?? "").StartsWith("CsVerify")).OrderBy(t => t.FullName, StringComparer.Ordinal))
            {
                foreach (var method in type.GetMethods(BindingFlags.Static | BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly)
                             .Where(m => _callable.Contains(type.Name + "." + m.Name) && !m.ContainsGenericParameters && !m.Name.Contains('<') && !m.IsAbstract).OrderBy(m => m.ToString(), StringComparer.Ordinal))
                {
                    for (int variant = 0; variant < 4; variant++)
                    {
                        try
                        {
                            Call(method, method.IsStatic ? null : Make(type, variant, 2), method.GetParameters().Select((p, i) => Make(p.ParameterType.IsByRef ? p.ParameterType.GetElementType() : p.ParameterType, variant + i, 2)).ToArray());
                        }
                        catch (NotSupportedException)
                        {
                            break;
                        }
                        catch (Exception)
                        {
                            // (no such object)
                        }
                    }
                }
            }
        }

        /// <summary>A call, to its end or for two seconds.</summary>
        private static void Call(MethodInfo method, object on, object[] arguments)
        {
            try
            {
                Task.Factory.StartNew(() => (method.Invoke(on, arguments) as Task)?.GetAwaiter().GetResult(), TaskCreationOptions.LongRunning).Wait(2000);
            }
            catch (Exception)
            {
                // (the states it was in before it threw)
            }
        }

        /// <summary>A small value of a type; NotSupportedException where there is none here.</summary>
        private static object Make(Type t, int variant, int depth)
        {
            int[] ints = { 1, 3, 0, 2, 7 };
            string[] texts = { "abab", "a", "", "12", "aGk=" };
            int n = ints[variant % ints.Length];
            if (t == typeof(string)) return texts[variant % texts.Length];
            if (t == typeof(bool)) return variant % 2 == 0;
            if (t == typeof(char)) return "a1 b"[variant % 4];
            if (t == typeof(object)) return new object();
            if (t.IsEnum) return Enum.GetValues(t).GetValue(variant % Enum.GetValues(t).Length);
            if (t.IsPrimitive || t == typeof(decimal)) return t == typeof(IntPtr) || t == typeof(UIntPtr) ? throw new NotSupportedException() : Convert.ChangeType(n, t);
            if (Nullable.GetUnderlyingType(t) is { } held) return variant % 3 == 2 ? null : Make(held, variant, depth);
            if (depth == 0 || t.IsByRefLike || t.IsPointer || typeof(Delegate).IsAssignableFrom(t)) throw new NotSupportedException();
            if (t.IsArray)
            {
                var a = Array.CreateInstance(t.GetElementType(), Enumerable.Repeat(new[] { 4, 1, 0, 3 }[variant % 4], t.GetArrayRank()).ToArray());
                for (int i = 0; t.GetArrayRank() == 1 && i < a.Length; i++) a.SetValue(Make(t.GetElementType(), variant + i, depth - 1), i);
                return a;
            }
            if (t.IsAbstract)
            {
                t = t.Assembly.GetTypes().FirstOrDefault(x => t.IsAssignableFrom(x) && !x.IsAbstract && !x.ContainsGenericParameters) ?? throw new NotSupportedException();
            }
            if (t.IsGenericType && t.GetGenericTypeDefinition() == typeof(List<>))
            {
                var list = (System.Collections.IList)Activator.CreateInstance(t);
                for (int i = 0; i < 3; i++) list.Add(Make(t.GetGenericArguments()[0], variant + i, depth - 1));
                return list;
            }
            var made = t.GetConstructors().OrderBy(c => c.GetParameters().Length).FirstOrDefault();
            return made == null ? t.IsValueType ? Activator.CreateInstance(t) : throw new NotSupportedException()
                : made.Invoke(made.GetParameters().Select((p, i) => Make(p.ParameterType, variant + i, depth - 1)).ToArray());
        }

        /// <summary>The end of each of a program's methods, in a state that says nothing.</summary>
        private static List<(StatementSyntax at, bool before, Seen seen)> Ends(SyntaxTree tree, SemanticModel model, List<Seen> places)
        {
            var ends = new List<(StatementSyntax, bool, Seen)>();
            foreach (var m in tree.GetRoot().DescendantNodes().OfType<MethodDeclarationSyntax>())
            {
                if (m.Body?.Statements.LastOrDefault() is not { } last || m.DescendantNodes().OfType<YieldStatementSyntax>().Any() || Of(m, "Pure", "GhostFunction", "Trusted", "Predicate", "Model", "Invariant"))
                {
                    continue;
                }
                var flow = model.AnalyzeControlFlow(last);
                if (flow.Succeeded && (flow.EndPointIsReachable || flow.StartPointIsReachable && last is not TryStatementSyntax))
                {
                    places.Add(new Seen { Id = places.Count, Expressions = new List<string>(), States = { new object[0] } });
                    ends.Add((last, !flow.EndPointIsReachable, places[^1]));
                }
            }
            return ends;
        }

        private static bool Of(MethodDeclarationSyntax m, params string[] attributes) => m.AttributeLists.SelectMany(a => a.Attributes).Any(a => attributes.Contains(a.Name.ToString()));

        /// <summary>What each of a program's places sees: after each statement of its methods, and where each block within one starts.</summary>
        private static List<(StatementSyntax at, bool before, Seen seen)> Points(SyntaxTree tree, SemanticModel model, List<Seen> places)
        {
            var points = new List<(StatementSyntax, bool, Seen)>();
            foreach (var s in tree.GetRoot().DescendantNodes().OfType<StatementSyntax>().Where(s => s.Parent is BlockSyntax or SwitchSectionSyntax && s is not LocalFunctionStatementSyntax))
            {
                // (a method's own code: a lambda's, a local function's and a [Pure] member's are under other rules)
                if (s.Ancestors().FirstOrDefault(a => a is AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax or MemberDeclarationSyntax) is not MethodDeclarationSyntax m ||
                    m.AttributeLists.SelectMany(a => a.Attributes).Any(a => a.Name.ToString() is not ("RunsConcurrently" or "TakesNoLocks" or "Acquires" or "Releases")) || m.DescendantNodes().OfType<YieldStatementSyntax>().Any())
                {
                    continue;
                }
                // (its contract comes first)
                if (s is ExpressionStatementSyntax { Expression: InvocationExpressionSyntax { Expression: MemberAccessExpressionSyntax { Expression: IdentifierNameSyntax { Identifier.Text: "Spec" }, Name.Identifier.Text: not "Assert" } } })
                {
                    continue;
                }
                void Add(bool before, IEnumerable<ISymbol> assigned)
                {
                    var set = assigned.ToHashSet(SymbolEqualityComparer.Default);
                    var seen = model.LookupSymbols(before ? s.SpanStart : s.Span.End - 1).Where(x => set.Contains(x)).Select(x => x switch
                    {
                        ILocalSymbol { RefKind: RefKind.None, IsConst: false } l => (name: l.Name, type: l.Type),
                        IParameterSymbol { RefKind: RefKind.None } p => (name: p.Name, type: p.Type),
                        _ => default,
                    }).Where(x => x.type != null && !x.name.StartsWith("<")).OrderBy(x => x.name).SelectMany(x => Observations(x.type, "@" + x.name, 2)).Take(24).ToList();
                    if (seen.Count > 0)
                    {
                        var place = new Seen { Id = places.Count, Expressions = seen };
                        places.Add(place);
                        points.Add((s, before, place));
                    }
                }
                var flow = model.AnalyzeDataFlow(s);
                if (flow.Succeeded && s.Parent is BlockSyntax { Parent: not MethodDeclarationSyntax } block && block.Statements[0] == s && model.AnalyzeControlFlow(s) is { Succeeded: true, StartPointIsReachable: true })
                {
                    Add(true, flow.DefinitelyAssignedOnEntry);
                }
                // (nothing comes between taking a semaphore and its try)
                if (flow.Succeeded && s.Parent.ChildNodes().SkipWhile(x => x != s).Skip(1).FirstOrDefault() is not TryStatementSyntax && model.AnalyzeControlFlow(s) is { Succeeded: true, EndPointIsReachable: true })
                {
                    Add(false, flow.DefinitelyAssignedOnExit);
                }
            }
            return points;
        }

        /// <summary>A test for null; of a type that has none, in parentheses: said only where there was one (asked, C# would take it that there may be).</summary>
        private static string Null(ITypeSymbol type, string at)
        {
            if (type.NullableAnnotation == NullableAnnotation.Annotated && type.TypeKind is TypeKind.Class or TypeKind.Array)
            {
                return $"At__.Null({at})";
            }
            var test = at + (type.GetMembers("op_Equality").IsEmpty || type.SpecialType == SpecialType.System_String ? " == null" : " is null");
            return type.NullableAnnotation == NullableAnnotation.Annotated ? test : $"({test})";
        }

        /// <summary>What can be seen of a value of a type, by expressions a specification has too, each defined where those before it are.</summary>
        private static IEnumerable<string> Observations(ITypeSymbol type, string at, int depth)
        {
            switch (type)
            {
                case { SpecialType: SpecialType.System_Boolean or SpecialType.System_Char or (>= SpecialType.System_SByte and <= SpecialType.System_UInt64) }:
                    return new[] { at };
                case { TypeKind: TypeKind.Enum }:
                    return new[] { $"(int)({at})" };
                case { SpecialType: SpecialType.System_String }:
                    return new[] { Null(type, at), at };
                case INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Nullable_T } n:
                    return Observations(n.TypeArguments[0], at + ".Value", depth).Prepend(at + ".HasValue");
                case INamedTypeSymbol { IsTupleType: true } t:
                    return depth == 0 ? new string[0] : t.TupleElements.SelectMany(e => Observations(e.Type, $"{at}.{e.Name}", depth - 1));
                case IArrayTypeSymbol { Rank: 1 } a:
                    return new[] { Null(type, at), at + ".Length" }.Concat(depth == 0 ? new string[0] : new[] { 0, 1 }.SelectMany(i => Observations(a.ElementType, $"{at}[{i}]", depth - 1)));
                case INamedTypeSymbol { Name: "List", ContainingNamespace.Name: "Generic" } l:
                    return new[] { Null(type, at), at + ".Count" }.Concat(depth == 0 ? new string[0] : new[] { 0, 1 }.SelectMany(i => Observations(l.TypeArguments[0], $"{at}[{i}]", depth - 1)));
                case INamedTypeSymbol { TypeKind: TypeKind.Class or TypeKind.Struct, IsRefLikeType: false, DeclaringSyntaxReferences.Length: > 0 } own:
                {
                    var members = depth == 0 ? new string[0] : own.GetMembers().OfType<IFieldSymbol>().Where(f => !f.IsStatic && !f.IsConst && f.DeclaredAccessibility == Accessibility.Public)
                        .SelectMany(f => Observations(f.Type, $"{at}.{f.Name}", depth - 1));
                    return own.IsReferenceType ? members.Prepend(Null(type, at)) : members;
                }
                case INamedTypeSymbol { Name: "IGrouping" }:
                    return new string[0]; // (a group is no object in a specification)
                case { IsReferenceType: true, TypeKind: not (TypeKind.TypeParameter or TypeKind.Dynamic) }:
                    return new[] { Null(type, at) };
                default:
                    return new string[0];
            }
        }

        /// <summary>That what is seen at a place is what a run saw there.</summary>
        private static string Holds(Seen place, object[] values)
        {
            var parts = place.Expressions.Zip(values).Where(x => x.Second != null && !(x.Second is false && x.First.StartsWith("(") && x.First.EndsWith(" null)"))).Select(x => x.Second switch
            {
                bool b => b ? $"({x.First})" : $"!({x.First})",
                string s => $"{x.First} == {SymbolDisplay.FormatLiteral(s, true)}",
                char c => $"{x.First} == {SymbolDisplay.FormatLiteral(c, true)}",
                long n when n == long.MinValue => $"{x.First} == long.MinValue",
                int n when n == int.MinValue => $"{x.First} == int.MinValue",
                IFormattable n => $"{x.First} == {n.ToString(null, System.Globalization.CultureInfo.InvariantCulture)}{(n is ulong ? "UL" : n is long ? "L" : n is uint ? "u" : "")}",
                _ => "true",
            }).ToList();
            return parts.Count == 0 ? "true" : string.Join(" && ", parts);
        }

        /// <summary>The program with a statement at each place, on lines of their own (split: each conjunct of a precondition a precondition, so that those that can run are checked).</summary>
        private static string Written(SyntaxTree tree, List<(StatementSyntax at, bool before, Seen seen)> points, Func<Seen, string> statement, bool split = false)
        {
            static IEnumerable<string> Conjuncts(ExpressionSyntax e) => e is ParenthesizedExpressionSyntax p ? Conjuncts(p.Expression)
                : e.IsKind(SyntaxKind.LogicalAndExpression) && e is BinaryExpressionSyntax b ? Conjuncts(b.Left).Concat(Conjuncts(b.Right)) : new[] { e.ToString() };
            var changes = points.Select(p => (at: p.before ? p.at.SpanStart : p.at.Span.End, p.before, text: statement(p.seen))).Where(c => c.text.Length > 0)
                .GroupBy(c => c.at).Select(g => new Microsoft.CodeAnalysis.Text.TextChange(new Microsoft.CodeAnalysis.Text.TextSpan(g.Key, 0), "\n" + string.Concat(g.OrderBy(c => c.before).Select(c => c.text.TrimEnd('\n') + "\n"))));
            var requires = tree.GetRoot().DescendantNodes().OfType<InvocationExpressionSyntax>().Where(i => split && i.Parent is ExpressionStatementSyntax && i.Expression.ToString() == "Spec.Requires" && i.ArgumentList.Arguments.Count == 1)
                .Select(i => new Microsoft.CodeAnalysis.Text.TextChange(i.Parent.Span, string.Concat(Conjuncts(i.ArgumentList.Arguments[0].Expression).Select(c => $"Spec.Requires({c}); "))));
            return tree.GetText().WithChanges(changes.Concat(requires).OrderBy(c => c.Span.Start)).ToString();
        }
    }
}
