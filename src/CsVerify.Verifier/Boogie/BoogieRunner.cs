using System;
using System.Threading;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Microsoft.Boogie;
using VCGeneration;
using VcOutcome = VC.VcOutcome;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Runs Boogie in process on a translated program, with the Z3 CsVerify uses, and turns each failure into the
    /// CsVerify diagnostic its line was written for (BoogieTranslator.Lines).
    /// </summary>
    internal static class BoogieRunner
    {
        /// <summary>
        /// The threads Boogie verifies on (as ExecutionEngine makes them: a large stack each): a pool of them for each run at
        /// a time, never disposed (disposing one interrupts its threads, which the solver's processes may still be
        /// finishing on, and an interrupt there is unhandled and ends the process), taken by a run and given back after.
        /// Not one for every run: a run's work waits on work it queued on the same threads, so runs side by side (tests
        /// in parallel) can take them all, each waiting on work queued behind the others', and none goes on.
        /// </summary>
        private static readonly System.Collections.Concurrent.ConcurrentBag<System.Threading.Tasks.TaskScheduler> Schedulers =
            new System.Collections.Concurrent.ConcurrentBag<System.Threading.Tasks.TaskScheduler>();

        /// <summary>
        /// Two runs at a time, at most: one alone has a solver for each core, two half of them each. Each run with a solver
        /// for each core, tests side by side ran dozens of solvers at once, a gigabyte each on a hard query, and the
        /// machine killed them (Boogie: "Prover died with no further output") or they starved.
        /// </summary>
        private static readonly SemaphoreSlim Gate = new SemaphoreSlim(2);
        private static int _running;

        /// <summary>
        /// The solvers csverify runs side by side when --cores doesn't say: one a core, and no more than one per 4 GB of
        /// memory (a solver can take a gigabyte or more on a hard query; one a core on 24 GB and 12 cores, solvers died
        /// mid-run on a large program). The engine's own default, with Cores 0, is one a core.
        /// </summary>
        public static int DefaultCores =>
            Math.Max(1, (int)Math.Min(Environment.ProcessorCount, GC.GetGCMemoryInfo().TotalAvailableMemoryBytes / (4L << 30)));

        /// <summary>CSVERIFY_TIME_SCALE: every time limit (the solver's, a method's budget) this many times as long (a slow machine: CI's Windows runner).</summary>
        public static readonly int TimeScale = int.TryParse(Environment.GetEnvironmentVariable("CSVERIFY_TIME_SCALE"), out var scale) && scale > 1 ? scale : 1;

        /// <summary>
        /// The failures, each a diagnostic of the method it is in; an error of Boogie's own is thrown. A procedure that
        /// times out is verified once more an assertion at a time (/vcsSplitOnEveryAssert): a long one that is hard as a
        /// whole is often easy split. So is one that fails: once Boogie has a counterexample it looks for more, and where
        /// the solver then answers unknown it stops, the assertions it hadn't decided reported neither failed nor
        /// undecided (and it reports five at most). Split, each is decided on its own. What split finds of a method the
        /// whole didn't find failing is checked whole again, with more time (below); a method is verified only where
        /// Boogie said its procedure was correct.
        /// </summary>
        /// <param name="only">The procedures to verify (--only's); all, if null. The others are there for their callers.</param>
        /// <param name="times">Filled with each method's solving time (milliseconds), all runs of it together.</param>
        public static List<(MethodResult method, VerificationDiagnostic diagnostic)> Verify(BoogieTranslator program, string z3Path, int timeoutMs, int cores = 0, List<string> only = null,
            Dictionary<MethodResult, long> times = null)
        {
            var failures = VerifyProcedures(program, z3Path, timeoutMs, cores, only, times);
            // (a lambda checked where it is applied is proved by its caller's procedure: where that wasn't decided, neither was it)
            var undecided = failures.Where(f => f.diagnostic.Id == "CSV1900").Select(f => f.method).ToHashSet();
            var withIt = program.AppliedIn.Where(kv => kv.Value.Any(undecided.Contains) && !undecided.Contains(kv.Key))
                .Select(kv => (kv.Key, new VerificationDiagnostic("CSV1900", false, "Boogie couldn't decide the method it is applied in, where it is checked",
                    program.Lines.Values.FirstOrDefault(c => c.Method == kv.Key)?.Span ?? default))).ToList();
            // (written preconditions that a guard can't pass: no call of the method returns)
            var never = program.Contradicted.Keys.Select(p => program.Contradictions[p]).Select(c => (c.method,
                new VerificationDiagnostic("CSV1001", true, $"the guard '{c.at}' always throws: the written preconditions say what it throws for (boogie)", c.at.GetLocation().GetLineSpan())));
            return failures.Select(f => (Attributed.TryGetValue(f.diagnostic, out var of) ? of : f.method, f.diagnostic)).Concat(withIt).Concat(never).ToList();
        }

        /// <summary>The method a failed check is of, where it isn't the method whose procedure it failed in (a lambda inlined in its caller's).</summary>
        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<VerificationDiagnostic, MethodResult> Attributed =
            new System.Runtime.CompilerServices.ConditionalWeakTable<VerificationDiagnostic, MethodResult>();

        /// <summary>Verify's failures, each with the method whose procedure it failed in.</summary>
        private static List<(MethodResult method, VerificationDiagnostic diagnostic)> VerifyProcedures(BoogieTranslator program, string z3Path, int timeoutMs, int cores = 0, List<string> only = null,
            Dictionary<MethodResult, long> times = null)
        {
            // (loops' inferred facts: one that doesn't hold on entry or at a back edge is left
            // out, and the program verified again, until those assumed all held; what that run says is what's reported)
            // (again, of only the procedures whose facts failed: the others' results stand)
            // (first, each whole in a quarter of the time: one that is hard whole is mostly easy split, which gets all of it;
            // only one that split doesn't decide is tried whole again, for all of it)
            int given = timeoutMs;
            int quick = (timeoutMs <= 10000 ? timeoutMs : Math.Max(10000, timeoutMs / 4)) * TimeScale;
            timeoutMs *= TimeScale;
            // (an inferred fact a later run finds false, one the whole didn't decide: left out, with what assumes it, and
            // all of it verified again; it was assumed of everything after it)
            bool Late(List<(MethodResult method, VerificationDiagnostic diagnostic)> found)
            {
                var late = found.Where(f => f.diagnostic.Id == Checks.Candidate).Select(f => f.diagnostic.FactLine).Where(l => !program.Disabled.Contains(l)).ToList();
                foreach (var line in late)
                {
                    program.AddDisabled(line);
                }
                program.LeaveOutUses();
                return late.Count > 0;
            }
            var names = new Dictionary<MethodResult, string>();
            var (failures, undecided, factsIn) = Run(cores, program, z3Path, quick, null, only, names, times);
            for (int round = 1; factsIn.Count > 0; round++)
            {
                var facts = failures.Where(f => f.diagnostic.Id == Checks.Candidate).Select(f => f.diagnostic.FactLine).ToList();
                var redo = new HashSet<MethodResult>(failures.Where(f => f.diagnostic.Id == Checks.Candidate).Select(f => f.method));
                if (round > 5)
                {
                    foreach (var (line, c) in program.Lines)
                    {
                        if (c.Id == Checks.Candidate && redo.Contains(c.Method))
                        {
                            program.AddDisabled(line);
                        }
                    }
                }
                else
                {
                    foreach (var line in facts)
                    {
                        program.AddDisabled(line);
                    }
                }
                // (an inferred fact other procedures use, left out: what assumes it too, those procedures verified again)
                foreach (var (use, procedures) in program.LeaveOutUses())
                {
                    redo.Add(use);
                    factsIn = factsIn.Union(procedures.Where(p => only == null || only.Contains(p))).ToList();
                }
                var (redone0, undecidedAgain0, factsAgain) = Run(cores, program, z3Path, quick, null, factsIn, names, times);
                failures = failures.Where(f => !redo.Contains(f.method)).Concat(redone0).ToList();
                undecided = undecided.Where(u => !factsIn.Contains(u)).Concat(undecidedAgain0).Distinct().ToList();
                factsIn = factsAgain;
            }
            failures = failures.Where(f => f.diagnostic.Id != Checks.Candidate).ToList();
            var redone = new HashSet<MethodResult>(failures.Where(f => f.diagnostic.Id == "CSV1900").Select(f => f.method));
            // (the methods that failed, and weren't undecided: each again, split, to see nothing went unreported)
            var failed = failures.Select(f => f.method).Where(m => !redone.Contains(m) && names.ContainsKey(m)).Distinct().ToList();
            var splitProcs = undecided.Concat(failed.Select(m => names[m])).Distinct().ToList();
            if (splitProcs.Count == 0)
            {
                return failures;
            }
            var (again, _, _) = Run(cores, program, z3Path, timeoutMs, splitProcs, times: times);
            if (Late(again))
            {
                return VerifyProcedures(program, z3Path, given, cores, only, times);
            }
            // (a failure split finds that the whole didn't: Boogie reports the solver's unknown, where it gives up, as a
            // failure, and split, without what it learned from the others, it gives up more. So the method is verified
            // whole again, with four times the time: what that finds too is a failure, what it proves is proved; where the
            // time runs out again, the method is undecided. Of a method the whole found failing, split's are kept)
            var wholeKeys = failures.Select(f => (f.method, DiagnosticKey(f))).ToHashSet();
            var fresh = again.Where(f => f.diagnostic.Id != "CSV1900" && !wholeKeys.Contains((f.method, DiagnosticKey(f)))).ToList();
            if (fresh.Count > 0)
            {
                // (of a method the whole found failing, a failure split finds is one more counterexample, the others'
                // assertions assumed, as the whole's are: Boogie stops looking after a few, or at an unknown, so the
                // whole may not find it again. Only a method the whole didn't find failing, a correct one maybe, is checked)
                var failing = new HashSet<MethodResult>(failed);
                var recheck = fresh.Select(f => f.method).Distinct().Where(names.ContainsKey).Where(m => !failing.Contains(m)).ToHashSet();
                var (confirm, _, _) = Run(cores, program, z3Path, timeoutMs * 4, null, recheck.Select(m => names[m]).ToList(), times: times);
                if (Late(confirm))
                {
                    return VerifyProcedures(program, z3Path, given, cores, only, times);
                }
                var kept = confirm.Where(f => f.diagnostic.Id != "CSV1900").Select(f => (f.method, DiagnosticKey(f))).ToHashSet();
                var timedOut = confirm.Where(f => f.diagnostic.Id == "CSV1900" && recheck.Contains(f.method)).ToList();
                var outOfTime = timedOut.Select(f => f.method).ToHashSet();
                again = again.Where(f => !recheck.Contains(f.method) || f.diagnostic.Id == "CSV1900" || wholeKeys.Contains((f.method, DiagnosticKey(f))) ||
                                         kept.Contains((f.method, DiagnosticKey(f))) || outOfTime.Contains(f.method))
                    .Concat(timedOut).ToList();
                // (and what that run finds of its own, a counterexample split didn't get to: a failure too, never dropped,
                // or a method whose split failures it doesn't confirm, and whose own it finds, would be verified)
                var present = again.Select(f => (f.method, DiagnosticKey(f))).ToHashSet();
                again = again.Concat(confirm.Where(f => f.diagnostic.Id != "CSV1900" && recheck.Contains(f.method) && present.Add((f.method, DiagnosticKey(f))))).ToList();
            }
            foreach (var m in failed)
            {
                var whole = new HashSet<object>(failures.Where(f => f.method == m).Select(DiagnosticKey));
                var parts = again.Where(f => f.method == m).ToList();
                if (parts.Any(f => f.diagnostic.Id == "CSV1900"))
                {
                    var span = failures.First(f => f.method == m).diagnostic.Span;
                    failures = failures.Where(f => f.method != m).Append((m, new VerificationDiagnostic("CSV1900", false,
                        "Boogie couldn't decide all of it: split an assertion at a time, one wasn't decided", span))).ToList();
                }
                // (each a counterexample, of the whole or of an assertion with the others assumed: both are failures)
                else
                {
                    failures = failures.Concat(parts.Where(f => !whole.Contains(DiagnosticKey(f)))).ToList();
                }
            }
            if (undecided.Count == 0)
            {
                return failures;
            }
            // (split, each assertion is decided with the others assumed: a counterexample to one is an execution that
            // fails it, as one of the whole is, and the rest are proved. A redone method all of whose assertions split
            // decided is decided: verified, or failed where they failed. One that split doesn't decide all of is
            // undecided: not verified, CSV1902)
            var splitDecided = again.Where(f => redone.Contains(f.method)).GroupBy(f => f.method).Where(g => g.All(f => f.diagnostic.Id != "CSV1900")).ToList();
            var decidedSplit = splitDecided.SelectMany(g => g).ToList();
            var decidedMethods = splitDecided.Select(g => g.Key).ToHashSet();
            var undecidedAgain = again.Where(f => redone.Contains(f.method) && !decidedMethods.Contains(f.method)).GroupBy(f => f.method)
                .Select(g => g.First(f => f.diagnostic.Id == "CSV1900")).ToList();
            // (whole again, with all the time, of those split didn't decide where the first try had less: proved, it's verified)
            if (quick < timeoutMs && undecidedAgain.Count > 0)
            {
                var stillOpen = undecidedAgain.Select(u => u.Item1).Where(names.ContainsKey).Distinct().ToList();
                var (whole, _, _) = Run(cores, program, z3Path, timeoutMs, null, stillOpen.Select(m => names[m]).ToList(), times: times);
                if (Late(whole))
                {
                    return VerifyProcedures(program, z3Path, given, cores, only, times);
                }
                var proved = stillOpen.Where(m => !whole.Any(f => f.method == m)).ToHashSet();
                undecidedAgain = undecidedAgain.Where(u => !proved.Contains(u.Item1)).ToList();
            }
            var said = failures.Where(f => !redone.Contains(f.method)).Concat(decidedSplit).Concat(undecidedAgain).ToList();
            // (an inferred fact of a method for its callers alone, its result's or its frame, may be what wasn't decided:
            // left out, with what assumes it, and the method and those callers verified again)
            var open = undecidedAgain.Select(u => u.Item1).Where(names.ContainsKey).ToHashSet();
            var unsure = program.Lines.Where(l => l.Value.Id == Checks.Candidate && l.Value.Key != null && open.Contains(l.Value.Method) && !program.Disabled.Contains(l.Key)).Select(l => l.Key).ToList();
            if (unsure.Count == 0)
            {
                return said;
            }
            var afresh = new HashSet<MethodResult>();
            var without = program.Disabled.ToHashSet();
            foreach (var line in unsure)
            {
                program.AddDisabled(line);
            }
            program.LeaveOutUses();
            // (that run may refute a further fact, one a method it doesn't verify again was proved by: then that one too)
            while (true)
            {
                var uses = program.Disabled.Where(l => !without.Contains(l) && program.Lines.TryGetValue(l, out var c) && c.Method != null)
                    .Select(l => program.Lines[l].Method).Where(m => !afresh.Contains(m)).ToHashSet();
                if (uses.Count == 0)
                {
                    return said;
                }
                afresh.UnionWith(uses);
                var of = afresh.SelectMany(m => program.Procedures.TryGetValue(m, out var ps) ? ps : new List<string>()).Where(p => only == null || only.Contains(p)).Distinct().ToList();
                said = said.Where(f => !afresh.Contains(f.method)).Concat(VerifyProcedures(program, z3Path, given, cores, of, times)).ToList();
            }
        }

        /// <summary>
        /// Where the program doesn't parse or type check: each error's line and Boogie's message (an error without a
        /// line, line 0). Empty where it does.
        /// </summary>
        public static List<(int line, string message)> TypeErrors(string text)
        {
            var options = new CommandLineOptions(new StringWriter(), new ConsolePrinter());
            options.Parse(new string[0]);
            if (Parser.Parse(text, "csverify.bpl", out Microsoft.Boogie.Program parsed, false) != 0 || parsed == null)
            {
                return new List<(int, string)> { (0, "the translated program doesn't parse") };
            }
            var sink = new Errors();
            var resolution = new ResolutionContext(sink, options);
            parsed.Resolve(resolution);
            if (resolution.ErrorCount == 0)
            {
                var typing = new TypecheckingContext(sink, options);
                parsed.Typecheck(typing);
            }
            return sink.All;
        }

        /// <summary>Boogie's resolution and type errors, each at its line.</summary>
        private sealed class Errors : IErrorSink
        {
            public readonly List<(int line, string message)> All = new List<(int, string)>();

            public void Error(IToken tok, string msg) => All.Add((tok?.line ?? 0, msg));
        }

        /// <summary>Each assertion of a procedure that may fail is reported, not the first five (Boogie's default): for a test that asks which may, on its thread.</summary>
        [ThreadStatic] internal static bool EveryFailure;

        private static object DiagnosticKey((MethodResult method, VerificationDiagnostic diagnostic) f) => (f.diagnostic.Id, f.diagnostic.Span.StartLinePosition, f.diagnostic.Span.EndLinePosition);

        private static (List<(MethodResult method, VerificationDiagnostic diagnostic)> failures, List<string> undecided, List<string> facts) Run(
            int cores, BoogieTranslator program, string z3Path, int timeoutMs, List<string> split, List<string> procs = null, Dictionary<MethodResult, string> names = null,
            Dictionary<MethodResult, long> times = null)
        {
            // (none to check: nothing to run. Boogie, given no name, would check them all)
            if ((split ?? procs) is { Count: 0 })
            {
                return (new List<(MethodResult, VerificationDiagnostic)>(), new List<string>(), new List<string>());
            }
            // (procedures a mishap left without an outcome, a solver killed for memory, not anything the program says: once
            // more, only those, the others' outcomes standing. The second time on threads of its own: the first run's may
            // still be held. One left without an outcome again is undecided)
            var failures = new List<(MethodResult method, VerificationDiagnostic diagnostic)>();
            var undecided = new List<string>();
            var facts = new List<string>();
            for (int attempt = 0; ; attempt++)
            {
                if (!Schedulers.TryTake(out var scheduler))
                {
                    scheduler = CustomStackSizePoolTaskScheduler.Create(16 * 1024 * 1024, Math.Max(1, Environment.ProcessorCount));
                }
                Gate.Wait();
                (List<(MethodResult method, VerificationDiagnostic diagnostic)> failures, List<string> undecided, List<string> facts, List<string> lost, bool unended) result;
                try
                {
                    var alone = Interlocked.Increment(ref _running) == 1;
                    var all = cores > 0 ? cores : Environment.ProcessorCount;
                    result = Run(scheduler, Math.Max(1, alone ? all : all / 2), program, z3Path, timeoutMs, split, procs, names, times, last: attempt > 0);
                }
                finally
                {
                    Interlocked.Decrement(ref _running);
                    Gate.Release();
                }
                failures.AddRange(result.failures);
                undecided = undecided.Union(result.undecided).ToList();
                facts = facts.Union(result.facts).ToList();
                // (given back after a run that ended: one that didn't may still hold its threads)
                if (!result.unended)
                {
                    Schedulers.Add(scheduler);
                }
                if (result.lost.Count == 0)
                {
                    return (failures, undecided, facts);
                }
                (split, procs) = split == null ? (null, result.lost) : (result.lost, procs);
            }
        }

        /// <summary>Boogie's printer, keeping each procedure's outcome as Boogie decides it (its name, its line, the outcome).</summary>
        private sealed class OutcomePrinter : ConsolePrinter
        {
            public readonly System.Collections.Concurrent.ConcurrentBag<(string impl, int line, VcOutcome outcome, TimeSpan time)> Outcomes =
                new System.Collections.Concurrent.ConcurrentBag<(string, int, VcOutcome, TimeSpan)>();

            public override void ReportEndVerifyImplementation(Implementation implementation, ImplementationRunResult result)
            {
                Outcomes.Add((implementation.Name, implementation.tok.line, result.VcOutcome, result.Elapsed));
                base.ReportEndVerifyImplementation(implementation, result);
            }
        }

        private static (List<(MethodResult method, VerificationDiagnostic diagnostic)> failures, List<string> undecided, List<string> facts, List<string> lost, bool unended) Run(
            System.Threading.Tasks.TaskScheduler scheduler, int solvers, BoogieTranslator program, string z3Path, int timeoutMs, List<string> split,
            List<string> procs, Dictionary<MethodResult, string> names, Dictionary<MethodResult, long> times, bool last)
        {
            var output = new StringWriter();
            if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "2")
            {
                Console.Error.WriteLine($"[run] {DateTime.Now:HH:mm:ss} {(split == null ? "whole" : "split")} {timeoutMs} ms, {(split ?? procs)?.Count.ToString() ?? "all"} procedures, {program.Disabled.Count} facts left out");
            }
            var outcomes = new OutcomePrinter();
            var options = new CommandLineOptions(output, outcomes);
            // (CSVERIFY_BOOGIE_OPTIONS: more of Boogie's options, space-separated, to debug a translation: /proverLog:x.smt2)
            var extra = Environment.GetEnvironmentVariable("CSVERIFY_BOOGIE_OPTIONS")?.Split(' ', StringSplitOptions.RemoveEmptyEntries) ?? new string[0];
            var only = split == null ? (procs ?? new List<string>()).Select(x => "/proc:" + x) : new[] { "/vcsSplitOnEveryAssert" }.Concat(split.Select(x => "/proc:" + x));

            // (procedures verified side by side, a solver each: their results don't depend on each other)
            var cores = "/vcsCores:" + solvers;
            // (declarations in the program's order: Boogie's own order of them differs from run to run, and with it
            // the solver's input and how long it takes, so the same program verified one time and timed out the next)
            // (/prune: a procedure's proof has only the declarations it reaches, as Dafny's has, so it doesn't depend
            // on what else the program declares)
            // (the time limit is the solver's, of its query: SolverFactory. Boogie's /timeLimit is also how long it waits for
            // its own work before the query, the condition made and written out with the axioms it uses, and past it Boogie
            // ends the whole run; on a large program that work alone may take as long)
            options.Parse(new[] { "/proverOpt:PROVER_PATH=" + z3Path, cores, "/normalizeDeclarationOrder:0", "/prune:1" }.Concat(EveryFailure ? new[] { "/errorLimit:0" } : new string[0]).Concat(only).Concat(extra).ToArray());
            var limit = Math.Max(1, timeoutMs / 1000);
            SolverFactory.Use(options, (uint)limit * 1000);
            using var engine = new ExecutionEngine(options, new EmptyVerificationResultCache(), scheduler, false);
            if (Parser.Parse(program.Text, "csverify.bpl", out Microsoft.Boogie.Program parsed, false) != 0 || parsed == null)
            {
                throw new InvalidOperationException("the translated program doesn't parse:\n" + output);
            }
            // (a body this run doesn't check, a rerun's of a few procedures: left out, as resolving, type checking and
            // instantiating them all takes as long as for the whole program. Callers read the procedure's contract, which
            // stays; one inlined where it is called is read as its body, and stays too)
            var inlined = parsed.Procedures.Where(q => IsInline(q.Attributes)).Select(q => q.Name).ToHashSet();
            parsed.RemoveTopLevelDeclarations(d => d is Implementation i && !((ExecutionEngineOptions)options).UserWantsToCheckRoutine(i.VerboseName) &&
                                                   !IsInline(i.Attributes) && !inlined.Contains(i.Name));
            // (Boogie's pruning reaches an axiom from the symbols of its trigger; one with no trigger of its own, from
            // whatever it mentions)
            foreach (var axiom in parsed.Axioms)
            {
                if (!(axiom.Expr is QuantifierExpr { Triggers: { } }))
                {
                    axiom.Attributes = new QKeyValue(Token.NoToken, "include_dep", new List<object>(), axiom.Attributes);
                }
            }
            if (engine.ResolveAndTypecheck(parsed, "csverify.bpl", out _) != PipelineOutcome.ResolvedAndTypeChecked)
            {
                // (Boogie's engine prints its errors elsewhere: its first, read again)
                var first = TypeErrors(program.Text).FirstOrDefault();
                throw new InvalidOperationException(($"the translated program doesn't type check: {first.message} (line {first.line})\n" + output).TrimEnd());
            }
            // (a lambda checked where a comprehension applies it: its procedure, {:inline 1}, in place of each call of it)
            engine.Inline(parsed);
            var failures = new List<(MethodResult, VerificationDiagnostic)>();
            var lines = new Dictionary<VerificationDiagnostic, int>();
            var undecided = new List<string>();
            var facts = new List<string>();
            var stats = new PipelineStatistics();
            var progress = 0;
            var over = false;
            var given = parsed.Implementations.Where(i => ((ExecutionEngineOptions)options).UserWantsToCheckRoutine(i.VerboseName) && !i.IsSkipVerification(options)).ToList();
            var procedureAt = parsed.Implementations.GroupBy(i => i.Name).ToDictionary(g => g.Key, g => g.First().tok.line, StringComparer.Ordinal);
            var running = engine.InferAndVerify(output, parsed, stats, "csverify", info =>
            {
                var d = Diagnostic(program, info, limit);
                // (a failure is its procedure's, for what is verified again and what a later run replaces; the check that
                // failed may be another method's, a lambda's inlined where it is applied: reported as that one's, Verify)
                if (d.Item1 != null && d.Item2 != null && info.ImplementationName != null && procedureAt.TryGetValue(info.ImplementationName, out int head) &&
                    program.Lines.TryGetValue(head, out var procedure) && procedure.Method != null && procedure.Method != d.Item1)
                {
                    Attributed.AddOrUpdate(d.Item2, d.Item1);
                    d = (procedure.Method, d.Item2);
                }
                if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "2")
                {
                    Console.Error.WriteLine($"[boogie] {info.ImplementationName} {(split == null ? "whole" : "split")} {info.Kind} line {info.Tok.line}: {d.Item2?.Id} {d.Item2?.Message}");
                }
                Interlocked.Increment(ref progress);
                lock (failures)
                {
                    if (over)
                    {
                        return;
                    }
                    failures.Add(d);
                    if (d.Item2 != null)
                    {
                        lines[d.Item2] = info.Tok.line;
                    }
                    if (names != null && d.Item1 != null && info.ImplementationName != null)
                    {
                        names[d.Item1] = info.ImplementationName;
                    }
                    if (d.Item2?.Id == "CSV1900" && info.ImplementationName != null && !undecided.Contains(info.ImplementationName))
                    {
                        undecided.Add(info.ImplementationName);
                    }
                    if (d.Item2?.Id == Checks.Candidate && info.ImplementationName != null && !facts.Contains(info.ImplementationName))
                    {
                        facts.Add(info.ImplementationName);
                    }
                }
            }, "csverify", default);
            // (a run that goes on with nothing done for a long while has lost a solver's answer: Boogie waits for it, its
            // solvers idle, and would wait for ever. Not verified, then: what it was verifying is undecided)
            var idle = TimeSpan.FromSeconds(Math.Max(300, 5 * Math.Max(1, timeoutMs / 1000)));
            // (an error in one procedure's check ends that check: Boogie finishes the others, then throws it. Their outcomes
            // stand; the procedure without one is lost, and why is what it threw)
            string mishap = null;
            bool Ended()
            {
                try
                {
                    return running.Wait(idle);
                }
                catch (AggregateException e)
                {
                    mishap = string.Join("; ", e.Flatten().InnerExceptions.Select(x => $"{x.GetType().Name}: {x.Message.Split('\n')[0].Trim()}").Distinct());
                    if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") != null)
                    {
                        Console.Error.WriteLine("[run] " + e);
                    }
                    return true;
                }
            }
            for (var seen = -1; !Ended();)
            {
                var now = stats.VerifiedCount + stats.ErrorCount + stats.InconclusiveCount + stats.TimeoutCount + stats.OutOfResourceCount + stats.OutOfMemoryCount + Volatile.Read(ref progress);
                if (now == seen)
                {
                    mishap = $"no answer from its solvers in {idle.TotalSeconds:0} s";
                    break;
                }
                seen = now;
            }
            // (what is reported after this, by a run left behind, is not of this one)
            lock (failures)
            {
                over = true;
            }
            var decided = outcomes.Outcomes.Select(o => o.impl).ToHashSet();
            var lost = given.Where(i => !decided.Contains(i.VerboseName)).ToList();
            // (a fatal error is a solver's: Boogie says it of the run once every other procedure is done, as an error thrown)
            var outcome = mishap == null ? running.Result : PipelineOutcome.FatalError;
            if (outcome != PipelineOutcome.VerificationCompleted && outcome != PipelineOutcome.Done && (outcome != PipelineOutcome.FatalError || lost.Count == 0))
            {
                // (its reason first, on the line a diagnostic keeps: what Boogie wrote of the error)
                var why = output.ToString().Split('\n').Select(l => l.Trim()).Where(l => l.Length > 0).LastOrDefault(l => l.Contains("rror") || l.Contains("xception"));
                throw new InvalidOperationException("Boogie: " + outcome + (why == null ? "" : ": " + why) + "\n" + output);
            }
            // (a procedure Boogie didn't find correct, but for which no failure came that maps to a check: undecided, never
            // verified. A method is verified only where Boogie said so)
            var reported = new HashSet<string>(failures.Where(f => f.Item1 != null).Select(f => names != null && names.TryGetValue(f.Item1, out var n) ? n : null).Where(n => n != null));
            if (times != null)
            {
                lock (times)
                {
                    foreach (var (_, line, _, time) in outcomes.Outcomes)
                    {
                        if (program.Lines.TryGetValue(line, out var at) && at.Method != null)
                        {
                            times[at.Method] = (times.TryGetValue(at.Method, out var t) ? t : 0) + (long)time.TotalMilliseconds;
                        }
                    }
                }
            }
            foreach (var (impl, line, vc, _) in outcomes.Outcomes)
            {
                if (vc == VcOutcome.Correct && program.Contradictions.ContainsKey(impl))
                {
                    program.Contradicted[impl] = true;
                }
                if (vc == VcOutcome.Correct || reported.Contains(impl) || !program.Lines.TryGetValue(line, out var head) || head.Id != BoogieTranslator.Undecided || head.Method == null)
                {
                    continue;
                }
                if (failures.Any(f => f.Item1 == head.Method && f.Item2 != null))
                {
                    continue;
                }
                Undecided(impl, line, head, $"Boogie's outcome for '{impl}' was {vc}, with nothing reported");
            }
            foreach (var i in last ? lost : new List<Implementation>())
            {
                if (!program.Lines.TryGetValue(i.tok.line, out var head) || head.Id != BoogieTranslator.Undecided || head.Method == null)
                {
                    throw new InvalidOperationException($"Boogie: '{i.VerboseName}' wasn't checked: {mishap ?? output.ToString().Trim()}");
                }
                Undecided(i.VerboseName, i.tok.line, head, $"the check of '{i.VerboseName}' ended without an answer: {mishap ?? "a solver died"}");
            }
            void Undecided(string impl, int line, Check head, string why)
            {
                var silent = new VerificationDiagnostic("CSV1900", false, why, head.Span);
                failures.Add((head.Method, silent));
                lines[silent] = line;
                if (names != null)
                {
                    names[head.Method] = impl;
                }
                if (!undecided.Contains(impl))
                {
                    undecided.Add(impl);
                }
            }
            if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "2")
            {
                Console.Error.WriteLine(output + $"\n[stats] verified {stats.VerifiedCount} errors {stats.ErrorCount} inconclusive {stats.InconclusiveCount} timeouts {stats.TimeoutCount} outOfResource {stats.OutOfResourceCount} outOfMemory {stats.OutOfMemoryCount}");
            }
            // (one report of a check, however many paths fail it; and one of a kind at a
            // place: the first in the program)
            return (failures.Where(f => f.Item1 != null).OrderBy(f => lines[f.Item2]).GroupBy(f => (f.Item1, f.Item2.Id, f.Item2.Span.StartLinePosition, f.Item2.Span.EndLinePosition))
                .Select(g => g.First()).ToList(), undecided, facts, last ? new List<string>() : lost.Select(i => i.VerboseName).ToList(), !running.IsCompleted);
        }

        /// <summary>Is a procedure read as its body where it is called ({:inline 1})?</summary>
        private static bool IsInline(QKeyValue attributes)
        {
            for (; attributes != null; attributes = attributes.Next)
            {
                if (attributes.Key == "inline")
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>A failure as CsVerify reports it: the check of its line, of the kind Boogie says it is.</summary>
        private static (MethodResult, VerificationDiagnostic) Diagnostic(BoogieTranslator program, ErrorInformation info, int limit)
        {
            program.Lines.TryGetValue(info.Tok.line, out var at);
            var about = info.Aux.Select(a => program.Lines.TryGetValue(a.Tok.line, out var c) ? c : null).FirstOrDefault(c => c != null && c.Id == BoogieTranslator.Aux);
            string kind = info.Kind.ToString();
            if (at == null)
            {
                return (null, null);
            }
            // (a loop's inferred fact that doesn't hold: its line, for the next run to leave it out)
            if (at.Id == Checks.Candidate)
            {
                return (at.Method, new VerificationDiagnostic(Checks.Candidate, false, "an inferred fact that doesn't hold", at.Span) { FactLine = info.Tok.line });
            }
            // (a timeout, or running out of memory or resources: nothing was decided, which isn't verified)
            if (at.Id == BoogieTranslator.Undecided)
            {
                return (at.Method, new VerificationDiagnostic("CSV1900", false, info.Msg.Replace("after 0 seconds", $"after {limit} seconds"), at.Span));
            }
            var (id, message) = kind switch
            {
                "Precondition" when about?.ReportAs == "CSV1014" => ("CSV1014", $"{at.Message}: {about.Message}"),
                "Precondition" => ("CSV1001", $"{at.Message} might throw: its precondition{(about != null ? " (" + about.Message + ")" : "")} might not hold"),
                "Postcondition" when about?.ReportAs == "CSV1014" => ("CSV1014", about.Message),
                "Postcondition" => ("CSV1002", $"{about?.Message ?? "a postcondition"} might not hold on this return path"),
                // (an assert at a loop head is an invariant to Boogie: a well-definedness check there is still one)
                "InvariantEntry" when at.Id == "CSV1005" => ("CSV1005", $"{at.Message} might not hold on entry"),
                "InvariantMaintainance" when at.Id == "CSV1005" => ("CSV1006", $"{at.Message} might not be maintained by the loop"),
                _ => (at.Id, at.Message + (at.Id == "CSV1004" ? " might not hold" : "")),
            };
            var diagnostic = new VerificationDiagnostic(id, true, message + " (boogie)", at.Span);
            if (at.Causes.Count > 0)
            {
                diagnostic.Causes = at.Causes.OrderBy(x => x, StringComparer.Ordinal).ToList();
            }
            return (at.Method, diagnostic);
        }
    }
}
