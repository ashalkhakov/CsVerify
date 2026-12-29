using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.RegularExpressions;
using CsVerify.Verifier.Boogie;
using Microsoft.Boogie;
using Xunit;
using Xunit.Abstractions;

namespace CsVerify.Tests
{
    /// <summary>
    /// The axioms every translated program has are consistent: PreludeModel.bpl defines each function they speak of, and
    /// Boogie proves each axiom of the definitions.
    /// </summary>
    public class PreludeModelTests
    {
        private readonly ITestOutputHelper _out;

        public PreludeModelTests(ITestOutputHelper output)
        {
            _out = output;
        }

        [Fact]
        public void EachAxiom_HoldsInTheModel()
        {
            var (text, axioms) = Obligations(BoogiePrinter.WholePrelude(), out var unused);
            Assert.Empty(unused);
            Assert.True(axioms.Count > 80, $"only {axioms.Count} axioms");
            var failed = Unproved(text);
            _out.WriteLine($"{axioms.Count} axioms");
            Assert.True(failed.Count == 0, string.Join("\n", failed.Select(f => axioms.TryGetValue(f, out var a) ? a : f)));
        }

        /// <summary>The model's own definitions prove no contradiction, and no hint of its proofs does.</summary>
        [Fact]
        public void TheModel_ProvesNoContradiction()
        {
            var (text, axioms) = Obligations(BoogiePrinter.WholePrelude(), out _);
            text = Regex.Replace(text, @"(?m)^  assert .*;\n}$", "  assert false;\n}");
            Assert.Equal(axioms.Keys.OrderBy(x => x), Unproved(text).Where(axioms.ContainsKey).OrderBy(x => x));
        }

        /// <summary>The model tells: axioms that prove too much don't hold in it (the first is one the prelude had).</summary>
        [Theory]
        [InlineData("axiom (forall a: Ref, b: Ref :: { scat(a, b) } scat(a, b) != null && slen(scat(a, b)) == sl(a) + sl(b));")]
        [InlineData("axiom (forall a: Ref, b: Ref :: { slen(a), slen(b) } slen(a) == slen(b) ==> a == b);")]
        [InlineData("axiom (forall x: int :: { $box.int(x) } $box.int(x) == $box.Ref(null));")]
        [InlineData("axiom (forall o: Ref :: { $eqc(o) } $eqc(o) == o);")]
        [InlineData("axiom (forall r: Ref :: { $arr(r) } $arr(r) ==> len(r) == 0);")]
        [InlineData("axiom (forall r: Ref :: { $coll(r) } $coll(r) ==> $seq(r));")]
        [InlineData("axiom (forall t: int, b: Box :: { $ofarg(t, b) } $ofarg(t, b));")]
        public void AnAxiomThatProvesTooMuch_DoesNot(string axiom)
        {
            var (text, axioms) = Obligations(BoogiePrinter.WholePrelude() + "\n" + axiom, out _, only: axiom);
            Assert.Equal(new[] { axiom }, Unproved(text).Select(f => axioms.TryGetValue(f, out var a) ? a : f));
        }

        /// <summary>The model's definitions, and a procedure for each axiom that asserts it.</summary>
        private static (string text, Dictionary<string, string> axioms) Obligations(string prelude, out List<string> unused, string only = null)
        {
            var model = File.ReadAllText(Path.Combine(Harness.RepoRoot(), "tests", "CsVerify.Tests", "PreludeModel.bpl")).Replace("\r\n", "\n");
            var defined = Regex.Matches(model, @"(?m)^(?:function (?:\{:\w+\} )?|const |type |datatype )([^\s(:;{]+)").Select(m => m.Groups[1].Value).ToHashSet();
            var hints = Regex.Matches(model, @"(?m)^//@ (where|proof) (.*?) : (.*)$").Select(m => (kind: m.Groups[1].Value, of: m.Groups[2].Value, text: m.Groups[3].Value)).ToList();
            var choices = Regex.Matches(model, @"(?m)^//@ choice (\S+) : (.*)$").Select(m => (function: m.Groups[1].Value, seen: m.Groups[2].Value)).ToList();
            var used = new HashSet<string>();
            var text = new StringBuilder(model + "\n");
            var axioms = new Dictionary<string, string>();
            foreach (var written in prelude.Split('\n').Select(l => Regex.Replace(l, @"\s*//.*$", "")).Where(l => l.Length > 0 && !l.StartsWith("var ")))
            {
                var name = Regex.Match(written, @"^(?:function (?:\{:.*?\} )?|const |type )([^\s(:;<{]+)").Groups[1].Value;
                if (name.Length > 0)
                {
                    // (one with a definition is its own; the generic box, for each type of field, is written below)
                    if (written.TrimEnd().EndsWith("}") || written.Contains(":builtin") || written.Contains(":bvbuiltin"))
                    {
                        text.AppendLine(written);
                    }
                    else if (name.StartsWith("$unrow.") || name.StartsWith("$row."))
                    {
                        text.AppendLine(Row(written, prelude, name));
                    }
                    else if (!defined.Contains(name) && Regex.Match(prelude, @"axiom \(forall b: Box :: \{ " + Regex.Escape(name) + @"\(b\) \} (\S+) <= \S+ && \S+ <= (\S+)\);") is { Success: true } range)
                    {
                        // (a box read as an integer type's value)
                        var (lo, hi) = (range.Groups[1].Value, range.Groups[2].Value);
                        text.AppendLine($"function {{:inline}} {name}(b: Box): int {{ if b is ofInt && {lo} <= b->i && b->i <= {hi} then b->i else {lo} }}");
                    }
                    else
                    {
                        // (one no axiom speaks of: any will do)
                        bool free = !prelude.Split('\n').Any(l => l.StartsWith("axiom ") && Regex.IsMatch(l, "(?<![\\w.$#])" + Regex.Escape(name) + "(?![\\w.$#])"));
                        Assert.True(defined.Contains(name) || free || name is "$Box" or "$Unbox", $"PreludeModel.bpl doesn't define {name}");
                        if (!defined.Contains(name) && free)
                        {
                            text.AppendLine(written);
                        }
                    }
                    continue;
                }
                Assert.StartsWith("axiom ", written);
                if (only != null && written != only)
                {
                    continue;
                }
                foreach (var one in Instances(written))
                {
                    var (parameters, body) = Parts(one);
                    // (what a hint speaks of holds only where the axiom's premise does)
                    var premise = body.IndexOf(" ==> ", StringComparison.Ordinal) is > 0 and var arrow && !body.StartsWith("(") ? body.Substring(0, arrow) : "true";
                    foreach (var choice in choices.Where(c => body.Contains(c.function + "(")))
                    {
                        var chosen = Regex.Replace(premise == "true" ? body : body.Substring(premise.Length + " ==> ".Length), Regex.Escape(choice.function) + @"\([^()]*\)", "$$chosen");
                        body = $"{premise} ==> (exists $chosen: int :: {{ {choice.seen} }} {chosen})";
                    }
                    var id = "axiom$" + axioms.Count;
                    axioms[id] = written;
                    var mine = hints.Where(h => one.Contains(h.of)).ToList();
                    used.UnionWith(mine.Select(h => h.of));
                    text.AppendLine($"procedure {id}({parameters})\n{string.Concat(mine.Where(h => h.kind == "where").Select(h => $"  requires {h.text};\n"))}{{\n" +
                                    $"{string.Concat(mine.Where(h => h.kind == "proof").Select(h => $"  if ({premise}) {{ {h.text} }}\n"))}  assert {body};\n}}");
                }
            }
            unused = hints.Select(h => h.of).Except(used).ToList();
            return (text.ToString().Replace("\r\n", "\n"), axioms);
        }

        /// <summary>A collection's row of boxes as its element type's values, or back: at each index.</summary>
        private static string Row(string declared, string prelude, string name)
        {
            var at = Regex.Match(prelude, Regex.Escape(name) + @"\(r\)\[i\] == (\S+)\(r\[i\]\)\);").Groups[1].Value;
            Assert.NotEqual("", at);
            return declared.Replace("function ", "function {:inline} ").TrimEnd(';') + $" {{ (lambda i: int :: {at}(r[i])) }}";
        }

        /// <summary>A generic axiom, of each type a heap field has; any other, itself.</summary>
        private static IEnumerable<string> Instances(string axiom) =>
            !axiom.Contains("forall<T>") ? new[] { axiom }
                : new[] { ("int", "Int", "fi", "0"), ("bool", "Bool", "fb", "false"), ("Ref", "Ref", "fr", "nul()"), ("Box", "Box", "fx", "ofInt(0)"), ("float24e8", "Float", "ff", "0x0.0e0f24e8"), ("float53e11", "Double", "fd", "0x0.0e0f53e11") }
                    .Select(t => Regex.Replace(Regex.Replace(axiom.Replace("<T>", "").Replace("x: T", "x: " + t.Item1), @"\$Unbox\(\$Box\(x\)\)", $"(if field{t.Item2}(x) is field{t.Item2} then field{t.Item2}(x)->{t.Item3} else {t.Item4})"), @"\$Box\(x\)", $"field{t.Item2}(x)"));

        /// <summary>An axiom's bound variables, and what it says of them, without its triggers.</summary>
        private static (string parameters, string body) Parts(string axiom)
        {
            var body = axiom.Substring("axiom ".Length).TrimEnd().TrimEnd(';');
            if (Regex.Match(body, @"^\(forall ([^:]*(?::[^:]+)*?) :: (.*)\)$") is not { Success: true } all)
            {
                return ("", body);
            }
            var says = all.Groups[2].Value;
            while (says.StartsWith("{"))
            {
                says = says.Substring(says.IndexOf('}') + 1).TrimStart();
            }
            return (all.Groups[1].Value, says);
        }

        /// <summary>The procedures of a Boogie program that aren't proved.</summary>
        private static List<string> Unproved(string text)
        {
            var output = new StringWriter();
            var options = new CommandLineOptions(output, new ConsolePrinter());
            Assert.True(options.Parse(new[] { "/timeLimit:60", "/vcsCores:3", "/proverOpt:PROVER_PATH=" + Solver() }), output.ToString());
            using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
            Assert.True(Parser.Parse(text, "model.bpl", out Microsoft.Boogie.Program program, false) == 0, "the model doesn't parse");
            Assert.True(engine.ResolveAndTypecheck(program, "model.bpl", out _) == PipelineOutcome.ResolvedAndTypeChecked,
                string.Join("\n", BoogieRunner.TypeErrors(text).Select(e => $"{e.message}: {(e.line == 0 ? "" : text.Split('\n')[e.line - 1])}")));
            engine.Inline(program);
            var failed = new HashSet<string>();
            var stats = new PipelineStatistics();
            engine.InferAndVerify(output, program, stats, "model", e =>
            {
                lock (failed)
                {
                    failed.Add(e.ImplementationName);
                }
            }, "model").Wait();
            // (each one asked, and answered)
            Assert.Equal(program.Implementations.Count(), stats.VerifiedCount + failed.Count);
            return failed.ToList();
        }

        private static string Solver() => CsVerify.Verifier.Z3.Find(null);
    }
}
