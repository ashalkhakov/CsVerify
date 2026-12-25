using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Loops: their heads, invariants and measures, and the facts inferred for loops without invariants.</summary>
    internal sealed partial class Lowering
    {
        /// <summary>The blocks a loop is entered at other than its head (from before it).</summary>
        /// <summary>
        /// Each head's natural loop, as Boogie finds it: of the lowered blocks, those that go back to the head without
        /// passing it, by their jumps and where what they throw goes (a finally run on the way, a handler that continues).
        /// What a loop writes, and so all that's assumed at its head, is read of these: a block's place in the graph
        /// doesn't tell, as an inner loop's body and a finally come after the jump back. One entered past its head, by a
        /// goto, is not supported (CSV1901).
        /// </summary>
        private void Loops(ControlFlowGraph cfg, HashSet<int> heads)
        {
            var from = _p.Blocks.ToDictionary(b => b.Label, _ => new List<KBlock>());
            var to = _p.Blocks.ToDictionary(b => b.Label, _ => new List<KBlock>());
            var byLabel = _p.Blocks.ToDictionary(b => b.Label);
            var thrown = _throws.ToLookup(t => t.from, t => t.to);
            foreach (var b in _p.Blocks)
            {
                foreach (var target in (b.Jump is KGoto g ? g.Targets : new List<string>()).Concat(b.Starts || b.Label.StartsWith(KBlock.Start(b.Ordinal) + "$", System.StringComparison.Ordinal) ? thrown[b.Ordinal] : Enumerable.Empty<string>()).Distinct())
                {
                    to[b.Label].Add(byLabel[target]);
                    from[target].Add(b);
                }
            }
            HashSet<KBlock> Reached(IEnumerable<KBlock> starts, Dictionary<string, List<KBlock>> next, KBlock past)
            {
                var seen = new HashSet<KBlock>();
                var left = new Stack<KBlock>(starts);
                while (left.Count > 0)
                {
                    var b = left.Pop();
                    if (b != past && seen.Add(b))
                    {
                        next[b.Label].ForEach(left.Push);
                    }
                }
                return seen;
            }
            // (a way back to a head: from a block that is reached only through it)
            var back = new HashSet<(KBlock, KBlock)>();
            foreach (var h in heads.Where(h => byLabel.ContainsKey(KBlock.Start(h))))
            {
                var head = byLabel[KBlock.Start(h)];
                var without = Reached(new[] { _p.Blocks[0] }, to, head);
                var after = Reached(to[head.Label], to, head);
                var ends = from[head.Label].Where(x => x == head || after.Contains(x) && !without.Contains(x)).ToList();
                back.UnionWith(ends.Select(x => (x, head)));
                _p.LoopBodies[h] = Reached(ends, from, head).Where(after.Contains).Select(b => b.Ordinal).Append(h).ToHashSet();
            }
            // (without those, no cycle is left, unless one is entered at more than one block)
            foreach (var b in _p.Blocks)
            {
                to[b.Label].RemoveAll(x => back.Contains((b, x)));
                from[b.Label].RemoveAll(x => back.Contains((x, b)));
            }
            var reachable = Reached(new[] { _p.Blocks[0] }, to, null);
            var acyclic = new HashSet<KBlock>();
            for (bool more = true; more;)
            {
                more = false;
                foreach (var b in reachable.Where(b => !acyclic.Contains(b) && from[b.Label].All(x => acyclic.Contains(x) || !reachable.Contains(x))).ToList())
                {
                    more |= acyclic.Add(b);
                }
            }
            var cyclic = reachable.Where(b => !acyclic.Contains(b) && Reached(to[b.Label], to, null).Contains(b)).ToHashSet();
            var entered = cyclic.Where(b => from[b.Label].Any(acyclic.Contains)).OrderBy(b => b.Ordinal).Skip(1);
            foreach (var b in entered)
            {
                var at = cfg.Blocks[b.Ordinal];
                b.InsertStmt(0, KCheck.Of(
                    KLit.False,
                    "CSV1901",
                    at.Operations.FirstOrDefault()?.Syntax ?? at.BranchValue?.Syntax ?? _decl,
                    "a cycle with no single entry (a goto into a loop) is not supported"));
            }
        }

        // ------------------------------------------------------------------ loops

        /// <summary>The blocks a later block goes back to: loop heads.</summary>
        private static HashSet<int> LoopHeads(ControlFlowGraph cfg)
        {
            var heads = new HashSet<int>();
            foreach (var b in cfg.Blocks)
            {
                foreach (var s in new[] { b.FallThroughSuccessor, b.ConditionalSuccessor })
                {
                    if (s?.Destination != null && s.Destination.Ordinal <= b.Ordinal)
                    {
                        heads.Add(s.Destination.Ordinal);
                    }
                }
            }
            return heads;
        }

        /// <summary>The innermost loop a block is in: the latest head before it whose back edge comes from it or after it; -1 if none.</summary>
        private static int HeadOf(ControlFlowGraph cfg, HashSet<int> heads, BasicBlock b) =>
            heads.Where(h => h <= b.Ordinal && cfg.Blocks.Any(x => x.Ordinal >= b.Ordinal &&
                new[] { x.FallThroughSuccessor, x.ConditionalSuccessor }.Any(s => s?.Destination?.Ordinal == h))).DefaultIfEmpty(-1).Max();

        private readonly List<(int head, string var, KExpr value)> _entryValues = new List<(int, string, KExpr)>();

        /// <summary>
        /// A for, while or do loop without invariants: the facts inferred for it (StaticChecks.LoopFacts),
        /// as Houdini's candidates: from its condition (i &lt; n suggests i &lt;= n at the head), and for each integer in it,
        /// that it never goes below, or above, its value on entry. Those that hold on entry and at every back edge are kept.
        /// </summary>
        private void LoopFacts(HashSet<int> heads)
        {
            foreach (var h in heads.OrderBy(x => x))
            {
                if (_p.Invariants.ContainsKey(h) || !_p.LoopSyntax.TryGetValue(h, out var loop))
                {
                    continue;
                }
                var condition = loop switch { ForStatementSyntax f => f.Condition, WhileStatementSyntax w => w.Condition, DoStatementSyntax d => d.Condition, _ => null };
                if (condition == null || !(OperationAt(condition) is IOperation cond))
                {
                    continue;
                }
                var comparisons = new List<IBinaryOperation>();
                Conjuncts(cond, comparisons);
                var facts = new List<KSpec>();
                var paths = new List<IOperation>();
                try
                {
                    foreach (var b in comparisons)
                    {
                        var (l, r) = (Unconverted(b.LeftOperand), Unconverted(b.RightOperand));
                        foreach (var side in new[] { l, r })
                        {
                            if (!side.ConstantValue.HasValue && !paths.Any(p => p.Syntax.IsEquivalentTo(side.Syntax)))
                            {
                                paths.Add(side);
                            }
                        }
                        var (lv, rv) = (Spec(l, null), Spec(r, null));
                        var made = b.OperatorKind switch
                        {
                            BinaryOperatorKind.LessThan => new[] { Le(lv, Offset(0, rv)) },
                            BinaryOperatorKind.LessThanOrEqual => new[] { Le(lv, Offset(1, rv)) },
                            BinaryOperatorKind.GreaterThan => new[] { Ge(lv, Offset(0, rv)) },
                            BinaryOperatorKind.GreaterThanOrEqual => new[] { Ge(lv, Offset(-1, rv)) },
                            BinaryOperatorKind.NotEquals => new[] { Le(lv, Offset(0, rv)), Ge(lv, Offset(0, rv)) },
                            _ => new KOp[0],
                        };
                        facts.AddRange(made.Select(x => KSpec.Of(x, loop)));
                    }
                    // (what the loop changes: an integer that moves one way)
                    foreach (var path in paths.Where(p => !(p is ILiteralOperation)))
                    {
                        var v = Spec(path, null);
                        var entry = Declare($"lf${h}${_entryValues.Count}", _model.Compilation.GetSpecialType(SpecialType.System_Int64));
                        _entryValues.Add((h, entry, v));
                        facts.Add(KSpec.Of(Ge(v, new KVar(entry)), loop));
                        facts.Add(KSpec.Of(Le(v, new KVar(entry)), loop));
                    }
                }
                catch (NotTranslated)
                {
                    continue;
                }
                if (facts.Count > 0)
                {
                    _p.Candidates[h] = facts;
                }
            }
        }

        /// <summary>
        /// In a constructor, a field that isn't nullable and that a loop sets: not null at the loop's head, a candidate as
        /// LoopFacts' are (the loop forgets what the field held, and the constructor must return with it set).
        /// </summary>
        private void BuiltLoopFacts(HashSet<int> heads)
        {
            if (_m == null || _m.IsStatic || _m.ContainingType.IsValueType)
            {
                return;
            }
            foreach (var h in heads.OrderBy(x => x))
            {
                if (!_p.LoopSyntax.TryGetValue(h, out var loop) || !(OperationAt(loop) is IOperation body))
                {
                    continue;
                }
                var set = body.Descendants().OfType<IAssignmentOperation>().Select(a => a.Target).OfType<IMemberReferenceOperation>()
                    .Where(t => t.Instance is IInstanceReferenceOperation && IsField(t.Member) && MathTypes.SaysNotNull(FieldType(t.Member)))
                    .GroupBy(t => t.Member, SymbolEqualityComparer.Default).Select(g => g.First()).ToList();
                foreach (var t in set)
                {
                    var value = new KField { Field = t.Member, Instance = new KVar("this"), OnThis = true, At = loop, InstanceAt = loop };
                    if (!_p.Candidates.TryGetValue(h, out var facts))
                    {
                        _p.Candidates[h] = facts = new List<KSpec>();
                    }
                    facts.Add(KSpec.Of(NoNulls(value, FieldType(t.Member)), loop));
                }
            }
        }

        /// <summary>The variable is the value where the loop is entered, on each way in.</summary>
        private void AtLoopEntry(int head, string var, KExpr value)
        {
            foreach (var into in _p.Blocks.Where(x => x.Ordinal < head && x.Jump is KGoto g && g.Targets.Contains(KBlock.Start(head))))
            {
                into.AddStmt(KSpecStmt.AssumedFree(Eq(new KVar(var), value), _decl, argumentAt: _decl));
            }
        }

        private KExpr Offset(int k, KExpr rv) => k == 0 ? rv : Plus(rv, KLit.Of(k));

        private void Conjuncts(IOperation o, List<IBinaryOperation> comparisons)
        {
            o = Unconverted(o);
            if (o is IBinaryOperation { OperatorKind: BinaryOperatorKind.ConditionalAnd } and)
            {
                Conjuncts(and.LeftOperand, comparisons);
                Conjuncts(and.RightOperand, comparisons);
            }
            else if (o is IBinaryOperation b && b.OperatorMethod == null && IsIntegral(Unconverted(b.LeftOperand).Type) && IsIntegral(Unconverted(b.RightOperand).Type))
            {
                comparisons.Add(b);
            }
        }

        /// <summary>Each Spec.Invariant and loop Spec.Decreases, at the head of the innermost loop it is in.</summary>
        private void ReadLoopSpecs(ControlFlowGraph cfg, HashSet<int> heads)
        {
            foreach (var b in cfg.Blocks)
            {
                foreach (var op in b.Operations)
                {
                    if (SpecCall(op, "Decreases") is IInvocationOperation dec && HeadOf(cfg, heads, b) is int h && h >= 0)
                    {
                        var whole = OperationAt(dec.Syntax) as IInvocationOperation ?? throw new NotTranslated("a measure without its operation");
                        var measure = new List<KSpec>();
                        for (int k = 0; k < whole.Arguments.Length; k++)
                        {
                            measure.Add(KSpec.Of(Measure(whole.Arguments[k].Value), whole.Arguments[k].Value.Syntax));
                            Declare($"m${h}${k}", IsData(whole.Arguments[k].Value.Type) ? _model.Compilation.GetSpecialType(SpecialType.System_Int32) : whole.Arguments[k].Value.Type);
                        }
                        _p.Measures[h] = measure;
                    }
                    if (SpecCall(op, "Invariant") is IInvocationOperation inv)
                    {
                        var head = HeadOf(cfg, heads, b);
                        if (head < 0)
                        {
                            throw new NotTranslated("an invariant outside a loop");
                        }
                        if (!_p.Invariants.TryGetValue(head, out var list))
                        {
                            _p.Invariants[head] = list = new List<KSpec>();
                        }
                        _writtenInvariants.Add(head);
                        var arg = SpecArgument(inv);
                        list.Add(KSpec.Of(Spec(arg, null), arg.Syntax));
                    }
                }
            }
        }
    }
}
