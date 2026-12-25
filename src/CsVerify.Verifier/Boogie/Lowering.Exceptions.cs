using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Exceptions and finally: where a throw goes, catch dispatch by type and filter, edges through finally blocks.</summary>
    internal sealed partial class Lowering
    {
        /// <summary>
        /// A cast where exceptions are seen: where it fails, an InvalidCastException, which the handlers may catch; past
        /// it, it succeeded.
        /// </summary>
        private void CastThrows(KExpr ok, bool inSpec)
        {
            if (inSpec || _cfgBlock == null || !(ThrowTarget(_cfgBlock.EnclosingRegion) is string to))
            {
                return;
            }
            Emit(new KFork
            {
                Overflow = ok,
                Target = to,
                Exception = null,
            });
            Emit(KAssume.Of(ok, Why.Path));
        }

        // ------------------------------------------------------------------ exceptions

        private ControlFlowGraph _cfg;
        private BasicBlock _cfgBlock;
        private bool _exitUsed;
        private readonly Dictionary<(ControlFlowRegion of, ControlFlowRegion toRun, bool unfinished), string> _dispatch = new Dictionary<(ControlFlowRegion, ControlFlowRegion, bool), string>();

        /// <summary>The innermost try a region is in (not a handler of it: an exception there goes past it); null if none.</summary>
        private ControlFlowRegion TryOf(ControlFlowRegion r)
        {
            for (; r != null && !Outside(r); r = r.EnclosingRegion)
            {
                if (r.Kind == ControlFlowRegionKind.Try && r.EnclosingRegion?.Kind == ControlFlowRegionKind.TryAndCatch)
                {
                    return r;
                }
                if (r.Kind == ControlFlowRegionKind.Catch)
                {
                    r = r.EnclosingRegion; // (its TryAndCatch: go on outside it)
                } // (its TryAndCatch: go on outside it)
                else if (r.Kind == ControlFlowRegionKind.Finally)
                {
                    r = r.EnclosingRegion;
                }
            }
            return null;
        }

        /// <summary>
        /// Where an exception thrown in this region goes: its try's handlers, or the method's exit where it has
        /// EnsuresOnThrow; null where exceptions aren't seen (the path just ends).
        /// </summary>
        /// <param name="r">The region it is thrown in.</param>
        /// <param name="unfinished">Thrown by a call that has cleanup of its own yet to run when a filter here does (Lowering.Filters).</param>
        private string ThrowTarget(ControlFlowRegion r, bool unfinished = false)
        {
            if (_p.Ghost || _contract.IsPure || _contract.IsLemma || _cfg == null)
            {
                return null; // (proofs may not throw)
            } // (proofs may not throw)
            // (in a filter, before any try of its own: the exception is swallowed, the filter false)
            for (var q = r; q != null && q.Kind != ControlFlowRegionKind.Try; q = q.EnclosingRegion)
            {
                if (q.Kind == ControlFlowRegionKind.Filter)
                {
                    return Thrown(FilterFalse(q));
                }
            }
            return Thrown(Search(r, NoneToRun, unfinished && FilterBeyond(r)));
        }

        /// <summary>The ways exceptions go, from the graph's block each is thrown in: edges no block's jump shows (a call's is within its statement).</summary>
        private readonly HashSet<(int from, string to)> _throws = new HashSet<(int, string)>();

        private string Thrown(string target)
        {
            if (target != null && _cfgBlock != null)
            {
                _throws.Add((_cfgBlock.Ordinal, target));
            }
            return target;
        }

        /// <summary>
        /// The search for the handler of an exception, from a region outward: the handlers of each try, and past the last,
        /// the method's exit. The finallies it comes past run once a handler is found (the CLR's two passes); where no
        /// filter is left to run before them, nothing can tell, and each runs as it is come to.
        /// </summary>
        private string Search(ControlFlowRegion r, IReadOnlyList<ControlFlowRegion> toRun, bool unfinished)
        {
            if (toRun.Count > 0 && !FilterBeyond(r))
            {
                return Search(r, NoneToRun, false) is string found ? ((KGoto)Unwind(toRun, new KGoto(found))).Targets[0] : ((KGoto)Unwind(toRun, new KStop())).Targets[0];
            }
            var t = TryOf(r);
            // (a try with a finally, inside the handlers' try, or with none: the finally runs, then the exception goes on)
            var f = FinallyTryOf(r);
            if (f != null && (t == null || IsInside(f, t)))
            {
                var beyond = f.EnclosingRegion.EnclosingRegion ?? f.EnclosingRegion;
                if (FilterBeyond(r))
                {
                    return Search(beyond, toRun.Append(FinallyBeside(f)).ToList(), unfinished);
                }
                if (_throughFinally.TryGetValue(f, out var known))
                {
                    return known;
                }
                var outer = Search(beyond, NoneToRun, false);
                var via = (KGoto)Unwind(new[] { FinallyBeside(f) }, outer == null ? new KStop() : new KGoto(outer));
                Declare("ex$", _model.Compilation.GetTypeByMetadataName("System.Exception"));
                return _throughFinally[f] = via.Targets[0];
            }
            if (t == null)
            {
                if (_contract.ThrowEnsures.Count == 0)
                {
                    return null;
                }
                if (!_exitUsed)
                {
                    Declare("ex$", _model.Compilation.GetTypeByMetadataName("System.Exception"));
                }
                _exitUsed = true;
                return "x$exit";
            }
            return Dispatch(t, toRun, unfinished);
        }

        private readonly Dictionary<ControlFlowRegion, string> _throughFinally = new Dictionary<ControlFlowRegion, string>();

        /// <summary>The innermost try with a finally a region is in (not its finally: an exception there goes past it); null if none.</summary>
        private ControlFlowRegion FinallyTryOf(ControlFlowRegion r)
        {
            for (; r != null && !Outside(r); r = r.EnclosingRegion)
            {
                if (r.Kind == ControlFlowRegionKind.Try && r.EnclosingRegion?.Kind == ControlFlowRegionKind.TryAndFinally && !_erased.Contains(r.EnclosingRegion))
                {
                    return r;
                }
                if (r.Kind == ControlFlowRegionKind.Finally)
                {
                    r = r.EnclosingRegion;
                }
            }
            return null;
        }

        /// <summary>A region of another graph (a lambda's is in its method's): an exception leaves the lambda before it.</summary>
        private bool Outside(ControlFlowRegion r)
        {
            if (_cfg == null)
            {
                return false;
            }
            if (_ownRegions == null)
            {
                _ownRegions = new HashSet<ControlFlowRegion>(AllRegions(_cfg.Root).Append(_cfg.Root));
            }
            return !_ownRegions.Contains(r);
        }

        private HashSet<ControlFlowRegion> _ownRegions;

        /// <summary>Is region a inside region b?</summary>
        private static bool IsInside(ControlFlowRegion a, ControlFlowRegion b)
        {
            for (var r = a; r != null; r = r.EnclosingRegion)
            {
                if (r == b)
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>Where a filter that's false goes: its try's next handler, or outward.</summary>
        private string FilterFalse(ControlFlowRegion filter)
        {
            return FilterEnd(filter, false);
        }

        /// <summary>A try's handlers, in order: each catch tests the exception's type (and its filter); none taken, it goes on outward.</summary>
        /// <param name="tryRegion">The try.</param>
        /// <param name="toRun">The finallies that run before the handler taken does, innermost first.</param>
        /// <param name="unfinished">The call that threw is still to run its own.</param>
        private string Dispatch(ControlFlowRegion tryRegion, IReadOnlyList<ControlFlowRegion> toRun, bool unfinished)
        {
            var key = (tryRegion, toRun.FirstOrDefault(), unfinished);
            if (_dispatch.TryGetValue(key, out var label))
            {
                return label;
            }
            // (trys that begin together begin at one block)
            label = $"x${tryRegion.FirstBlockOrdinal}";
            if (_dispatch.ContainsValue(label))
            {
                label += $"$u{_dispatch.Count}";
            }
            _dispatch[key] = label;
            var outer = Search(tryRegion.EnclosingRegion.EnclosingRegion ?? tryRegion.EnclosingRegion, toRun, unfinished);
            var handlers = tryRegion.EnclosingRegion.NestedRegions.Where(x => x.Kind is ControlFlowRegionKind.Catch or ControlFlowRegionKind.FilterAndHandler).ToList();
            var ex = new KVar("ex$");
            Declare("ex$", _model.Compilation.GetTypeByMetadataName("System.Exception"));
            // (handler k: taken where the type matches, else on to the next; past the last, outward)
            for (int k = 0; k < handlers.Count; k++)
            {
                var h = handlers[k];
                var all = h.ExceptionType == null || h.ExceptionType.ToDisplayString() == "System.Exception";
                if (!all)
                {
                    _p.AddExceptionType(h.ExceptionType);
                }
                var test = all ? (KExpr)KLit.True : new KOp("sub", new KOp("dtype", ex), new KLit(TypeConst(h.ExceptionType)));
                string here = k == 0 ? label : $"{label}$n{k - 1}", take = $"{label}$h{k}", pass = $"{label}$t{k}";
                if (k > 0)
                {
                    _p.Blocks.Last(x => x.Label == here).Jump = new KGoto(take, pass);
                }
                else
                {
                    _p.AddBlock(KBlock.Of(here, tryRegion.FirstBlockOrdinal, jump: new KGoto(take, pass)));
                }
                var taken = new KBlock
                {
                    Label = take,
                    Ordinal = tryRegion.FirstBlockOrdinal,
                    Stmts = { KAssume.Of(test, Why.Path) },
                };
                _p.AddBlock(taken);
                var next = new KBlock
                {
                    Label = pass,
                    Ordinal = tryRegion.FirstBlockOrdinal,
                    Stmts = { KAssume.Of(Not(test), Why.Path) },
                };
                _p.AddBlock(next);
                if (k == handlers.Count - 1)
                {
                    next.Jump = outer == null ? new KStop() : new KGoto(outer);
                }
                else
                {
                    next.Jump = new KGoto($"{label}$n{k}");
                    _p.AddBlock(KBlock.Of($"{label}$n{k}", tryRegion.FirstBlockOrdinal));
                }
                // (a filter: its type matched, it runs; false, on to the next handler as if the type hadn't)
                if (h.Kind == ControlFlowRegionKind.FilterAndHandler)
                {
                    var caught = h.NestedRegions.First(x => x.Kind == ControlFlowRegionKind.Catch);
                    RunFilter(h.NestedRegions.First(x => x.Kind == ControlFlowRegionKind.Filter), taken, Unwind(toRun, Into(caught)), next.Jump, unfinished);
                }
                else
                {
                    taken.Jump = Unwind(toRun, Into(h));
                }
            }
            if (handlers.Count == 0)
            {
                _p.AddBlock(KBlock.Of(label, tryRegion.FirstBlockOrdinal, jump: outer == null ? new KStop() : new KGoto(outer)));
            }
            return label;
        }

        private static IEnumerable<ControlFlowRegion> AllRegions(ControlFlowRegion r) => r.NestedRegions.Concat(r.NestedRegions.SelectMany(AllRegions));

        // ------------------------------------------------------------------ finally

        /// <summary>Each finally's ways on: by the number its continuation variable holds, where to go after it.</summary>
        private readonly Dictionary<ControlFlowRegion, List<(int id, KJump then)>> _finExits = new Dictionary<ControlFlowRegion, List<(int, KJump)>>();
        private readonly List<(ControlFlowRegion fin, KBlock end)> _finEnds = new List<(ControlFlowRegion, KBlock)>();
        private int _edges;

        /// <summary>The finally a block is in (not one of a foreach's enumerator, which isn't there).</summary>
        private ControlFlowRegion FinallyOf(ControlFlowRegion r)
        {
            for (; r != null; r = r.EnclosingRegion)
            {
                if (r.Kind == ControlFlowRegionKind.Finally)
                {
                    return _erased.Contains(r.EnclosingRegion) ? null : r;
                }
            }
            return null;
        }

        private string Continuation(ControlFlowRegion fin) => Declare($"fin${fin.FirstBlockOrdinal}", _model.Compilation.GetSpecialType(SpecialType.System_Int32));

        /// <summary>Runs this finally, then goes on as given.</summary>
        private KJump ThroughFinally(ControlFlowRegion fin, KJump then, int ordinal)
        {
            if (!_finExits.TryGetValue(fin, out var exits))
            {
                _finExits[fin] = exits = new List<(int, KJump)>();
            }
            var id = exits.Count;
            exits.Add((id, then));
            var label = $"e${_edges++}";
            _p.AddBlock(new KBlock
            {
                Label = label,
                Ordinal = ordinal,
                Stmts =
                {
                    KAssign.Of(Continuation(fin), KLit.Of(id)),
                },
                Jump = new KGoto(KBlock.Start(fin.FirstBlockOrdinal)),
            });
            return new KGoto(label);
        }

        /// <summary>A way out of a block: through the finallies it leaves (innermost first), then to where it goes.</summary>
        private KJump Edge(BasicBlock from, ControlFlowBranch branch)
        {
            // (out of a filter: true, to its handler; false, on to the next)
            if (branch != null && FilterOf(from.EnclosingRegion) is ControlFlowRegion filter && (branch.Destination == null || FilterOf(branch.Destination.EnclosingRegion) != filter))
            {
                return new KGoto(FilterEnd(filter, branch.Destination != null));
            }
            if (branch == null)
            {
                return new KStop();
            }
            // (a throw, a rethrow and a finally's end are WayOut's; no other branch goes nowhere)
            if (branch.Destination == null)
            {
                throw new NotTranslated($"a branch with no destination ({branch.Semantics})");
            }
            var target = To(from, branch.Destination);
            var fins = branch.FinallyRegions.Where(f => !_erased.Contains(f.EnclosingRegion)).ToList();
            for (int k = fins.Count - 1; k >= 0; k--)
            {
                target = ThroughFinally(fins[k], target, from.Ordinal);
            }
            return target;
        }

        /// <summary>Each finally's end: to each way on, where its continuation says (nowhere, if nothing runs it).</summary>
        private void FinallyEnds()
        {
            foreach (var (fin, end) in _finEnds)
            {
                var exits = _finExits.TryGetValue(fin, out var x) ? x : new List<(int id, KJump then)>();
                if (exits.Count == 0)
                {
                    end.Jump = new KStop();
                    continue;
                }
                var v = Continuation(fin);
                var labels = new List<string>();
                foreach (var (id, then) in exits)
                {
                    var label = $"{end.Label}$f{id}";
                    labels.Add(label);
                    var fb = new KBlock
                    {
                        Label = label,
                        Ordinal = end.Ordinal,
                        Stmts = { KAssume.Of(Eq(new KVar(v), KLit.Of(id)), Why.Path) },
                        Jump = then,
                    };
                    // (a return through the finally: the tasks are awaited by now, CSV1026)
                    if (then is KReturn)
                    {
                        TasksAwaited(fb);
                    }
                    _p.AddBlock(fb);
                }
                end.Jump = new KGoto(labels.ToArray());
            }
        }

        /// <summary>A jump to a block, or a return where it is to the exit.</summary>
        private KJump To(BasicBlock from, BasicBlock to)
        {
            if (to.Kind == BasicBlockKind.Exit)
            {
                // (where a return is reported: the return statement or its value; a return; at its block's
                // last operation; falling off the end, at the method)
                var at = from.BranchValue?.Syntax.Parent as ReturnStatementSyntax as SyntaxNode ?? from.BranchValue?.Syntax ??
                         (from.FallThroughSuccessor?.Semantics == ControlFlowBranchSemantics.Return ? from.Operations.LastOrDefault()?.Syntax : null) ?? _decl;
                return KReturn.Of(at);
            }
            return new KGoto(KBlock.Start(to.Ordinal));
        }
    }
}
