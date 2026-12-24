using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Exception filters. The CLR handles an exception in two passes (Fruja and Boerger): the first looks outward for a
    /// handler, running filters, in the state the exception was thrown in; the second runs the finallies on the way to
    /// the handler found, then the handler.
    /// </summary>
    internal sealed partial class Lowering
    {
        private static readonly ControlFlowRegion[] NoneToRun = new ControlFlowRegion[0];

        /// <summary>Each filter's ways on, by the number its search variable holds: where to when it is true, and when it is false.</summary>
        private readonly Dictionary<ControlFlowRegion, List<(KJump yes, KJump no)>> _searches = new Dictionary<ControlFlowRegion, List<(KJump, KJump)>>();
        private readonly HashSet<ControlFlowRegion> _filterEnds = new HashSet<ControlFlowRegion>();

        private static ControlFlowRegion FinallyBeside(ControlFlowRegion tryRegion) => tryRegion.EnclosingRegion.NestedRegions.First(x => x.Kind == ControlFlowRegionKind.Finally);

        /// <summary>The filter a region is in; null if none.</summary>
        private static ControlFlowRegion FilterOf(ControlFlowRegion r)
        {
            while (r != null && r.Kind != ControlFlowRegionKind.Filter)
            {
                r = r.EnclosingRegion;
            }
            return r;
        }

        /// <summary>
        /// May a filter run for an exception thrown in this region, before a finally on its way does? (One that awaits is no
        /// finally of the CLR's: the compiler catches the exception, runs it, and throws the exception anew.)
        /// </summary>
        private bool FilterBeyond(ControlFlowRegion r)
        {
            while (true)
            {
                ControlFlowRegion t = TryOf(r), f = FinallyTryOf(r);
                if (f != null && (t == null || IsInside(f, t)))
                {
                    if (Awaits(FinallyBeside(f)))
                    {
                        return false;
                    }
                    r = f.EnclosingRegion.EnclosingRegion ?? f.EnclosingRegion;
                    continue;
                }
                if (t == null)
                {
                    return false;
                }
                if (t.EnclosingRegion.NestedRegions.Any(x => x.Kind == ControlFlowRegionKind.FilterAndHandler))
                {
                    return true;
                }
                r = t.EnclosingRegion.EnclosingRegion ?? t.EnclosingRegion;
            }
        }

        private IEnumerable<IOperation> OperationsIn(ControlFlowRegion r) =>
            _cfg.Blocks.Where(b => b.Ordinal >= r.FirstBlockOrdinal && b.Ordinal <= r.LastBlockOrdinal).SelectMany(b => b.BranchValue == null ? b.Operations : b.Operations.Append(b.BranchValue))
                .SelectMany(o => o.DescendantsAndSelf());

        private bool Awaits(ControlFlowRegion r) => OperationsIn(r).Any(o => o is IAwaitOperation);

        private bool Catches(ControlFlowRegion r) => AllRegions(r).Any(x => x.Kind == ControlFlowRegionKind.TryAndCatch);

        private string ExceptionVar(string name) => Declare(name, _model.Compilation.GetTypeByMetadataName("System.Exception"));

        /// <summary>
        /// Runs these finallies, innermost first, then goes on as given: with the exception that was thrown, where one of
        /// them throws and catches another meanwhile.
        /// </summary>
        private KJump Unwind(IReadOnlyList<ControlFlowRegion> finallies, KJump then)
        {
            foreach (var fin in finallies.Reverse())
            {
                if (!Catches(fin))
                {
                    then = ThroughFinally(fin, then, fin.FirstBlockOrdinal);
                    continue;
                }
                var kept = ExceptionVar($"ex$k{fin.FirstBlockOrdinal}");
                then = ThroughFinally(fin, With(KAssign.Of(ExceptionVar("ex$"), new KVar(kept)), then, fin.FirstBlockOrdinal), fin.FirstBlockOrdinal);
                then = With(KAssign.Of(kept, new KVar(ExceptionVar("ex$"))), then, fin.FirstBlockOrdinal);
            }
            return then;
        }

        /// <summary>A block of its own that does this, then goes on as given.</summary>
        private KJump With(KStmt s, KJump then, int ordinal)
        {
            var label = $"e${_edges++}";
            _p.AddBlock(new KBlock { Label = label, Ordinal = ordinal, Stmts = { s }, Jump = then });
            return new KGoto(label);
        }

        /// <summary>To a handler: the exception it caught kept for its throw;, where it may catch others.</summary>
        private KJump Into(ControlFlowRegion handler)
        {
            var start = new KGoto(KBlock.Start(handler.FirstBlockOrdinal));
            return Catches(handler) ? With(KAssign.Of(ExceptionVar($"ex$k{handler.FirstBlockOrdinal}"), new KVar(ExceptionVar("ex$"))), start, handler.FirstBlockOrdinal) : start;
        }

        /// <summary>A throw; in a region: of the exception its handler caught.</summary>
        private void Rethrown(ControlFlowRegion r)
        {
            while (r != null && r.Kind != ControlFlowRegionKind.Catch)
            {
                r = r.EnclosingRegion;
            }
            if (r != null && Catches(r))
            {
                Emit(KAssign.Of(ExceptionVar("ex$"), new KVar(ExceptionVar($"ex$k{r.FirstBlockOrdinal}"))));
            }
        }

        private string SearchOf(ControlFlowRegion filter) => Declare($"srch${filter.FirstBlockOrdinal}", _model.Compilation.GetSpecialType(SpecialType.System_Int32));

        private static string FilterEndLabel(ControlFlowRegion filter, bool taken) => $"flt${filter.FirstBlockOrdinal}${(taken ? "t" : "f")}";

        /// <summary>Where a filter goes, once it gives its value.</summary>
        private string FilterEnd(ControlFlowRegion filter, bool taken)
        {
            _filterEnds.Add(filter);
            return FilterEndLabel(filter, taken);
        }

        /// <summary>From this block, whose exception a filter's type matches, runs the filter: true, on to its handler; false, on with the search.</summary>
        private void RunFilter(ControlFlowRegion filter, KBlock from, KJump yes, KJump no, bool unfinished)
        {
            if (unfinished && SeesUnfinished(filter, out var why))
            {
                // (what it reads isn't known: it may be true or false, and what it writes is anything)
                if (why != null)
                {
                    from.Stmts.Add(KCheck.Of(KLit.False, "CSV1041", FilterSyntax(filter), why));
                }
                foreach (var local in OperationsIn(filter).Select(AssignedLocal).Where(x => x != null).Distinct(SymbolEqualityComparer.Default))
                {
                    from.Stmts.Add(KHavoc.Of(Local(local)));
                }
                string taken = $"e${_edges++}", not = $"e${_edges++}";
                _p.AddBlock(KBlock.Of(taken, filter.FirstBlockOrdinal, jump: yes));
                _p.AddBlock(KBlock.Of(not, filter.FirstBlockOrdinal, jump: no));
                from.Jump = new KGoto(taken, not);
                return;
            }
            if (!_searches.TryGetValue(filter, out var ways))
            {
                _searches[filter] = ways = new List<(KJump, KJump)>();
            }
            from.Stmts.Add(KAssign.Of(SearchOf(filter), KLit.Of(ways.Count)));
            from.Stmts.Add(KAssign.Of(ExceptionVar($"ex$k{filter.FirstBlockOrdinal}"), new KVar(ExceptionVar("ex$"))));
            from.Jump = new KGoto(KBlock.Start(filter.FirstBlockOrdinal));
            ways.Add((yes, no));
        }

        /// <summary>Each filter's ends: to each way on, where its search says, with the exception it was asked of (one it threw itself is lost).</summary>
        private void FilterEnds()
        {
            foreach (var filter in _filterEnds.OrderBy(f => f.FirstBlockOrdinal))
            {
                var ways = _searches.TryGetValue(filter, out var x) ? x : new List<(KJump yes, KJump no)>();
                foreach (var taken in new[] { true, false })
                {
                    var end = KBlock.Of(FilterEndLabel(filter, taken), filter.FirstBlockOrdinal);
                    _p.AddBlock(end);
                    if (ways.Count == 0)
                    {
                        end.Jump = new KStop();
                        continue;
                    }
                    end.Stmts.Add(KAssign.Of(ExceptionVar("ex$"), new KVar(ExceptionVar($"ex$k{filter.FirstBlockOrdinal}"))));
                    var labels = new List<string>();
                    for (int k = 0; k < ways.Count; k++)
                    {
                        labels.Add($"{end.Label}{k}");
                        _p.AddBlock(new KBlock
                        {
                            Label = labels[k],
                            Ordinal = filter.FirstBlockOrdinal,
                            Stmts = { KAssume.Of(Eq(new KVar(SearchOf(filter)), KLit.Of(k)), Why.Path) },
                            Jump = taken ? ways[k].yes : ways[k].no,
                        });
                    }
                    end.Jump = new KGoto(labels.ToArray());
                }
            }
        }

        // ------------------------------------------------------------------ a call's own cleanup

        /// <summary>
        /// May a method, throwing, have cleanup left to run while a caller's filter does: a finally, a using or a lock, its
        /// own or of what it calls? (An async one's exception is thrown anew where it is awaited.)
        /// </summary>
        private static bool CleansUp(IMethodSymbol m) =>
            !m.IsAsync && (KernelTypes.Fields == null || Engine.IsOverridable(m) || KernelTypes.Fields.CallsOf(m).unknown ||
                KernelTypes.Fields.Runs(m).Any(r => r.DeclaringSyntaxReferences.Any(d => d.GetSyntax().DescendantNodes().Any(Cleanup))));

        private static bool Cleanup(SyntaxNode n) =>
            n is FinallyClauseSyntax or UsingStatementSyntax or LockStatementSyntax or CommonForEachStatementSyntax || n is LocalDeclarationStatementSyntax { UsingKeyword.RawKind: not 0 };

        private static SyntaxNode FilterSyntax(ControlFlowRegion filter, ControlFlowGraph cfg) =>
            cfg.Blocks[filter.LastBlockOrdinal].BranchValue?.Syntax.FirstAncestorOrSelf<CatchFilterClauseSyntax>() ??
            Enumerable.Range(filter.FirstBlockOrdinal, filter.LastBlockOrdinal - filter.FirstBlockOrdinal + 1).Select(k => cfg.Blocks[k])
                .SelectMany(b => b.BranchValue == null ? b.Operations : b.Operations.Append(b.BranchValue)).Select(o => o.Syntax.FirstAncestorOrSelf<CatchFilterClauseSyntax>()).FirstOrDefault(c => c != null);

        private SyntaxNode FilterSyntax(ControlFlowRegion filter) => FilterSyntax(filter, _cfg) ?? _decl;

        private static ISymbol AssignedLocal(IOperation o) => o switch
        {
            IAssignmentOperation { Target: var t } => Variable(t),
            IIncrementOrDecrementOperation { Target: var t } => Variable(t),
            IArgumentOperation { Parameter.RefKind: RefKind.Ref or RefKind.Out, Value: var v } => Variable(v),
            IDeclarationPatternOperation { DeclaredSymbol: { } s } => s,
            _ => null,
        };

        private static ISymbol Variable(IOperation o) => o switch
        {
            ILocalReferenceOperation l => l.Local,
            IParameterReferenceOperation p => p.Parameter,
            IDeclarationExpressionOperation d => Variable(d.Expression),
            _ => null,
        };

        /// <summary>
        /// Does a filter, run while a call its try made is only half done, see any of what that call may have changed?
        /// </summary>
        /// <param name="filter">The filter.</param>
        /// <param name="why">Set where it does more than look: it calls code that relies on that state, or changes state the try's code uses.</param>
        private bool SeesUnfinished(ControlFlowRegion filter, out string why)
        {
            why = null;
            if (!(FilterSyntax(filter) is CatchFilterClauseSyntax { Parent: CatchClauseSyntax { Parent: TryStatementSyntax tried } } clause) || KernelTypes.Fields == null)
            {
                return true;
            }
            var type = _m.ContainingType;
            var ran = KernelTypes.Fields.EffectsOf(new SyntaxNode[] { tried.Block }, type);
            var asked = KernelTypes.Fields.EffectsOf(new SyntaxNode[] { clause.FilterExpression }, type);
            var model = ModelAt(clause);
            var calls = clause.FilterExpression.DescendantNodesAndSelf().OfType<ExpressionSyntax>().Select(e => model.GetSymbolInfo(e).Symbol).OfType<IMethodSymbol>()
                .Where(m => m.DeclaringSyntaxReferences.Length > 0).SelectMany(m => KernelTypes.Fields.Runs(m)).Distinct<IMethodSymbol>(SymbolEqualityComparer.Default).ToList();
            bool Locks(IEnumerable<SyntaxNode> code) => code.Any(c => c.DescendantNodesAndSelf().Any(n => n is LockStatementSyntax));
            var (called, _) = KernelTypes.Fields.CallsIn(tried.Block, type);
            var within = called.SelectMany(m => KernelTypes.Fields.Runs(m)).SelectMany(m => m.DeclaringSyntaxReferences).Select(r => r.GetSyntax());
            // (what it calls may rely on more than it reads: its object's invariant, its lock's)
            bool relies = calls.Any(m => ran.all && m.ContainingType.GetMembers().Any(FieldEffects.IsHeapField) || FieldEffects.FieldsOf(m.ContainingType).Any(ran.writes.Contains)) ||
                          Locks(calls.SelectMany(m => m.DeclaringSyntaxReferences).Select(r => r.GetSyntax())) && Locks(within);
            bool reads = asked.reads.Count > 0 && ran.all || asked.reads.Overlaps(ran.writes) || KernelTypes.Fields.ReadsArraysIn(clause.FilterExpression, calls);
            bool changes = asked.all || asked.writes.Count > 0 && ran.all || asked.writes.Overlaps(ran.writes) || asked.writes.Overlaps(ran.reads);
            // (a variable the call was handed a reference to, or that a lambda captures)
            bool variables = OperationsIn(filter).Select(Variable).Where(v => v != null).Any(v => tried.Block.DescendantNodes().OfType<IdentifierNameSyntax>().Any(n =>
                n.Identifier.ValueText == v.Name && SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(n).Symbol, v) &&
                (n.Parent is ArgumentSyntax { RefKindKeyword.RawKind: not 0 } || n.Ancestors().TakeWhile(a => a != tried).Any(a => a is AnonymousFunctionExpressionSyntax)))) ||
                OperationsIn(filter).Select(Variable).Any(v => v != null && Captured(v));
            if (relies || changes)
            {
                why = $"filter '{clause.FilterExpression}' runs before the cleanup of the call that threw (its finally, using and lock), and " +
                      (changes ? "may change state that call uses" : "calls code that relies on state that call may have left half changed");
            }
            return relies || changes || reads || variables;
        }

        private bool Captured(ISymbol v) => _decl.DescendantNodes().OfType<AnonymousFunctionExpressionSyntax>()
            .Any(f => f.DescendantNodes().OfType<IdentifierNameSyntax>().Any(n => n.Identifier.ValueText == v.Name && SymbolEqualityComparer.Default.Equals(ModelAt(n).GetSymbolInfo(n).Symbol, v)));
    }
}
