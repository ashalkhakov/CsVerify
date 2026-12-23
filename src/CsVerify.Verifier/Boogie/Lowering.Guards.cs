using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Guard clauses (Guard): as preconditions, as calls in code, and at a call that expects what they throw.</summary>
    internal sealed partial class Lowering
    {
        /// <summary>
        /// A precondition's clause: what it says; of a guard's, that the guard passes. One the kernel can't say is true:
        /// callers aren't told of it, and the guard still stops what it stops.
        /// </summary>
        private KExpr Clause(IOperation clause)
        {
            if (!(Guard.Of(clause) is Guard guard))
            {
                return Spec(clause, null);
            }
            try
            {
                return Passes(guard);
            }
            catch (NotTranslated)
            {
                return KLit.True;
            }
        }

        /// <summary>What holds where a guard doesn't throw, of the values its parameters have here.</summary>
        private KExpr Passes(Guard g)
        {
            if (g.Test != null)
            {
                var test = Spec(g.Test, null);
                return g.Passes ? test : Not(test);
            }
            if (g.Value != null)
            {
                return NotNull(Spec(g.Value, null));
            }
            var given = g.Arguments.ToDictionary(a => a.Parameter.Ordinal, a => a.Value);
            if (g.Inner != null)
            {
                return Given(g.Inner.SelectMany(x => x.Parameters), given, () => AndAll(g.Inner.Select(Passes)));
            }
            if (_contractOf(g.Called.OriginalDefinition) is { IsStub: true } stub)
            {
                return Given(stub.Stub.Parameters, given, () => AndAll(stub.Ensures.Select(e => Spec(e.Expr, null))));
            }
            if (Guards.Relation(g.Called) is (string relation, bool zero))
            {
                return new KOp(relation, Spec(given[0], null), zero ? KLit.Zero : Spec(given[1], null));
            }
            return NotNull(Spec(Guards.Plain(given[0]), null));
        }

        /// <summary>What is read of a callee's contract, its parameters the arguments it is given.</summary>
        private KExpr Given(IEnumerable<IParameterSymbol> parameters, Dictionary<int, IOperation> given, System.Func<KExpr> read)
        {
            var saved = new Dictionary<IParameterSymbol, KExpr>(_boundParams, SymbolEqualityComparer.Default);
            var values = parameters.Where(p => given.ContainsKey(Guard.Position(p))).Select(p => (p.OriginalDefinition, Spec(given[Guard.Position(p)], null))).ToList();
            try
            {
                foreach (var (p, v) in values)
                {
                    _boundParams[p] = v;
                }
                return read();
            }
            finally
            {
                _boundParams.Clear();
                foreach (var kv in saved)
                {
                    _boundParams[kv.Key] = kv.Value;
                }
            }
        }

        /// <summary>
        /// In code, a library's guard whose check is built in: it may throw, and when it returns, what it checked holds. It
        /// changes nothing and runs nothing of its argument's (#129). One with a stub is a call, by that.
        /// </summary>
        private bool LibraryGuard(IInvocationOperation call)
        {
            var m = call.TargetMethod;
            var relation = Guards.Relation(m);
            if (!Guards.BuiltIn(m) || _contractOf(m.OriginalDefinition).IsStub)
            {
                return false;
            }
            var ordered = call.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            var first = relation == null ? Unconverted(ordered[0].Value) : ordered[0].Value;
            if (relation == null && !(first.Type is { IsReferenceType: true } && InSubset(first.Type)))
            {
                return false;
            }
            KExpr holds;
            int read = 1;
            if (relation is (string rel, bool zero))
            {
                read = zero ? 1 : 2;
                var v = Operands(ordered.Take(read).Select(a => a.Value).ToArray());
                holds = new KOp(rel, v[0], zero ? KLit.Zero : v[1]);
            }
            else
            {
                holds = NotNull(Expr(first));
            }
            foreach (var a in ordered.Skip(read).Where(a => a.ArgumentKind == ArgumentKind.Explicit && InSubset(a.Value.Type)))
            {
                Evaluate(a.Value);
            }
            if (_cfgBlock != null && ThrowTarget(_cfgBlock.EnclosingRegion) is string to)
            {
                Emit(new KFork
                {
                    Overflow = KLit.False,
                    Target = to,
                    Exception = null,
                });
            }
            Emit(KAssume.Of(holds, Why.Path));
            return true;
        }

        /// <summary>
        /// Of a call that is one of this method's own guards (a helper's, a base constructor's): what holds unless it throws
        /// for what the callers of this one have shown, or expect. Null of any other call.
        /// </summary>
        private KExpr OwnGuard(SyntaxNode call) =>
            _phase != 2 && _contract?.Requires.FirstOrDefault(r => Guard.Of(r) is { Inner: not null } g && g.At.Syntax == call) is { } own ? Clause(own) : null;

        /// <summary>
        /// Does the code around a call expect what the callee's guards throw? A handler of an ArgumentException that catches
        /// it, before one of any exception; this method's own Spec.EnsuresOnThrow of it; or, around a lambda, the call it is
        /// given to, one of a type argument that is that exception (Assert.Throws&lt;ArgumentException&gt;). The call then
        /// needn't show what they check. (Of a member whose own code runs, and throws here: not one an override may answer for, which needn't
        /// check, nor a task's that isn't awaited here.)
        /// </summary>
        private bool ExpectsGuards(IMethodSymbol callee)
        {
            if (_phase != 0 || Engine.IsOverridable(callee) || IsTaskMethod(callee) && !_awaiting || !(_contractOf?.Invoke(callee) is Contract c) || c.Bases.Count > 0)
            {
                return false;
            }
            var guards = c.Requires.Select(Guard.Of).Where(g => g != null).ToList();
            if (guards.Count == 0)
            {
                return false;
            }
            for (var t = _cfgBlock == null ? null : TryOf(_cfgBlock.EnclosingRegion); t != null; t = TryOf(t.EnclosingRegion.EnclosingRegion))
            {
                foreach (var h in t.EnclosingRegion.NestedRegions.Where(x => x.Kind is ControlFlowRegionKind.Catch or ControlFlowRegionKind.FilterAndHandler))
                {
                    if (h.ExceptionType != null && guards.All(g => Guards.Expects(h.ExceptionType, g)))
                    {
                        return true;
                    }
                    // (every exception, caught before one that is expected could be)
                    if (h.Kind == ControlFlowRegionKind.Catch && (h.ExceptionType == null || guards.Any(g => g.Throws.Any(x => Guards.Is(x, h.ExceptionType.OriginalDefinition)))))
                    {
                        return false;
                    }
                }
            }
            return _contract.ThrowEnsures.Select(e => e.exception).Concat(GivenTo()).Any(e => guards.All(g => Guards.Expects(e, g)));

            IEnumerable<ITypeSymbol> GivenTo() =>
                _m.MethodKind == MethodKind.AnonymousFunction && _decl is AnonymousFunctionExpressionSyntax { Parent: ArgumentSyntax { Parent.Parent: InvocationExpressionSyntax to } } &&
                _model.GetSymbolInfo(to).Symbol is IMethodSymbol called ? called.TypeArguments : Enumerable.Empty<ITypeSymbol>();
        }
    }
}
