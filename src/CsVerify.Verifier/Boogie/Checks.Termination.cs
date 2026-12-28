using System;
using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Termination: a recursive call's measure decreases, lexicographically.</summary>
    internal sealed partial class Checks
    {
        /// <summary>
        /// A call back into its own recursion group: the callee's measure, at the arguments, below the caller's,
        /// lexicographically (CSV1008). A [Pure] function or lemma that recurses without one doesn't terminate
        /// (CSV1011); an ordinary method needn't (partial correctness).
        /// </summary>
        private void Termination(KCall c, MExpr receiver, MExpr[] args, List<MExpr> mine)
        {
            if (!_program.LeadsBack(_p.Method, c.Callee))
            {
                return;
            }
            var theirs = _program.ContractOf(c.Callee);
            if ((_p.Contract.IsPure || _p.Contract.IsLemma || _p.Ghost) && mine == null && theirs?.Decreases == null && DownItsFields(c.Callee, receiver) is MExpr down)
            {
                Assert(down, At("CSV1011", c.At, NeedsMeasure(c.At)));
                return;
            }
            if (mine == null || theirs?.Decreases == null)
            {
                WithoutMeasure(c);
                return;
            }
            // (measures of different shapes can't be compared)
            if (theirs.Decreases.Count != mine.Count)
            {
                Assert(MLit.False, At("CSV1008", c.At, $"cannot prove termination: '{c.Callee.Name}' and '{_p.Method.Name}' call each other but their measures have different numbers of components"));
                return;
            }
            var sig = _program.Signature(c.Callee);
            var given = Given(c.Callee, receiver, args);
            var next = sig.Decreases.Select(d => Spec(d, out _).Substitute(given)).ToList();
            Assert(Lexicographic(next, mine), At("CSV1008", c.At,
                $"cannot prove termination: measure '{string.Join(", ", theirs.Decreases.Select(d => d.Syntax))}' of '{c.Callee.Name}' might not decrease or might be negative"));
        }

        /// <summary>
        /// The measure of a member that states none: its object, as Dafny takes the parameters. Of a data value, how deep it
        /// is; of a class's object, $made, above that of whatever a readonly field of an immutable object holds. Null where
        /// either member has no object of such a kind.
        /// </summary>
        private MExpr DownItsFields(IMethodSymbol callee, MExpr receiver)
        {
            string Rank(IMethodSymbol m) => m.IsStatic || !(m.ContainingType is INamedTypeSymbol t) ? null
                : IsData(t) ? "$rank" : t.TypeKind is TypeKind.Class or TypeKind.Interface ? Made : null;
            var rank = Rank(_p.Method);
            return receiver == null || rank == null || rank != Rank(callee) ? null
                : Lexicographic(new List<MExpr> { new MOp(rank, receiver) }, new List<MExpr> { new MOp(rank, new MVar("this")) });
        }

        /// <summary>When an object was built, among those a measure is of (Lowering's GoesDownItsFields): after what its readonly fields hold.</summary>
        internal const string Made = "$made";

        /// <summary>A function's use, in one that it may lead back to, whose measure isn't known to go down.</summary>
        private Check NotFounded(SyntaxNode at) => At(_p.Decreases == null ? "CSV1011" : "CSV1008", at,
            _p.Decreases == null ? NeedsMeasure(at) : $"cannot prove termination: the measure at '{at}' might not decrease or might be negative");

        private string NeedsMeasure(SyntaxNode at) =>
            at.DescendantNodesAndSelf().Any(n => n is Microsoft.CodeAnalysis.CSharp.Syntax.BaseExpressionSyntax)
                ? $"'{at}' in the [Pure] '{_p.Method.Name}' is read as this object's '{_p.Method.Name}', which is itself: give the base's expression a [Pure] member of its own"
                : $"'{_p.Method.Name}' needs Spec.Decreases: '{at}' may lead back to it, of an object that isn't known to be one a readonly field of this one holds";

        /// <summary>What a readonly field of an immutable object holds was built before it: this never escapes such a class's constructor before its fields are set (CSV1015).</summary>
        private static MExpr BuiltBefore(ISymbol field, MExpr o, MExpr v) =>
            !field.IsStatic && GoesDownItsFields?.Invoke(field.ContainingType) == true && IsRef(FieldType(field)) && !IsData(FieldType(field)) &&
            // (one an initializer sets: of a sealed class, whose own constructors are all there are to let this escape before it)
            (!SetByInitializers(field) || field.ContainingType.IsSealed)
                ? Implies(AndAlso(NotNull(o), NotNull(v)), Lt(new MOp(Made, v), new MOp(Made, o))) : null;

        /// <summary>The measure at entry, for the uses of the method's recursion group in specifications (null: not made yet).</summary>
        private List<MExpr> _measureAtEntry;

        /// <summary>
        /// A function named in a specification says its definition and postconditions. So in the proof of a function or a
        /// lemma of its recursion group it is one more recursive call, and its measure is smaller, as Dafny asks. (In its
        /// own postcondition, a function at its own arguments is its result: OfItself.)
        /// </summary>
        private void Founded(KFnCall fn, MExpr receiver, MExpr[] args, Action<MExpr> need)
        {
            if (!(_p.Contract?.IsPure == true || _p.Contract?.IsLemma == true || _p.Ghost) || !_program.LeadsBack(_p.Method, fn.Callee) || _inPostcondition && IsItself(fn.Callee, receiver, args))
            {
                return;
            }
            var theirs = _program.Signature(fn.Callee).Decreases;
            if (_p.Decreases == null && theirs == null && DownItsFields(fn.Callee, receiver) is MExpr down)
            {
                _founded.Add(down);
                need(down);
                return;
            }
            if (_p.Decreases == null || theirs == null || theirs.Count != _p.Decreases.Count)
            {
                var never = new MOp("&&", MLit.False, MLit.False);
                _founded.Add(never);
                need(never);
                return;
            }
            // (a measure is of numbers: what it names itself is taken as it is)
            if (_measuring)
            {
                return;
            }
            _measuring = true;
            var saved = _facts.ToList();
            try
            {
                _measureAtEntry ??= _p.Decreases.Select(d => (MExpr)Old(Spec(d, out _))).ToList();
                var given = Given(fn.Callee, receiver, args);
                var smaller = Lexicographic(theirs.Select(d => Spec(d, out _).Substitute(given)).ToList(), _measureAtEntry);
                _founded.Add(smaller);
                need(smaller);
            }
            finally
            {
                _measuring = false;
                _facts.Clear();
                _facts.AddRange(saved);
            }
        }

        private bool _measuring, _inPostcondition;

        /// <summary>The conditions Founded asks: of this proof alone, so not promised with a postcondition as what makes it well-defined is.</summary>
        private readonly HashSet<MExpr> _founded = new HashSet<MExpr>(ReferenceEqualityComparer.Instance);

        /// <summary>Is it this method, at its own parameters?</summary>
        private bool IsItself(IMethodSymbol f, MExpr receiver, IReadOnlyList<MExpr> args) =>
            SymbolEqualityComparer.Default.Equals(f.OriginalDefinition, _p.Method.OriginalDefinition) && (receiver == null || Same(receiver, new MVar("this"))) &&
            args.Count == _p.Method.Parameters.Length && args.Select((a, k) => Same(a, new MVar(Local(_p.Method.Parameters[k])))).All(s => s);

        /// <summary>
        /// A postcondition, in the function's own proof: the function at its own arguments is its result; one over a
        /// predicate, its value where the instance was unfolded, by the name no axiom is about.
        /// </summary>
        private MExpr OfItself(MExpr e) => !_program.IsFunction(_p.Method) ? e : e.Rewrite(x =>
        {
            if (!(x is MFnApp { MapsAt: null } f))
            {
                return null;
            }
            var receiver = _p.Method.IsStatic ? null : f.Args.FirstOrDefault();
            return !IsItself(f.Callee, receiver, f.Args.Skip(_p.Method.IsStatic ? 0 : 1).ToList()) ? null
                : f.Snap != null ? new MFnApp { Callee = f.Callee, Function = f.Function + BeingProved, Args = f.Args, Snap = f.Snap }
                : (MExpr)new MVar("result");
        });

        /// <summary>A recursive call without measures on both: a proof doesn't terminate (CSV1011); other code isn't checked to (a warning).</summary>
        private void WithoutMeasure(KCall c)
        {
            bool self = SymbolEqualityComparer.Default.Equals(c.Callee.OriginalDefinition, _p.Method.OriginalDefinition);
            if (_p.Contract.IsPure || _p.Contract.IsLemma || _p.Ghost)
            {
                Assert(MLit.False, At("CSV1011", c.At, self ? $"recursive lemma or [Pure] function '{_p.Method.Name}' needs Spec.Decreases"
                                                                   : $"mutually recursive call from '{_p.Method.Name}' to '{c.Callee.Name}' needs Spec.Decreases on both"));
                return;
            }
            if (c.At != null)
            {
                _p.AddWarning(new VerificationDiagnostic("CSV1900", false, self
                    ? $"recursive call without Spec.Decreases in '{_p.Method.Name}'; termination is not checked"
                    : $"mutually recursive call from '{_p.Method.Name}' to '{c.Callee.Name}' without Spec.Decreases on both; termination is not checked", c.At.GetLocation().GetLineSpan()));
            }
        }

        private Dictionary<string, MExpr> Given(IMethodSymbol callee, MExpr receiver, MExpr[] args)
        {
            var given = callee.Parameters.Select((p, k) => (p, k)).Where(x => x.k < args.Length).ToDictionary(x => Local(x.p), x => args[x.k]);
            if (receiver != null)
            {
                given["this"] = receiver;
            }
            // (a local function's captured inputs: after its arguments)
            if (callee.MethodKind == MethodKind.LocalFunction)
            {
                var captured = _program.Signature(callee).Captured;
                for (int k = 0; k < captured.Count && callee.Parameters.Length + k < args.Length; k++)
                {
                    given[captured[k].input] = args[callee.Parameters.Length + k];
                }
            }
            // (the types its contract speaks of: after its arguments)
            var types = callee.IsGenericMethod ? _program.Signature(callee)?.TypeInputs : null;
            for (int k = 0; k < types?.Count && callee.Parameters.Length + k < args.Length; k++)
            {
                given[Lowering.TypeInput(types[k])] = args[callee.Parameters.Length + k];
            }
            return given;
        }

        internal static bool IsRequired(ISymbol field) =>
            (field is IFieldSymbol f ? f.IsRequired : field is IPropertySymbol p && p.IsRequired) ||
            field.GetAttributes().Any(a => a.AttributeClass?.Name == "JsonRequiredAttribute");

        /// <summary>
        /// next below before, lexicographically, each part bounded below by 0 where it goes down (Dafny's rule: the
        /// part before isn't negative, the next is less, which is well-founded; the next may be negative).
        /// </summary>
        private static MExpr Lexicographic(List<MExpr> next, List<MExpr> before)
        {
            int n = Math.Min(next.Count, before.Count);
            return n == 0 ? MLit.False : LexicallyBelow(0, before, next, n);
        }

        private static MExpr LexicallyBelow(int k, List<MExpr> before, List<MExpr> next, int n)
        {
            var down = AndAlso(Le(MLit.Zero, before[k]), Lt(next[k], before[k]));
            return k == n - 1 ? down : OrElse(down, AndAlso(Eq(next[k], before[k]), LexicallyBelow(k + 1, before, next, n)));
        }
    }
}
