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
    /// <summary>A type's initialization: its static members set before they are read, and what it does where its first use runs it.</summary>
    internal sealed partial class Lowering
    {
        /// <summary>In a static constructor: its type's static members of which something is known once it returns (else none).</summary>
        private List<ISymbol> _starting = new List<ISymbol>();
        /// <summary>Of those, the ones that keep one value once set, and that this code may set twice.</summary>
        private HashSet<ISymbol> _setTwice = new HashSet<ISymbol>(SymbolEqualityComparer.Default);

        private string IsSet(ISymbol s) => Declare("set$" + s.Name, _model.Compilation.GetSpecialType(SpecialType.System_Boolean));
        private string WasRead(ISymbol s) => Declare("read$" + s.Name, _model.Compilation.GetSpecialType(SpecialType.System_Boolean));

        /// <summary>A static constructor begins: none of its type's static members is set.</summary>
        private void NothingSet()
        {
            if (_m.MethodKind != MethodKind.StaticConstructor || KernelTypes.Statics == null)
            {
                return;
            }
            var type = _m.ContainingType;
            // (it runs once, at a use not known to be the first: what is true as it ends needn't be after another)
            if (_contract.Ensures.Count > 0)
            {
                throw new NotTranslated("a static constructor's Spec.Ensures: its caller can't tell that it has just run");
            }
            if (StaticInitialization.RunsAnyTime(_m) && KernelTypes.Statics.ChangesOutside(_m))
            {
                Emit(KCheck.Of(KLit.False, "CSV1040", _decl, $"the static initializers of '{type.Name}' change more than its own static members, and may run at any time before those are used: give it a static constructor, so that they run at the first use"));
            }
            _starting = type.GetMembers().Where(StaticInitialization.IsSetAtStart).ToList();
            var written = StaticInitialization.CodeOf(type).OfType<ConstructorDeclarationSyntax>().SelectMany(c => c.DescendantNodes().OfType<SimpleNameSyntax>()).SelectMany(n => Written(n)).ToList();
            foreach (var s in _starting)
            {
                bool initialized = FieldEffects.Initializers(type, ofStatic: true).Any(x => Same(x.member, s));
                if (FieldEffects.IsStaticFixed(s) && written.Count(w => Same(w, s)) + (initialized ? 1 : 0) > 1)
                {
                    _setTwice.Add(s);
                    Emit(KAssign.Of(WasRead(s), KLit.False));
                }
                Emit(KAssign.Of(IsSet(s), KLit.False));
            }
        }

        private static bool Same(ISymbol a, ISymbol b) => SymbolEqualityComparer.Default.Equals(a.OriginalDefinition, b.OriginalDefinition);

        /// <summary>The static member a name sets, if it does.</summary>
        private IEnumerable<ISymbol> Written(SimpleNameSyntax name)
        {
            var model = ModelAt(name);
            ExpressionSyntax access = name.Parent is MemberAccessExpressionSyntax ma && ma.Name == name ? ma : name;
            if (_starting.FirstOrDefault(s => s.Name == name.Identifier.ValueText) is ISymbol named && Writes.At(access, model) && model.GetSymbolInfo(name).Symbol is ISymbol set && Same(set, named))
            {
                yield return named;
            }
        }

        /// <summary>The code an operation of the flow graph runs: a statement's own, not the statements in it; none of a lambda made.</summary>
        private static SyntaxNode Runs(SyntaxNode at) => at switch
        {
            AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax => null,
            CommonForEachStatementSyntax each => each.Expression,
            LockStatementSyntax locked => locked.Expression,
            UsingStatementSyntax used => (SyntaxNode)used.Declaration ?? used.Expression,
            _ => at,
        };

        /// <summary>
        /// Before a step of a static constructor: each static member of its type the step may read, itself or by what it
        /// calls, is set (CSV1039). All other code relies on it, and is told nothing of when it runs.
        /// </summary>
        private void ReadsOnlySet(IOperation step)
        {
            if (_starting.Count == 0 || step == null || !(Runs(step.Syntax) is SyntaxNode code))
            {
                return;
            }
            foreach (var s in KernelTypes.Statics.ReadBy(code, _m.ContainingType).Where(s => _starting.Any(x => Same(x, s))))
            {
                Emit(KCheck.Of(
                    new KVar(IsSet(s)),
                    "CSV1039",
                    code,
                    $"'{code}' may read static member '{s.Name}' before it is set: static initializers run in the order they are written, then the static constructor"));
                if (_setTwice.Contains(s))
                {
                    Emit(KAssign.Of(WasRead(s), KLit.True));
                }
                // (a lock's invariants, which whoever takes it relies on, are true from here on)
                if (s is IFieldSymbol f && IsLockObject(f))
                {
                    foreach (var invariant in KernelTypes.Locks?.InvariantsOf(f) ?? Enumerable.Empty<IMethodSymbol>())
                    {
                        Emit(KCheck.Of(InvariantCall(invariant, null), "CSV1024", code, $"the invariant of lock '{s.Name}' might not hold yet at '{code}', which may take it"));
                    }
                }
            }
        }

        /// <summary>After a step of a static constructor: the static members it set are.</summary>
        private void SetBy(IOperation step)
        {
            if (_starting.Count == 0 || step == null || !(Runs(step.Syntax) is SyntaxNode code))
            {
                return;
            }
            foreach (var s in code.DescendantNodesAndSelf().OfType<SimpleNameSyntax>().SelectMany(Written).Distinct(SymbolEqualityComparer.Default).ToList())
            {
                SetNow(s, code);
            }
        }

        private void SetNow(ISymbol member, SyntaxNode at)
        {
            if (_starting.FirstOrDefault(x => Same(x, member)) is not ISymbol s)
            {
                return;
            }
            if (_setTwice.Contains(s))
            {
                Emit(KCheck.Of(
                    Not(new KVar(WasRead(s))),
                    "CSV1039",
                    at,
                    $"static member '{s.Name}' is set again at '{at}', after it may have been read: what is read of it is taken to be its value for the whole run"));
            }
            Emit(KAssign.Of(IsSet(s), KLit.True));
        }

        /// <summary>A static readonly member's value, where it is set: not null where its type says so (CSV1014).</summary>
        private void NotNullSet(ISymbol member, KExpr value, SyntaxNode at)
        {
            if (StaticInitialization.IsKnownNotNull(member))
            {
                Emit(KCheck.Of(NoNulls(value, member is IFieldSymbol f ? f.Type : ((IPropertySymbol)member).Type), "CSV1014", at, $"'{at}' might store null, but static member '{member.Name}' is not nullable"));
            }
        }

        /// <summary>A static constructor's end: each static member that all other code takes for not null was set.</summary>
        private void AllSet()
        {
            foreach (var s in _starting.Where(StaticInitialization.IsKnownNotNull))
            {
                Emit(KCheck.Of(new KVar(IsSet(s)), "CSV1014", _decl, $"static member '{s.Name}' is not nullable, but might never be set: it would be null"));
            }
        }

        // ------------------------------------------------------------------ where a type is initialized

        /// <summary>The static constructors run where they are here, for the statement being lowered.</summary>
        private readonly HashSet<IMethodSymbol> _started = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);

        private static readonly IOperation[] NoOperands = new IOperation[0];

        /// <summary>The expression whose type's initialization was run last: Expr, then Call, come to a call.</summary>
        private IOperation _lastStarted;

        /// <summary>
        /// An access to a static member, or an object made: its operands are evaluated, then the member's type is
        /// initialized, if nothing has been before: its static constructor runs, as a call of it would. (Where it changes
        /// nothing this code may know of, all there is to see is that it may throw.)
        /// </summary>
        private void Starts(IOperation op)
        {
            (ISymbol used, IEnumerable<IOperation> operands) = op switch
            {
                IInvocationOperation i when !SpecSymbols.IsSpecClass(i.TargetMethod.ContainingType) => ((ISymbol)(i.TargetMethod.ReducedFrom ?? i.TargetMethod), (IEnumerable<IOperation>)i.Arguments.OrderBy(a => a.Parameter?.Ordinal ?? 0)),
                IObjectCreationOperation o => ((ISymbol)o.Constructor, o.Arguments.OrderBy(a => a.Parameter?.Ordinal ?? 0)),
                IPropertyReferenceOperation p => (p.Property, p.Arguments),
                IFieldReferenceOperation f => (f.Field, NoOperands),
                IBinaryOperation { OperatorMethod: { } b } => (b, op.ChildOperations),
                IUnaryOperation { OperatorMethod: { } u } => (u, op.ChildOperations),
                IConversionOperation { OperatorMethod: { } c } => (c, op.ChildOperations),
                _ => (null, NoOperands),
            };
            if (used == null || KernelTypes.Statics == null || InSpec(op.Syntax))
            {
                return;
            }
            var initializers = StaticInitialization.AllBefore(used, _m.ContainingType)
                .Where(i => KernelTypes.Statics.ChangesOutside(i) || _cfgBlock != null && !ThrowsNothing(i)).ToList();
            if (initializers.Count == 0)
            {
                return;
            }
            foreach (var operand in operands)
            {
                var value = operand is IArgumentOperation a ? a.Value : operand;
                if (operand is IArgumentOperation { Parameter.RefKind: RefKind.Ref or RefKind.Out or RefKind.In })
                {
                    if (!(Unconverted(value) is ILocalReferenceOperation or IParameterReferenceOperation or IDeclarationExpressionOperation or IDiscardOperation))
                    {
                        throw new NotTranslated($"a place given by reference to {used.Name}, whose type's static constructor runs in between");
                    }
                    continue;
                }
                if (!(Unconverted(value) is IAnonymousFunctionOperation or IFlowAnonymousFunctionOperation or IDelegateCreationOperation or IInstanceReferenceOperation) && !value.ConstantValue.HasValue && InSubset(value.Type))
                {
                    _operandOf[value] = Once(Expr(value), value.Type);
                }
            }
            foreach (var initializer in initializers)
            {
                _started.Add(initializer);
                if (!KernelTypes.Statics.ChangesOutside(initializer))
                {
                    MayThrow();
                    continue;
                }
                if (!_isProcedure(initializer))
                {
                    throw new NotTranslated($"a use of {initializer.ContainingType.Name}, whose static constructor changes more than its own static members");
                }
                _p.AddCall(initializer);
                Emit(new KCall
                {
                    Callee = initializer,
                    Args = new KExpr[0],
                    ArgsAt = new SyntaxNode[0],
                    At = op.Syntax,
                    ThrowsTo = ThrownTo(initializer),
                });
            }
        }

        /// <summary>
        /// After a statement: every static constructor that a use in it may run, and that changes what is known or may throw to a
        /// handler here, was run where the use is. (One used in a form Starts isn't asked of, a setter's, isn't translated.)
        /// </summary>
        private void AllStarted(IOperation statement)
        {
            if (KernelTypes.Statics != null && statement != null && Runs(statement.Syntax) is SyntaxNode code && !InSpec(code))
            {
                foreach (var initializer in KernelTypes.Statics.StartsIn(code, _m.ContainingType).Where(i => !_started.Contains(i)))
                {
                    if (KernelTypes.Statics.ChangesOutside(initializer) || _cfgBlock != null && TryOf(_cfgBlock.EnclosingRegion) != null && !ThrowsNothing(initializer))
                    {
                        throw new NotTranslated($"a use of {initializer.ContainingType.Name}, whose static constructor {(KernelTypes.Statics.ChangesOutside(initializer) ? "changes more than its own static members" : "may throw")}, in '{code}'");
                    }
                }
            }
        }
    }
}
