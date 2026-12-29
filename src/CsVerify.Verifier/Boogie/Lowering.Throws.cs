using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>What may throw: the program's members, by their code; the lambdas a query or a library runs.</summary>
    internal sealed partial class Lowering
    {
        /// <summary>Where what a call of the program's own code throws goes, if exceptions are seen here and it may throw.</summary>
        private string ThrownTo(IMethodSymbol callee) =>
            _cfgBlock == null || _contractOf?.Invoke(callee) is Contract c && (c.IsLemma || c.IsPure && !Partial(callee) && !Overflows(callee) && RunsStartNothing(callee)) || ThrowsNothing(callee) && StartThrowsNothing(callee) ? null : ThrowTarget(_cfgBlock.EnclosingRegion, CleansUp(callee));

        /// <summary>
        /// A [Pure] member may not throw, and is proved not to; but arithmetic of a library's type (decimal, TimeSpan) is
        /// assumed to fit, and throws where it doesn't. Does it do any, or read a member that may?
        /// </summary>
        private bool Overflows(IMethodSymbol m, HashSet<IMethodSymbol> seen = null)
        {
            m = m.OriginalDefinition;
            seen ??= new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            if (!seen.Add(m) || !(_contractOf?.Invoke(m) is Contract c) || c.IsLemma)
            {
                return false;
            }
            return (c.PureBody != null ? new[] { c.PureBody } : c.PureStatements ?? Enumerable.Empty<IOperation>()).Any(b => Overflows(b, seen));
        }

        private bool Overflows(IOperation body, HashSet<IMethodSymbol> seen) =>
            body.DescendantsAndSelf().Any(o =>
                AssumedToFit(o) ||
                Called(o) is IMethodSymbol read && read.DeclaringSyntaxReferences.Length > 0 && Overflows(read, seen));

        /// <summary>Arithmetic of a type neither integral nor floating (decimal, TimeSpan): it throws where its value is out of range, which is no obligation.</summary>
        private static bool AssumedToFit(IOperation op)
        {
            bool Other(ITypeSymbol t, IMethodSymbol by) => !IsIntegral(t) && !IsFloating(t) && !IsString(t) && t.SpecialType != SpecialType.System_Boolean && by?.DeclaringSyntaxReferences.Length is null or 0;
            return op switch
            {
                IBinaryOperation { OperatorKind: BinaryOperatorKind.Add or BinaryOperatorKind.Subtract or BinaryOperatorKind.Multiply or BinaryOperatorKind.Divide } b => Other(b.Type, b.OperatorMethod),
                ICompoundAssignmentOperation c => Other(c.Type, c.OperatorMethod),
                IIncrementOrDecrementOperation i => Other(i.Type, i.OperatorMethod),
                _ => false,
            };
        }

        /// <summary>
        /// May what a lambda of values does throw, its obligations met? A throw, an operation that throws where it
        /// overflows, a library's code, or a member of the program's that may.
        /// </summary>
        private bool Throws(IOperation body) =>
            HasQuietCalls(body, 0) || Overflows(body, new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default)) ||
            body.DescendantsAndSelf().Any(o => o switch
            {
                IThrowOperation => true,
                IUnaryOperation { IsChecked: true } or IConversionOperation { IsChecked: true } or ICompoundAssignmentOperation { IsChecked: true } or IIncrementOrDecrementOperation { IsChecked: true } => true,
                IBinaryOperation b when b.IsChecked || b.OperatorKind is BinaryOperatorKind.Divide or BinaryOperatorKind.Remainder && !(b.RightOperand.ConstantValue is { HasValue: true, Value: not -1 }) => true,
                ICompoundAssignmentOperation { OperatorKind: BinaryOperatorKind.Divide or BinaryOperatorKind.Remainder } => true,
                _ => Called(o) is IMethodSymbol m && !SpecSymbols.IsSpecClass(m.ContainingType) &&
                     (m.DeclaringSyntaxReferences.Length == 0 ? o is IInvocationOperation : !(_contractOf?.Invoke(m) is Contract { IsPure: true }) || Partial(m)),
            });

        /// <summary>
        /// A delegate handed to a library's member may throw through it. (One that writes anything is code not known, which
        /// may throw as it is. One that doesn't is proved to meet its obligations: it throws only where it says so.)
        /// </summary>
        private void ThrownBy(IAnonymousFunctionOperation lambda, bool quiet)
        {
            // (a method named: it isn't looked into)
            if (quiet && lambda == null || (!quiet || lambda == null ? _p.UsesPerm : Throws(lambda.Body)))
            {
                MayThrow();
            }
        }

        private readonly Dictionary<IMethodSymbol, bool> _throwsNothing = new Dictionary<IMethodSymbol, bool>(SymbolEqualityComparer.Default);

        /// <summary>
        /// Code of the program's that throws nothing, its obligations met (what it is verified for): made only of
        /// operations that don't, and of calls of such code. Any other operation may throw. (One that calls itself
        /// throws nothing if all else in it doesn't.)
        /// </summary>
        private bool ThrowsNothing(IMethodSymbol m)
        {
            m = m.OriginalDefinition;
            if (_throwsNothing.TryGetValue(m, out bool known))
            {
                return known;
            }
            _throwsNothing[m] = true;
            bool nothing = m.MethodKind == MethodKind.StaticConstructor ? StaticInitialization.CodeOf(m.ContainingType).All(TotalAt)
                : m.MethodKind == MethodKind.Constructor ? ConstructorThrowsNothing(m) : !m.IsAsync && !Engine.IsOverridable(m) && CodeThrowsNothing(m);
            if (!nothing)
            {
                // (what was found of others while this was taken to throw nothing isn't known)
                _throwsNothing.Clear();
                _throwsNothing[m] = false;
            }
            return nothing;
        }

        /// <summary>A constructor: its base's, its members' initializers, and its own code. An exception's or object's of the library's throws nothing.</summary>
        private bool ConstructorThrowsNothing(IMethodSymbol m)
        {
            var type = m.ContainingType;
            if (type.DeclaringSyntaxReferences.Length == 0)
            {
                return type.SpecialType == SpecialType.System_Object || IsException(type);
            }
            bool initializers = type.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).OfType<TypeDeclarationSyntax>().SelectMany(d => d.Members).All(member => member switch
            {
                FieldDeclarationSyntax f => f.Modifiers.Any(SyntaxKind.StaticKeyword) || f.Declaration.Variables.All(v => v.Initializer == null || TotalAt(v.Initializer.Value)),
                PropertyDeclarationSyntax p => p.Modifiers.Any(SyntaxKind.StaticKeyword) || p.Initializer == null || TotalAt(p.Initializer.Value),
                _ => true,
            });
            var declared = m.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax();
            // (a primary constructor's base is given its arguments elsewhere)
            if (!initializers || !m.IsImplicitlyDeclared && declared is not ConstructorDeclarationSyntax)
            {
                return false;
            }
            bool based = declared is ConstructorDeclarationSyntax { Initializer: not null } || type.IsValueType ||
                type.BaseType.InstanceConstructors.FirstOrDefault(c => c.Parameters.All(p => p.IsOptional)) is IMethodSymbol parent && ThrowsNothing(parent);
            return based && (m.IsImplicitlyDeclared || CodeThrowsNothing(m));
        }

        /// <summary>Does the initialization of a member's type, which its use may run, throw nothing? (Else a TypeInitializationException.)</summary>
        private bool StartThrowsNothing(IMethodSymbol m) =>
            StaticInitialization.AllBefore(m.OriginalDefinition, _m.ContainingType).All(ThrowsNothing);

        /// <summary>Does no type's initialization that running a member may cause throw? (Its proof has it that its own code doesn't.)</summary>
        private bool RunsStartNothing(IMethodSymbol m) =>
            StartThrowsNothing(m) && (KernelTypes.Fields == null || KernelTypes.Fields.Runs(m).SelectMany(r => KernelTypes.Fields.StartsOf(r)).All(ThrowsNothing));

        private bool CodeThrowsNothing(IMethodSymbol m)
        {
            // (code whose obligations are proved: not a [Trusted] member's, nor a stub's, nor code that isn't here)
            if (m.IsExtern || SpecSymbols.IsTrusted(m) || _contractOf?.Invoke(m) is not Contract { IsStub: false, IsTrusted: false } || m.PartialImplementationPart != null)
            {
                return false;
            }
            var declared = m.DeclaringSyntaxReferences.Length == 1 ? m.DeclaringSyntaxReferences[0].GetSyntax() : null;
            return declared is ArrowExpressionClauseSyntax arrow ? TotalAt(arrow.Expression) : declared is BaseMethodDeclarationSyntax or AccessorDeclarationSyntax && TotalAt(declared);
        }

        private bool TotalAt(SyntaxNode at) => OperationAt(at) is IOperation body && Total(body);

        /// <summary>Is an operation, and all in it, one that throws nothing?</summary>
        private bool Total(IOperation op) =>
            op is IInvocationOperation { TargetMethod: { } spec } && SpecSymbols.IsSpecClass(spec.ContainingType) || !AssumedToFit(op) && op switch
            {
                IMethodBodyBaseOperation or IBlockOperation or IExpressionStatementOperation or IReturnOperation or IEmptyOperation or IConditionalOperation or
                    IVariableDeclarationGroupOperation or IVariableDeclarationOperation or IVariableDeclaratorOperation or IVariableInitializerOperation or
                    ILiteralOperation or IDefaultValueOperation or IParameterReferenceOperation or ILocalReferenceOperation or IInstanceReferenceOperation or
                    ICoalesceOperation or IIsTypeOperation or IParenthesizedOperation or IDiscardOperation or IArgumentOperation or
                    IForLoopOperation or IWhileLoopOperation or IBranchOperation or IArrayElementReferenceOperation => true,
                IFieldReferenceOperation f => !f.Field.IsStatic || f.Field.IsConst,
                // (its accessors do nothing but read and write it)
                IPropertyReferenceOperation p => !p.Property.IsStatic && p.Arguments.Length == 0 && FieldEffects.IsAutoProperty(p.Property) && !p.Property.IsVirtual && !p.Property.IsOverride && !p.Property.IsAbstract,
                // (an array's cell of a reference type may refuse what it is given)
                ISimpleAssignmentOperation a => a.Target is not IArrayElementReferenceOperation,
                IBinaryOperation { OperatorMethod: null, IsChecked: false } b => b.OperatorKind is not (BinaryOperatorKind.Divide or BinaryOperatorKind.Remainder) && (!IsString(b.Type) || IsString(b.LeftOperand.Type) && IsString(b.RightOperand.Type)),
                IIncrementOrDecrementOperation i => i.OperatorMethod == null && !i.IsChecked,
                ICompoundAssignmentOperation c => c.OperatorMethod == null && !c.IsChecked && !IsString(c.Type) && c.OperatorKind is not (BinaryOperatorKind.Divide or BinaryOperatorKind.Remainder),
                IUnaryOperation u => u.OperatorMethod == null && !u.IsChecked,
                IConversionOperation c => c.OperatorMethod == null && !c.IsChecked && (c.IsImplicit || c.Conversion.IsNumeric),
                IInvocationOperation i => i.TargetMethod.DeclaringSyntaxReferences.Length + (i.TargetMethod.MethodKind == MethodKind.Constructor ? 1 : 0) > 0 && ThrowsNothing(i.TargetMethod) && StartThrowsNothing(i.TargetMethod),
                IObjectCreationOperation { Initializer: null, Constructor: { } made } => ThrowsNothing(made) && StartThrowsNothing(made),
                _ => false,
            } && op.ChildOperations.All(Total);
    }
}
