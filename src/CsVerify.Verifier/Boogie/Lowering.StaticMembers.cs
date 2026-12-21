using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// An interface's static abstract members (static abstract TSelf Error(string m)). A class's own is a static method
    /// like its others, verified and called by its own contract: it inherits nothing of the interface's. So nothing
    /// holds an implementation to what the interface's contract says, and a use through a type parameter (T.Error(m),
    /// an operator on T's), which may run any of them, is not translated: the method that has it is refused.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>
        /// Refuses a body that uses a static interface member through a type parameter, and one that implements such a
        /// member whose contract it isn't checked against. Of a body that isn't translated its callers have the contract
        /// alone, but a function's: its value is one per arguments, which leave out the type argument that chose the
        /// implementation (F&lt;A&gt;() and F&lt;B&gt;() would be equal), so there is no function of it.
        /// </summary>
        private void RefuseStaticDispatch()
        {
            if (_decl == null || _contractOnly && !_isFunction(_m))
            {
                return;
            }
            if (Code().SelectMany(StaticDispatches).FirstOrDefault() is ISymbol member)
            {
                throw new NotTranslated($"it uses {member.ContainingType.Name}.{member.Name}, a static interface member, through a type parameter: which implementation runs isn't known");
            }
            if (!_contractOnly && StaticMemberWithContract() is IMethodSymbol specified)
            {
                throw new NotTranslated($"it implements {specified.ContainingType.Name}.{specified.Name}, a static interface member with a contract, which implementations aren't checked against (give each implementation its own contract, and the interface's member none)");
            }
        }

        /// <summary>The declaration's code: a method's; a class's own initializers and base arguments, where it is its primary or implicit constructor.</summary>
        private IEnumerable<IOperation> Code()
        {
            if (_decl is not TypeDeclarationSyntax type)
            {
                return new[] { OperationAt(_decl) }.Where(o => o != null);
            }
            var values = _m.ContainingType.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).OfType<TypeDeclarationSyntax>().SelectMany(part =>
                part.Members.OfType<FieldDeclarationSyntax>().SelectMany(f => f.Declaration.Variables).Select(v => v.Initializer?.Value)
                    .Concat(part.Members.OfType<PropertyDeclarationSyntax>().Select(p => p.Initializer?.Value))
                    .Concat(part.BaseList?.Types.OfType<PrimaryConstructorBaseTypeSyntax>().SelectMany(b => b.ArgumentList.Arguments).Select(a => a.Expression) ?? Enumerable.Empty<ExpressionSyntax>()));
            // (the value with the conversion to its member's type, which has no syntax of its own)
            return values.Where(v => v != null).Select(v => OperationAt(v)).Where(o => o != null).Select(o => o.Parent is IConversionOperation { IsImplicit: true } c ? c : o);
        }

        /// <summary>The static interface members code uses through a type parameter: called, read, written, made a delegate, or an operator's.</summary>
        private static IEnumerable<ISymbol> StaticDispatches(IOperation code)
        {
            // (a name is no use: nameof(T.Error))
            if (code is INameOfOperation)
            {
                yield break;
            }
            foreach (var m in Named(code).Where(IsStaticInterfaceMember))
            {
                yield return m;
            }
            foreach (var inner in code.ChildOperations.SelectMany(StaticDispatches))
            {
                yield return inner;
            }
        }

        private static IEnumerable<ISymbol> Named(IOperation o) => o switch
        {
            IInvocationOperation i => new ISymbol[] { i.TargetMethod },
            IMemberReferenceOperation r => new[] { r.Member },
            IBinaryOperation b => new ISymbol[] { b.OperatorMethod },
            IUnaryOperation u => new ISymbol[] { u.OperatorMethod },
            IIncrementOrDecrementOperation i => new ISymbol[] { i.OperatorMethod },
            ICompoundAssignmentOperation c => new ISymbol[] { c.OperatorMethod, c.InConversion.MethodSymbol, c.OutConversion.MethodSymbol },
            IConversionOperation c => new ISymbol[] { c.OperatorMethod },
            _ => Enumerable.Empty<ISymbol>(),
        };

        /// <summary>A static interface member an implementation answers: abstract, or virtual (C# has it used only through a type parameter).</summary>
        internal static bool IsStaticInterfaceMember(ISymbol s) =>
            s is { IsStatic: true, ContainingType.TypeKind: TypeKind.Interface } && (s.IsAbstract || s.IsVirtual);

        /// <summary>The static interface member with a contract (its contract class's, or a library one's stub) that this method implements, or null.</summary>
        private IMethodSymbol StaticMemberWithContract()
        {
            if (!(_m.IsStatic && !IsNested(_m) && _m.ContainingType is { TypeKind: TypeKind.Class or TypeKind.Struct } type))
            {
                return null;
            }
            return type.AllInterfaces.SelectMany(i => i.GetMembers()).OfType<IMethodSymbol>().Where(IsStaticInterfaceMember)
                .Where(i => SymbolEqualityComparer.Default.Equals(type.FindImplementationForInterfaceMember(i)?.OriginalDefinition, _m.OriginalDefinition))
                .FirstOrDefault(i => _contractOf?.Invoke(i.OriginalDefinition) is Contract c && Says(c));
        }

        /// <summary>Does a contract say anything a caller could rely on, or must keep to?</summary>
        private static bool Says(Contract c) =>
            c.Requires.Count > 0 || c.Ensures.Count > 0 || c.ThrowEnsures.Count > 0 || c.Modifies != null || c.Reads != null || c.Decreases != null;
    }
}
