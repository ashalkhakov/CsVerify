using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using CsVerify.Analyzers;

namespace CsVerify.Verifier
{
    /// <summary>
    /// Fields of non-nullable reference type (<c>Rule rp</c>, not <c>Rule? rp</c>) are never null once their object is
    /// built: a class whose constructor has no body of its own must start them so (an initializer of an object, or
    /// <c>required</c>), else CSV1014 here; the rest (every write, every constructor) is the Boogie engine's.
    /// </summary>
    internal sealed partial class StaticChecks
    {
        private static ITypeSymbol FieldType(ISymbol field) =>
            field.OriginalDefinition is IFieldSymbol fd ? fd.Type : field.OriginalDefinition is IMethodSymbol model ? model.ReturnType : ((IPropertySymbol)field.OriginalDefinition).Type;

        /// <summary>
        /// <c>required</c> (every object initializer sets it, the compiler checks), or <c>[JsonRequired]</c> (the
        /// deserializer sets it or throws: trusted, for objects that System.Text.Json builds).
        /// </summary>
        private static bool IsRequired(ISymbol field) =>
            (field is IFieldSymbol f ? f.IsRequired : field is IPropertySymbol p && p.IsRequired) ||
            field.GetAttributes().Any(a => a.AttributeClass?.Name == "JsonRequiredAttribute" &&
                                           a.AttributeClass.ContainingNamespace?.ToDisplayString() == "System.Text.Json.Serialization");

        /// <summary>
        /// A class whose instance constructor has no body of its own (it has none, or a primary constructor) is never
        /// verified as a method, so its fields' initializers are checked here: each non-nullable field (not
        /// <c>required</c>) must start not null. Its initializer must make an object or array, be a string literal
        /// or interpolation, call a method that returns non-null, be a non-nullable parameter of the primary
        /// constructor, or be a static readonly field that itself starts with an object.
        /// <c>= null!</c>, or no initializer, is reported (CSV1014).
        /// </summary>
        internal static IEnumerable<(ISymbol field, SyntaxNode at, string message)> ImplicitConstructorNulls(INamedTypeSymbol type, System.Func<SyntaxTree, SemanticModel> modelOf)
        {
            if (type.TypeKind != TypeKind.Class || type.IsStatic || type.IsRecord)
            {
                yield break;
            }
            if (type.InstanceConstructors.Any(c => c.DeclaringSyntaxReferences.Any(r => r.GetSyntax() is ConstructorDeclarationSyntax)))
            {
                yield break;
            }
            foreach (var field in FieldEffects.FieldsOf(type).Where(x => !x.IsStatic && SymbolEqualityComparer.Default.Equals(x.ContainingType, type)))
            {
                if (!FieldEffects.IsHeapField(field) || !(IsNonNullableType(FieldType(field)) || StartsWithNulls(FieldType(field))) || IsRequired(field))
                {
                    continue;
                }
                var decl = field.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).FirstOrDefault();
                if (decl == null)
                {
                    continue;
                }
                var init = decl switch
                {
                    VariableDeclaratorSyntax v => v.Initializer?.Value,
                    PropertyDeclarationSyntax pd => pd.Initializer?.Value,
                    _ => null,
                };
                if (FieldType(field).IsValueType)
                {
                    if (init == null || !StartsNotNull(init, modelOf(init.SyntaxTree)))
                    {
                        yield return (field, init ?? decl, $"'{field.Name}' might hold null when {type.Name}'s constructor returns, in a member of {FieldType(field).ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)} that is not nullable: make it with that type's constructor, make it required, or write a constructor that sets it");
                    }
                }
                else if (init == null)
                {
                    yield return (field, decl, $"'{field.Name}' is not nullable, but {type.Name}'s constructor leaves it null: give it an initializer, make it required, or write a constructor that sets it");
                }
                else if (!StartsNotNull(init, modelOf(init.SyntaxTree)))
                {
                    yield return (field, init, $"'{field.Name}' is not nullable, but its initializer '{init}' might be null when {type.Name}'s constructor returns");
                }
            }
        }

        /// <summary>A struct or a tuple whose default value has null where its type says there is none: in a field of it, at any depth.</summary>
        internal static bool StartsWithNulls(ITypeSymbol t, int depth = 0) =>
            t is INamedTypeSymbol { IsValueType: true, TypeKind: TypeKind.Struct, OriginalDefinition.SpecialType: not SpecialType.System_Nullable_T } n && depth <= 8 &&
            (n.ToDisplayString().StartsWith("System.Collections.Generic.KeyValuePair<") ? n.TypeArguments.AsEnumerable()
                : n.IsTupleType ? n.TupleElements.Select(e => e.Type)
                : n.DeclaringSyntaxReferences.Length == 0 || SpecSymbols.IsOwnType(n) ? Enumerable.Empty<ITypeSymbol>()
                : n.GetMembers().OfType<IFieldSymbol>().Where(f => !f.IsStatic).Select(f => f.Type)).Any(x => IsNonNullableType(x) || StartsWithNulls(x, depth + 1));

        /// <summary>An expression whose value holds no null its type says isn't there: by its form, or as its callee's contract says.</summary>
        private static bool StartsNotNull(ExpressionSyntax init, SemanticModel model)
        {
            if (model.GetTypeInfo(init).ConvertedType is { IsValueType: true } value && StartsWithNulls(value))
            {
                return init switch
                {
                    ParenthesizedExpressionSyntax paren => StartsNotNull(paren.Expression, model),
                    TupleExpressionSyntax tuple => tuple.Arguments.All(a => !Matters(model.GetTypeInfo(a.Expression).ConvertedType) || StartsNotNull(a.Expression, model)),
                    // (its constructor sets them; or the initializer does, each by name)
                    BaseObjectCreationExpressionSyntax made when model.GetSymbolInfo(made).Symbol is IMethodSymbol ctor =>
                        ctor.DeclaringSyntaxReferences.Length > 0 && !ctor.IsImplicitlyDeclared && !value.GetMembers().Any(IsRequired) ||
                        value.GetMembers().Where(m => !m.IsStatic && !m.IsImplicitlyDeclared && (m is IFieldSymbol || m is IPropertySymbol p && FieldEffects.IsHeapField(p))).Where(m => Matters(FieldType(m)))
                            .All(m => made.Initializer?.Expressions.OfType<AssignmentExpressionSyntax>().Any(a => a.Left is IdentifierNameSyntax left && left.Identifier.Text == m.Name && StartsNotNull(a.Right, model)) == true),
                    InvocationExpressionSyntax call => model.GetSymbolInfo(call).Symbol is IMethodSymbol { DeclaringSyntaxReferences.Length: > 0 } called && !(called.OriginalDefinition.ReturnType is ITypeParameterSymbol),
                    IdentifierNameSyntax id => model.GetSymbolInfo(id).Symbol is IParameterSymbol { RefKind: RefKind.None },
                    _ => false,
                };
                static bool Matters(ITypeSymbol t) => t != null && (IsNonNullableType(t) || StartsWithNulls(t));
            }
            switch (init)
            {
                case BaseObjectCreationExpressionSyntax _:
                case ArrayCreationExpressionSyntax _:
                case ImplicitArrayCreationExpressionSyntax _:
                case CollectionExpressionSyntax _:
                case InterpolatedStringExpressionSyntax _:
                    return true;
                case LiteralExpressionSyntax l: return l.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.StringLiteralExpression);
                case ThrowExpressionSyntax _: return true; // (it gives no value)
                case ParenthesizedExpressionSyntax paren: return StartsNotNull(paren.Expression, model);
                case BinaryExpressionSyntax either when either.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.CoalesceExpression): return StartsNotNull(either.Right, model);
                case ConditionalExpressionSyntax either: return StartsNotNull(either.WhenTrue, model) && StartsNotNull(either.WhenFalse, model);
                // (a static readonly field that starts with an object stays that one: string.Empty, the program's own)
                case ExpressionSyntax e when model.GetSymbolInfo(e).Symbol is IFieldSymbol { IsStatic: true, IsReadOnly: true } made && IsNonNullableType(made.Type):
                    return made.ContainingType.SpecialType == SpecialType.System_String && made.Name == "Empty" || made.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).OfType<VariableDeclaratorSyntax>().Any(v =>
                        v.Initializer?.Value is BaseObjectCreationExpressionSyntax or ArrayCreationExpressionSyntax or ImplicitArrayCreationExpressionSyntax or CollectionExpressionSyntax ||
                        v.Initializer?.Value is LiteralExpressionSyntax text && text.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.StringLiteralExpression));
                case InvocationExpressionSyntax call:
                    return model.GetSymbolInfo(call).Symbol is IMethodSymbol m && IsNonNullableReturn(m) && !(model.GetOperation(call) is null);
                case IdentifierNameSyntax id:
                    // a primary constructor's parameter: each caller proves it is not null
                    return model.GetSymbolInfo(id).Symbol is IParameterSymbol ps && ps.RefKind == RefKind.None && IsNonNullableType(ps.Type);
                default: return false;
            }
        }
    }
}
