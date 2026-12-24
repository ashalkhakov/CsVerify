using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;
using Microsoft.CodeAnalysis.Text;
using CsVerify.Analyzers;

namespace CsVerify.Verifier
{
    /// <summary>
    /// A type may say of what is in a value that it isn't null: a List&lt;string&gt;'s elements, a Func&lt;string&gt;'s
    /// result. That holds because everything put there was checked, as the type it was put there through says; so no
    /// conversion may change what a type says (CSV1014): a List&lt;string?&gt; isn't a List&lt;string&gt;. C#'s nullable
    /// analysis finds these conversions, and only warns, and not where the program silences it (l!, a pragma). Here is
    /// that analysis with nothing silenced; and the conversions it says nothing of: from a type that leaves open what is
    /// in it (object, or code with the analysis disabled).
    /// </summary>
    internal static class NullabilityMismatches
    {
        /// <summary>
        /// What the compiler reports of nested nullability: of a value, an argument, a delegate's and an override's result and parameters.
        /// (Not that a type argument is nullable where the constraint is class, CS8634: generic code takes nothing from that, its T may be null.)
        /// </summary>
        private static readonly ImmutableHashSet<string> Mismatches = ImmutableHashSet.Create(
            "CS8608", "CS8609", "CS8610", "CS8611", "CS8612", "CS8613", "CS8614", "CS8615", "CS8616", "CS8617", "CS8619", "CS8620", "CS8621", "CS8622", "CS8624", "CS8631", "CS8644", "CS8645");

        /// <param name="verified">Is a method a verified library's, whose own casts were judged without this program's types?</param>
        public static IEnumerable<(SyntaxNode at, string message)> Of(Compilation compilation, IReadOnlyCollection<SyntaxTree> trees, System.Func<IMethodSymbol, bool> verified)
        {
            var made = new System.Lazy<Instances>(() => new Instances(compilation, trees));
            // (each ! on a value whose type has one in it made a space, so that every place stays where it was)
            var shown = trees.ToDictionary(t => t, t => Unsuppressed(t, compilation.ModelOf(t)));
            var changed = compilation.WithOptions(compilation.Options.WithSpecificDiagnosticOptions(Mismatches.Select(id => new KeyValuePair<string, ReportDiagnostic>(id, ReportDiagnostic.Warn)))
                .WithReportSuppressedDiagnostics(true));
            foreach (var (tree, without) in shown)
            {
                changed = changed.ReplaceSyntaxTree(tree, without);
            }
            foreach (var (tree, without) in shown)
            {
                var root = tree.GetRoot();
                foreach (var d in changed.GetSemanticModel(without).GetDiagnostics().Where(d => Mismatches.Contains(d.Id)))
                {
                    var at = root.FindNode(d.Location.SourceSpan, getInnermostNodeForTie: true);
                    if (InSpec(at, compilation.ModelOf(tree)) || d.Id == "CS8631" && !ConstrainsParts(compilation.ModelOf(tree).GetSymbolInfo(at).Symbol))
                    {
                        continue;
                    }
                    yield return (at, $"'{at}' might hold null where its new type says there is none: {d.GetMessage()}");
                }
                var model = compilation.ModelOf(tree);
                // (C# lets a string[] be a string?[] and says nothing: null could be stored through that)
                foreach (var o in root.DescendantNodes().OfType<ExpressionSyntax>().Select(e => model.GetOperation(e)).Where(o => o?.Type is IArrayTypeSymbol))
                {
                    if (Target(o) is IArrayTypeSymbol { ElementType: { IsReferenceType: true, NullableAnnotation: NullableAnnotation.Annotated } } wider && ((IArrayTypeSymbol)o.Type).ElementType is { IsReferenceType: true, NullableAnnotation: NullableAnnotation.NotAnnotated } &&
                        !(o is IArrayCreationOperation))
                    {
                        yield return (o.Syntax, $"'{o.Syntax}' is taken for a {wider.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)}, through which null could be stored in it");
                    }
                }
                foreach (var a in root.DescendantNodes().OfType<ArgumentSyntax>())
                {
                    if (model.GetTypeInfo(a.Expression).Type is INamedTypeSymbol { IsGenericType: true, IsTupleType: false } given && given.TypeArguments.Any(x => x.IsReferenceType && x.NullableAnnotation == NullableAnnotation.Annotated) &&
                        model.GetOperation(a) is IArgumentOperation { Parameter: { ContainingSymbol: IMethodSymbol m } p } && Opens(p.Type) && verified(m))
                    {
                        yield return (a, $"'{a}' may hold null, which {p.Type.ToDisplayString()} doesn't say, and '{m.Name}' might take it for one that holds none");
                    }
                }
                foreach (var (at, from, to) in root.DescendantNodes().SelectMany(n => Narrowed(n, model)))
                {
                    if (to != null && Opens(from) && (SaysOfParts(to) || to is ITypeParameterSymbol { IsValueType: false } || to is IArrayTypeSymbol { ElementType: { IsReferenceType: true, NullableAnnotation: NullableAnnotation.Annotated } }) && !InSpec(at, model) &&
                        made.Value.MayBe(to))
                    {
                        yield return (at, $"'{at}' might hold null where its type says there is none: {from.ToDisplayString()} doesn't say what is in it, and the program makes one that may");
                    }
                }
            }
        }

        /// <summary>The declared type of what a value is stored in, or given to (but a library's parameter, whose code is trusted); null where there is none.</summary>
        private static ITypeSymbol Target(IOperation value)
        {
            var at = value.Parent;
            while (at is IParenthesizedOperation || at is IConversionOperation { IsImplicit: true })
            {
                at = at.Parent;
            }
            return at switch
            {
                IArgumentOperation { Parameter: { } p } => p.DeclaringSyntaxReferences.Length > 0 ? p.Type : null,
                IVariableInitializerOperation { Parent: IVariableDeclaratorOperation { Symbol: var local } } => local.Type,
                IFieldInitializerOperation { InitializedFields: { Length: > 0 } fields } => fields[0].Type,
                IPropertyInitializerOperation { InitializedProperties: { Length: > 0 } properties } => properties[0].Type,
                IAssignmentOperation a when a.Value.Syntax.Span.Contains(value.Syntax.Span) => a.Target switch
                {
                    ILocalReferenceOperation l => l.Local.Type,
                    IParameterReferenceOperation p => p.Parameter.Type,
                    IMemberReferenceOperation { Member: IFieldSymbol f } => f.Type,
                    IMemberReferenceOperation { Member: IPropertySymbol p } => p.Type,
                    _ => null,
                },
                IConversionOperation { IsImplicit: false } c => c.Type,
                _ => null,
            };
        }

        /// <summary>Where a value is taken to be of a type narrower than its own: a cast, as, a pattern that names it.</summary>
        private static IEnumerable<(SyntaxNode at, ITypeSymbol from, ITypeSymbol to)> Narrowed(SyntaxNode n, SemanticModel model)
        {
            switch (n)
            {
                case CastExpressionSyntax c:
                    yield return (c, model.GetTypeInfo(c.Expression).Type, model.GetTypeInfo(c).Type);
                    break;
                case BinaryExpressionSyntax b when b.IsKind(SyntaxKind.AsExpression):
                    yield return (b, model.GetTypeInfo(b.Left).Type, model.GetTypeInfo(b).Type);
                    break;
                case PatternSyntax p and (DeclarationPatternSyntax or RecursivePatternSyntax { Designation: not null }) when model.GetOperation(p) is IPatternOperation of:
                    yield return (p, of.InputType, of.NarrowedType);
                    break;
                case InvocationExpressionSyntax i when model.GetSymbolInfo(i).Symbol is IMethodSymbol { Name: "Cast" or "OfType", ContainingType.Name: "Enumerable", TypeArguments: { Length: 1 } to }:
                    yield return (i, model.Compilation.ObjectType, to[0]);
                    break;
            }
        }

        /// <summary>Does a constraint of a generic member or type say something of what is in T's values (T : IEnumerable&lt;string&gt;)? Any, where it isn't known which it is.</summary>
        private static bool ConstrainsParts(ISymbol used) => used switch
        {
            IMethodSymbol { IsGenericMethod: true } m => m.OriginalDefinition.TypeParameters,
            INamedTypeSymbol { IsGenericType: true } t => t.OriginalDefinition.TypeParameters,
            _ => default,
        } is not { IsDefault: false } parameters || parameters.SelectMany(p => p.ConstraintTypes).Any(c => SaysOfParts(c) || c is IArrayTypeSymbol);

        /// <summary>A type that says nothing of what is in its values: it has no type argument, where the narrower type does.</summary>
        private static bool Opens(ITypeSymbol t) => t is IDynamicTypeSymbol or ITypeParameterSymbol or INamedTypeSymbol { IsGenericType: false };

        /// <summary>In a specification: what is in a ghost value is what its term says, not its type.</summary>
        private static bool InSpec(SyntaxNode at, SemanticModel model) =>
            at.AncestorsAndSelf().OfType<InvocationExpressionSyntax>().Any(i => model.GetSymbolInfo(i).Symbol is IMethodSymbol m && SpecSymbols.IsSpecClass(m.ContainingType)) || SpecSymbols.IsInGhostContext(at, model);

        /// <summary>Does a type say that something in its values isn't null: a type argument (an array's elements are known by themselves)?</summary>
        internal static bool SaysOfParts(ITypeSymbol t) =>
            // (a tuple's, a pair's and a nullable's own parts are known by themselves too, as a struct's fields are)
            t is INamedTypeSymbol { IsGenericType: true } n && n.TypeArguments.Any(a => NotNull(a) && !(n.IsTupleType || n.Name == "KeyValuePair" || n.OriginalDefinition.SpecialType == SpecialType.System_Nullable_T) || SaysOfParts(a));

        private static bool NotNull(ITypeSymbol a) => !a.IsValueType && a.NullableAnnotation == NullableAnnotation.NotAnnotated;

        /// <summary>
        /// The generic types a program names or makes. A List&lt;string&gt; and a List&lt;string?&gt; are one type to the runtime,
        /// so a cast from object can't tell them apart: it gives what its type says where the program has no List&lt;string?&gt;
        /// (what a library gives as an object is what the library says of it).
        /// </summary>
        private sealed class Instances
        {
            private readonly HashSet<INamedTypeSymbol> _types = new HashSet<INamedTypeSymbol>(SymbolEqualityComparer.IncludeNullability);
            /// <summary>What type parameters stand for, somewhere.</summary>
            private readonly HashSet<ITypeSymbol> _arguments = new HashSet<ITypeSymbol>(SymbolEqualityComparer.IncludeNullability);

            public Instances(Compilation compilation, IEnumerable<SyntaxTree> trees)
            {
                foreach (var tree in trees)
                {
                    var model = compilation.ModelOf(tree);
                    foreach (var e in tree.GetRoot().DescendantNodes().OfType<ExpressionSyntax>())
                    {
                        Add(model.GetTypeInfo(e).Type);
                        if (model.GetSymbolInfo(e).Symbol is IMethodSymbol { IsGenericMethod: true } m)
                        {
                            foreach (var a in m.TypeArguments)
                            {
                                _arguments.Add(a);
                                Add(a);
                            }
                        }
                    }
                }
            }

            private void Add(ITypeSymbol t)
            {
                if (t is IArrayTypeSymbol array)
                {
                    Add(array.ElementType);
                }
                if (t is INamedTypeSymbol { IsGenericType: true, IsUnboundGenericType: false } n && _types.Add(n))
                {
                    foreach (var a in n.TypeArguments)
                    {
                        _arguments.Add(a);
                        Add(a);
                    }
                }
                else if (t is INamedTypeSymbol { IsGenericType: false } plain && _types.Add(plain))
                {
                    Add(plain.BaseType);
                }
            }

            private bool MayBeNull(ITypeSymbol a) =>
                !a.IsValueType && (a.NullableAnnotation != NullableAnnotation.NotAnnotated || a is ITypeParameterSymbol && _arguments.Any(x => x is not ITypeParameterSymbol && MayBeNull(x)));

            /// <summary>May an object of this type be one the program made of a type that says less: a null where this says there is none?</summary>
            public bool MayBe(ITypeSymbol to)
            {
                switch (to)
                {
                    case IArrayTypeSymbol: return true;
                    case ITypeParameterSymbol: return _arguments.Any(a => a is not ITypeParameterSymbol && SaysOfParts(a) && MayBe(a));
                    case INamedTypeSymbol { IsGenericType: true } n:
                        return n.TypeArguments.Any(a => a is not ITypeParameterSymbol && MayBe(a)) ||
                               _types.SelectMany(t => t.AllInterfaces.Append(t).Concat(Bases(t))).Where(t => SymbolEqualityComparer.Default.Equals(t.OriginalDefinition, n.OriginalDefinition))
                                   .Any(t => t.TypeArguments.Zip(n.TypeArguments, n.OriginalDefinition.TypeParameters).Any(x => NotNull(x.Second) && MayBeNull(x.First) && !Refused(x.Third)));
                    default: return false;
                }
            }

            /// <summary>A library's type parameter constrained notnull (a dictionary's keys): it throws for a null.</summary>
            private static bool Refused(ITypeParameterSymbol p) => p.HasNotNullConstraint && p.DeclaringSyntaxReferences.Length == 0;

            private static IEnumerable<INamedTypeSymbol> Bases(INamedTypeSymbol t)
            {
                for (var b = t.BaseType; b != null; b = b.BaseType)
                {
                    yield return b;
                }
            }
        }

        private static SyntaxTree Unsuppressed(SyntaxTree tree, SemanticModel model)
        {
            var bangs = tree.GetRoot().DescendantNodes().OfType<PostfixUnaryExpressionSyntax>()
                .Where(p => p.IsKind(SyntaxKind.SuppressNullableWarningExpression) && Parts(model.GetTypeInfo(p.Operand).Type))
                .Select(p => new TextChange(p.OperatorToken.Span, " ")).ToList();
            return bangs.Count == 0 ? tree : tree.WithChangedText(tree.GetText().WithChanges(bangs));
        }

        private static bool Parts(ITypeSymbol t) => t is IArrayTypeSymbol || t is INamedTypeSymbol { IsGenericType: true } || t is INamedTypeSymbol { IsTupleType: true };
    }
}
