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
    /// <summary>
    /// The element kinds whose collections have one storage for generic code and for the code that knows the element
    /// type (KernelTypes.SharedKinds). A generic type's code reads and writes a collection of its type parameter as
    /// boxes, and the collection may be one that code which knows T holds too (a field's list, an array handed to a
    /// constructor): no call hands a view over between them. So the collections of every kind such a type parameter is
    /// given are kept as boxes everywhere, as Dafny keeps all of them, and the code that knows the type unboxes.
    ///
    /// A type parameter's collections are read as boxes where an expression of the program's that is one (a
    /// collection of it, or a member declared as a collection of its class's) is used for more than its reference:
    /// indexed, enumerated, given to a member or to code without sources, made with elements. An expression that is
    /// only assigned, returned, compared, asked its length, or given to a method of the program's (whose own code is
    /// looked at) hands the reference on and reads no element. Such a type parameter shares its kinds if it is a
    /// type's, or is given a type's (a method called by a generic type with its T): a method's own collections are
    /// handed over at its calls (KernelTypes.HandedOver). The kinds are those of the type arguments the program
    /// constructs the type (or calls the method) with, and of the type parameters it is constructed with, in turn.
    /// </summary>
    internal static class SharedItems
    {
        public static HashSet<string> Kinds(Compilation c, IEnumerable<SyntaxTree> trees)
        {
            // (for a test of the storage itself: every kind shared)
            if (System.Environment.GetEnvironmentVariable("CSVERIFY_SHARE_ALL") == "1")
            {
                return new HashSet<string>(Widths.Keys.Select(NameOf).Append("Boolean").Append("Ref").Append(DecimalKind).Append(InstantKind).Append(OpaqueKind).Append(GuidKind).Append("Single").Append("Double"));
            }
            var reads = new HashSet<ITypeParameterSymbol>(SymbolEqualityComparer.Default);
            var given = new Dictionary<ITypeParameterSymbol, HashSet<string>>(SymbolEqualityComparer.Default);
            var flows = new Dictionary<ITypeParameterSymbol, HashSet<ITypeParameterSymbol>>(SymbolEqualityComparer.Default);
            var seen = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
            // (of the kinds that have no map of an array's cells, those the program has an array of; a decimal's, any
            // collection of: its lists have had no storage of their own)
            var boxed = new HashSet<string>();

            void Give(ITypeParameterSymbol parameter, ITypeSymbol argument)
            {
                parameter = (ITypeParameterSymbol)parameter.OriginalDefinition;
                if (argument is ITypeParameterSymbol from && IsTypeParameter(from))
                {
                    from = (ITypeParameterSymbol)from.OriginalDefinition;
                    if (!flows.TryGetValue(from, out var to))
                    {
                        flows[from] = to = new HashSet<ITypeParameterSymbol>(SymbolEqualityComparer.Default);
                    }
                    to.Add(parameter);
                }
                else if (SharedKind(argument) is string kind)
                {
                    if (!given.TryGetValue(parameter, out var kinds))
                    {
                        given[parameter] = kinds = new HashSet<string>();
                    }
                    kinds.Add(kind);
                }
            }

            void Type(ITypeSymbol t)
            {
                if (t == null || !seen.Add(t))
                {
                    return;
                }
                switch (t)
                {
                    case IArrayTypeSymbol a:
                        if (ArraysAreBoxes(a.ElementType))
                        {
                            boxed.Add(SharedKind(a.ElementType));
                        }
                        Type(a.ElementType);
                        break;
                    case INamedTypeSymbol n:
                        // (a span's cells are an array's)
                        if (n.Arity == 1 && n.Name is "Span" or "ReadOnlySpan" or "ArraySegment" && ArraysAreBoxes(n.TypeArguments[0]))
                        {
                            boxed.Add(SharedKind(n.TypeArguments[0]));
                        }
                        for (var of = n; of != null; of = of.ContainingType)
                        {
                            for (int k = 0; k < of.TypeArguments.Length; k++)
                            {
                                Give(of.OriginalDefinition.TypeParameters[k], of.TypeArguments[k]);
                                Type(of.TypeArguments[k]);
                            }
                        }
                        break;
                }
            }

            // (a collection of type parameters of the program's whose values are boxes: the parameters; a
            // dictionary's are its keys' and its values')
            IEnumerable<ITypeParameterSymbol> Elements(ITypeSymbol t) =>
                (t is IArrayTypeSymbol { IsSZArray: true } a ? new[] { a.ElementType }
                 : t is INamedTypeSymbol n && (CollectionKind(n) is "List" or "Stack" or "Queue" or "HashSet" or "Dictionary" || n.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic" &&
                     n.Name is "IList" or "IReadOnlyList" or "ICollection" or "IReadOnlyCollection" or "IEnumerable" && n.TypeArguments.Length == 1) ? n.TypeArguments : Enumerable.Empty<ITypeSymbol>())
                .OfType<ITypeParameterSymbol>().Where(p => IsTypeParameter(p) && p.DeclaringSyntaxReferences.Length > 0).Select(p => (ITypeParameterSymbol)p.OriginalDefinition);

            // (a stack, a queue, a set or a dictionary: handed over by no call, a method's as a type's)
            bool Kept(ITypeSymbol t) => t is INamedTypeSymbol n && CollectionKind(n) is "Stack" or "Queue" or "HashSet" or "Dictionary";
            var kept = new HashSet<ITypeParameterSymbol>(SymbolEqualityComparer.Default);

            foreach (var tree in trees)
            {
                var model = c.ModelOf(tree);

                // (is the expression's reference only handed on here: no element of it read, written or made?)
                bool HandedOn(ExpressionSyntax e)
                {
                    switch (e.Parent)
                    {
                        // (the expression around it is looked at where it is)
                        case ParenthesizedExpressionSyntax _:
                        case CastExpressionSyntax _:
                        case PostfixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.SuppressNullableWarningExpression }:
                        case ConditionalExpressionSyntax conditional when conditional.Condition != e:
                        case ConditionalAccessExpressionSyntax access when access.WhenNotNull == e:
                        case SwitchExpressionArmSyntax arm when arm.Expression == e:
                        case MemberAccessExpressionSyntax named when named.Name == e:
                        case BinaryExpressionSyntax { RawKind: (int)SyntaxKind.EqualsExpression or (int)SyntaxKind.NotEqualsExpression or (int)SyntaxKind.CoalesceExpression }:
                        case BinaryExpressionSyntax { RawKind: (int)SyntaxKind.AsExpression } cast when cast.Left == e:
                        case AssignmentExpressionSyntax { RawKind: (int)SyntaxKind.SimpleAssignmentExpression or (int)SyntaxKind.CoalesceAssignmentExpression }:
                        // (a member set in an object's or a with's initializer)
                        case InitializerExpressionSyntax { RawKind: (int)SyntaxKind.ObjectInitializerExpression or (int)SyntaxKind.WithInitializerExpression } when e is AssignmentExpressionSyntax:
                        case EqualsValueClauseSyntax _:
                        case ReturnStatementSyntax _:
                        case ArrowExpressionClauseSyntax _:
                        case ExpressionStatementSyntax _:
                        case LambdaExpressionSyntax lambda when lambda.ExpressionBody == e:
                        case IsPatternExpressionSyntax { Pattern: ConstantPatternSyntax { Expression.RawKind: (int)SyntaxKind.NullLiteralExpression } or
                                                                  UnaryPatternSyntax { Pattern: ConstantPatternSyntax { Expression.RawKind: (int)SyntaxKind.NullLiteralExpression } } }:
                            return true;
                        // (its length: one for every reading of its elements)
                        case MemberAccessExpressionSyntax { Name.Identifier.Text: "Length" or "Count" } length when length.Expression == e:
                            return !(length.Parent is InvocationExpressionSyntax called && called.Expression == length);
                        // (given to a method of the program's as a collection of a type parameter: that method's own code says what is read)
                        case ArgumentSyntax argument:
                            return model.GetOperation(argument) is IArgumentOperation { ArgumentKind: ArgumentKind.Explicit, Parameter: { } taken } &&
                                   taken.ContainingSymbol is IMethodSymbol { MethodKind: not MethodKind.DelegateInvoke } callee && callee.OriginalDefinition.DeclaringSyntaxReferences.Length > 0 &&
                                   Elements(taken.OriginalDefinition.Type).Any();
                        default:
                            return false;
                    }
                }

                foreach (var node in tree.GetRoot().DescendantNodes())
                {
                    if (node is ExpressionSyntax || node is TypeSyntax)
                    {
                        var info = model.GetTypeInfo(node);
                        Type(info.Type);
                        Type(info.ConvertedType);
                        var symbol = model.GetSymbolInfo(node).Symbol;
                        if (symbol is IMethodSymbol { IsGenericMethod: true } m)
                        {
                            for (int k = 0; k < m.TypeArguments.Length; k++)
                            {
                                Give(m.OriginalDefinition.TypeParameters[k], m.TypeArguments[k]);
                                Type(m.TypeArguments[k]);
                            }
                        }
                        Type(symbol?.ContainingType);
                        // (a type's name is no value)
                        if (!(node is ExpressionSyntax value) || symbol is ITypeSymbol)
                        {
                            continue;
                        }
                        // (an array made for a params parameter of a type parameter's values: made with elements, as boxes)
                        if (symbol is IMethodSymbol { Parameters: [.., { IsParams: true } rest] } && Elements(rest.Type).FirstOrDefault() is ITypeParameterSymbol spread &&
                            (model.GetOperation(node) switch { IInvocationOperation call => call.Arguments, IObjectCreationOperation made => made.Arguments, _ => default }) is { IsDefault: false } arguments &&
                            arguments.Any(x => x.ArgumentKind != ArgumentKind.Explicit && x.Value is IArrayCreationOperation { Initializer.ElementValues.Length: > 0 }))
                        {
                            reads.Add(spread);
                        }
                        bool makes = node is ArrayCreationExpressionSyntax { Initializer: not null } || node is ImplicitArrayCreationExpressionSyntax ||
                                     node is CollectionExpressionSyntax { Elements.Count: > 0 } || node is BaseObjectCreationExpressionSyntax { Initializer: not null };
                        foreach (var type in new[] { info.Type, info.ConvertedType })
                        {
                            if (!Elements(type).Any() || !makes && HandedOn(value))
                            {
                                continue;
                            }
                            // (and as its member is declared: a field T[] of G<T> read as U[] through G<U>)
                            var declared = symbol?.OriginalDefinition switch { IFieldSymbol f => f.Type, IPropertySymbol p => p.Type, IMethodSymbol r => r.ReturnType, IParameterSymbol x => x.Type, _ => null };
                            foreach (var of in Elements(type).Concat(Elements(declared)).ToList())
                            {
                                if (reads.Add(of) && System.Environment.GetEnvironmentVariable("CSVERIFY_TRACE") != null)
                                {
                                    var at = node.GetLocation().GetLineSpan();
                                    System.Console.Error.WriteLine($"a collection of {of.ContainingSymbol.Name}'s {of.Name} is read as boxes: '{node}' ({System.IO.Path.GetFileName(at.Path)}:{at.StartLinePosition.Line + 1})");
                                }
                                if (Kept(type) || Kept(declared))
                                {
                                    kept.Add(of);
                                }
                            }
                        }
                    }
                    else if (model.GetDeclaredSymbol(node) is ISymbol d)
                    {
                        Type(d switch { IMethodSymbol m => m.ReturnType, IPropertySymbol pr => pr.Type, IFieldSymbol f => f.Type, ILocalSymbol l => l.Type, IParameterSymbol ps => ps.Type, INamedTypeSymbol nt => nt.BaseType, _ => null });
                        foreach (var i in (d as INamedTypeSymbol)?.Interfaces ?? System.Collections.Immutable.ImmutableArray<INamedTypeSymbol>.Empty)
                        {
                            Type(i);
                        }
                    }
                }
            }
            // (what a type parameter is given reaches the parameters it is passed on to)
            bool changed = true;
            while (changed)
            {
                changed = false;
                foreach (var (from, to) in flows)
                {
                    if (!given.TryGetValue(from, out var kinds))
                    {
                        continue;
                    }
                    foreach (var p in to)
                    {
                        if (!given.TryGetValue(p, out var theirs))
                        {
                            given[p] = theirs = new HashSet<string>();
                        }
                        int before = theirs.Count;
                        theirs.UnionWith(kinds);
                        changed |= theirs.Count != before;
                    }
                }
            }
            // (a type's own parameter, or one a type's is given to: no call of a method hands its collections over)
            var ofTypes = new HashSet<ITypeParameterSymbol>(flows.Keys.Concat(reads).Where(p => p.TypeParameterKind == TypeParameterKind.Type).Concat(kept), SymbolEqualityComparer.Default);
            for (var next = ofTypes.ToList(); next.Count > 0;)
            {
                next = next.SelectMany(p => flows.TryGetValue(p, out var to) ? to : Enumerable.Empty<ITypeParameterSymbol>()).Where(ofTypes.Add).ToList();
            }
            return new HashSet<string>(reads.Where(ofTypes.Contains).SelectMany(h => given.TryGetValue(h, out var kinds) ? kinds : Enumerable.Empty<string>()).Concat(boxed));
        }
    }
}
