using System.Collections.Generic;
using System.Linq;
using CsVerify.Verifier.Boogie;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace CsVerify.Verifier
{
    /// <summary>
    /// What code writes: the one definition of it, which every analysis asks (what a lambda changes of what it captures,
    /// what a method changes of the heap, whether a variable keeps its value). Two that differ are a false proof: one
    /// takes for unchanged what the other knows is changed. Of variables it is the compiler's own answer (its data-flow
    /// analysis); of a place an expression names (a field, an element), <see cref="At"/>, which WritesTests holds to it.
    /// </summary>
    internal static class Writes
    {
        /// <summary>The variables declared outside a lambda, a local function or an expression that code in it writes, or may by a reference it takes.</summary>
        public static IEnumerable<ISymbol> Outside(SyntaxNode code, SemanticModel model)
        {
            // (a query's clause is a lambda without syntax of its own: the whole query)
            code = code as StatementSyntax ?? (SyntaxNode)code.FirstAncestorOrSelf<ExpressionSyntax>();
            var flow = code is ExpressionSyntax e ? model.AnalyzeDataFlow(e) : model.AnalyzeDataFlow((StatementSyntax)code);
            // (an inline array written through a span of it: the compiler has the variable as read)
            return flow.WrittenInside.Concat(code.DescendantNodes().OfType<IdentifierNameSyntax>().Where(id => At(id, model)).Select(id => model.GetSymbolInfo(id).Symbol))
                .Where(s => s is ILocalSymbol or IParameterSymbol && !s.DeclaringSyntaxReferences.Any(r => r.SyntaxTree == code.SyntaxTree && code.Span.Contains(r.Span)))
                .Distinct(SymbolEqualityComparer.Default);
        }

        /// <summary>
        /// Is what this expression names written where it stands: assigned (a part of a tuple too), counted up or down, or
        /// a reference to it taken (ref, out, a receiver by reference), whole or a member of the struct it holds?
        /// </summary>
        public static bool At(ExpressionSyntax place, SemanticModel model)
        {
            SyntaxNode e = place.Parent switch
            {
                MemberAccessExpressionSyntax named when named.Name == place => named,
                MemberBindingExpressionSyntax bound => bound,
                _ => place,
            };
            while (true)
            {
                switch (e.Parent)
                {
                    case ParenthesizedExpressionSyntax or CheckedExpressionSyntax:
                    case PostfixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.SuppressNullableWarningExpression }:
                    // ((b ? ref x : ref y) = ..., ref b ? ref x : ref y)
                    case ConditionalExpressionSyntax choice when choice.Condition != e:
                        e = e.Parent;
                        continue;
                    // ((x, y) = ..., at any depth)
                    case ArgumentSyntax { Parent: TupleExpressionSyntax tuple }:
                        while (tuple.Parent is ArgumentSyntax { Parent: TupleExpressionSyntax outer })
                        {
                            tuple = outer;
                        }
                        return tuple.Parent is AssignmentExpressionSyntax assigned && assigned.Left == tuple || tuple.Parent is ForEachVariableStatementSyntax each && each.Variable == tuple;
                    case MemberAccessExpressionSyntax member when member.Expression == e:
                        if (model.GetSymbolInfo(member).Symbol is IMethodSymbol { ReducedFrom: { } extension })
                        {
                            return extension.Parameters[0].RefKind == RefKind.Ref;
                        }
                        // (a property's value, or a call's, is a copy, unless it is a reference)
                        if (!InPlace(e, model))
                        {
                            return false;
                        }
                        switch (model.GetSymbolInfo(member).Symbol)
                        {
                            case IMethodSymbol called: return KernelTypes.WritesStructThis(called);
                            case IPropertySymbol { GetMethod: { } getter } when KernelTypes.WritesStructThis(getter): return true;
                        }
                        e = member;
                        continue;
                    // (a struct's indexer; not a span's, whose cells are elsewhere)
                    case ElementAccessExpressionSyntax cell when cell.Expression == e && InPlace(e, model) && model.GetTypeInfo(e).Type is { IsRefLikeType: false }:
                        // (a range of an inline array: a span of its elements)
                        if (model.GetTypeInfo(cell).Type is { IsRefLikeType: true })
                        {
                            return true;
                        }
                        e = cell;
                        continue;
                    // (taken by reference: whoever holds the reference may write it)
                    case RefExpressionSyntax:
                        return true;
                    case AssignmentExpressionSyntax a:
                        return a.Left == e || ToSpan(e, model);
                    case PrefixUnaryExpressionSyntax pre:
                        return pre.Kind() is SyntaxKind.PreIncrementExpression or SyntaxKind.PreDecrementExpression or SyntaxKind.AddressOfExpression;
                    case PostfixUnaryExpressionSyntax post:
                        return post.Kind() is SyntaxKind.PostIncrementExpression or SyntaxKind.PostDecrementExpression;
                    case ArgumentSyntax argument:
                        return argument.RefKindKeyword.Kind() is SyntaxKind.RefKeyword or SyntaxKind.OutKeyword || ToSpan(e, model);
                    case ForEachStatementSyntax { Type: RefTypeSyntax } loop when loop.Expression == e:
                        return InPlace(e, model) && model.GetTypeInfo(loop.Expression).Type is { IsRefLikeType: false };
                    default:
                        return ToSpan(e, model);
                }
            }
        }

        /// <summary>Does the expression name where a struct is, so that a write of a member is a write of it: not a reference's object, nor a copy?</summary>
        private static bool InPlace(SyntaxNode e, SemanticModel model) =>
            e is ExpressionSyntax x && model.GetTypeInfo(x).Type is { IsValueType: true } &&
            model.GetSymbolInfo(x).Symbol switch
            {
                IPropertySymbol p => p.RefKind != RefKind.None,
                IMethodSymbol m => m.RefKind != RefKind.None,
                _ => true,
            };

        /// <summary>An inline array made a span of its elements, which writes them.</summary>
        private static bool ToSpan(SyntaxNode e, SemanticModel model) =>
            e is ExpressionSyntax x && (e.Parent is CastExpressionSyntax cast && model.GetTypeInfo(cast).Type is { } to ? model.ClassifyConversion(x, to) : model.GetConversion(x)).IsInlineArray;
    }
}
