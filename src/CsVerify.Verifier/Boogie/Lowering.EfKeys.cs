using CsVerify.Analyzers;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using Microsoft.CodeAnalysis;
using System.Collections.Generic;
using System.Linq;
using static CsVerify.Verifier.Boogie.KOp;
using static CsVerify.Verifier.Boogie.KernelTypes;
namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// The foreign keys EF sets from navigations: where it detects changes (Entry, SaveChanges), or comes to track a graph
    /// (Add, Attach, Update), a dependent's key becomes that of the principal its reference holds, or of the one whose
    /// collection it is in; a nullable one becomes null where it is taken out of one, or its principal removed.
    /// Nothing is said of the keys in a method that changes no navigation, itself or by what it calls: what the caller of
    /// one left to detect is its caller's to forget (KeysMayFollow after its call).
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>What code does to navigations: assigns a reference; changes a collection; removes an entity.</summary>
        [System.Flags]
        private enum Links
        {
            None = 0,
            References = 1,
            Collections = 2,
            Removes = 4,
        }

        /// <summary>The own changes of a piece of code, the members of the program it runs, and whether it runs code not seen (a delegate, an override).</summary>
        private sealed class LinkCode
        {
            public Links Own;
            public readonly HashSet<IMethodSymbol> Runs = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            public bool Unseen;
        }

        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<SyntaxNode, LinkCode> _linkCode =
            new System.Runtime.CompilerServices.ConditionalWeakTable<SyntaxNode, LinkCode>();

        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Compilation, object> _programLinks =
            new System.Runtime.CompilerServices.ConditionalWeakTable<Compilation, object>();

        private Links? _links;

        /// <summary>What the member being verified (with its lambdas), and all it calls, do to navigations.</summary>
        private Links LinksChanged => _links ??= _decl == null ? Links.References | Links.Collections | Links.Removes
            : LinksOf(_decl.AncestorsAndSelf().OfType<MemberDeclarationSyntax>().FirstOrDefault(m => m is not BaseTypeDeclarationSyntax) ?? _decl);

        /// <summary>
        /// What the member being verified does to navigations but in this call: what may be left to detect when it is
        /// made. (In a loop or a lambda, the call itself may have run before.)
        /// </summary>
        private Links LinksBefore(SyntaxNode call)
        {
            var member = call?.AncestorsAndSelf().OfType<MemberDeclarationSyntax>().FirstOrDefault(m => m is not BaseTypeDeclarationSyntax);
            return _decl == null || member == null || call.Ancestors().TakeWhile(n => n != member).Any(n => n is AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax or
                    WhileStatementSyntax or DoStatementSyntax or ForStatementSyntax or CommonForEachStatementSyntax or GotoStatementSyntax) || member.DescendantNodes().OfType<GotoStatementSyntax>().Any()
                ? LinksChanged : LinksOf(member, LinksIn(member, call));
        }

        private static Links LinksOf(SyntaxNode code, LinkCode first = null)
        {
            var found = Links.None;
            var seen = new HashSet<SyntaxNode>();
            var work = new Stack<SyntaxNode>();
            work.Push(code);
            while (work.Count > 0)
            {
                var next = work.Pop();
                if (!seen.Add(next))
                {
                    continue;
                }
                var own = next == code && first != null ? first : LinkCodeOf(next);
                found |= own.Own | (own.Unseen ? ProgramLinks() : Links.None);
                foreach (var r in own.Runs.SelectMany(m => m.DeclaringSyntaxReferences))
                {
                    work.Push(r.GetSyntax());
                }
            }
            return found;
        }

        /// <summary>What any code of the program does to navigations: what a delegate, or an override, may.</summary>
        private static Links ProgramLinks() => (Links)_programLinks.GetValue(KernelTypes.Compilation, c =>
            (object)c.SyntaxTrees.SelectMany(t => t.GetRoot().DescendantNodes(n => n is not MemberDeclarationSyntax || n is BaseTypeDeclarationSyntax or BaseNamespaceDeclarationSyntax))
                .Where(n => n is MemberDeclarationSyntax and not BaseTypeDeclarationSyntax and not BaseNamespaceDeclarationSyntax)
                .Aggregate(Links.None, (all, m) => all | LinkCodeOf(m).Own));

        private static LinkCode LinkCodeOf(SyntaxNode code) => _linkCode.GetValue(code, node => LinksIn(node, null));

        /// <summary>The links of a piece of code, of a call in it (if given) only its receiver and its arguments.</summary>
        private static LinkCode LinksIn(SyntaxNode node, SyntaxNode call)
        {
            var found = new LinkCode();
            var called = call is InvocationExpressionSyntax { Expression: var by } ? by : call;
            var name = called switch
            {
                MemberAccessExpressionSyntax a => a.Name,
                MemberBindingExpressionSyntax b => b.Name,
                _ => called,
            };
            var model = KernelTypes.Compilation.ModelOf(node.SyntaxTree);
            foreach (var x in node.DescendantNodesAndSelf())
            {
                if (x is not (ExpressionSyntax or ConstructorInitializerSyntax) || call != null && (x == call || x == called || x == name))
                {
                    continue;
                }
                switch (model.GetSymbolInfo(x).Symbol)
                {
                    case IMethodSymbol { MethodKind: MethodKind.DelegateInvoke }:
                        found.Unseen = true;
                        break;
                    case IMethodSymbol m when m.DeclaringSyntaxReferences.Length > 0:
                        found.Runs.Add(m.OriginalDefinition);
                        found.Unseen |= Dispatched(m);
                        break;
                    case IMethodSymbol { Name: "Remove" or "RemoveRange" } m when IsEfMethod(m) || m.ContainingType != null && KernelTypes.Ef.IsContextType(m.ContainingType):
                        found.Own |= Links.Removes;
                        break;
                    case IFieldSymbol { Name: "Deleted", ContainingType.Name: "EntityState" }:
                        found.Own |= Links.Removes;
                        break;
                    case IPropertySymbol p when x is not MemberAccessExpressionSyntax { Name: var n } || n != x:
                        foreach (var accessor in new[] { p.GetMethod, p.SetMethod }.Where(a => a != null && a.DeclaringSyntaxReferences.Length > 0))
                        {
                            found.Runs.Add(accessor.OriginalDefinition);
                        }
                        if (KernelTypes.Ef.EntityOf(p.Type) != null)
                        {
                            found.Own |= Assigned(x, model) ? Links.References : Links.None;
                        }
                        else if (HoldsEntities(p.Type) && Changes(x, model))
                        {
                            found.Own |= Links.Collections;
                        }
                        break;
                    // (a collection navigation kept in a field)
                    case IFieldSymbol f when HoldsEntities(f.Type) && Changes(x, model):
                        found.Own |= Links.Collections;
                        break;
                    case IFieldSymbol f when KernelTypes.Ef.EntityOf(f.Type) != null && KernelTypes.Ef.EntityOf(f.ContainingType) != null && Assigned(x, model):
                        found.Own |= Links.References;
                        break;
                }
            }
            return found;
        }

        private static bool HoldsEntities(ITypeSymbol t) => EfModel.NavigationTarget(t, out bool many) is ITypeSymbol of && many && KernelTypes.Ef.EntityOf(of) != null;

        /// <summary>The whole of a member's use: x.P for its name P.</summary>
        private static SyntaxNode Whole(SyntaxNode x)
        {
            while (x.Parent is MemberAccessExpressionSyntax m && m.Name == x || x.Parent is ParenthesizedExpressionSyntax or PostfixUnaryExpressionSyntax || x.Parent is MemberBindingExpressionSyntax)
            {
                x = x.Parent;
            }
            return x;
        }

        private static bool Assigned(SyntaxNode x, SemanticModel model) => x is ExpressionSyntax e && Writes.At(e, model);

        /// <summary>
        /// May the use of a collection change what it holds: assigned (but a new empty one), a method called on it that isn't
        /// one that only reads, or given to anything else that might (a local, an argument, a result)?
        /// </summary>
        private static bool Changes(SyntaxNode x, SemanticModel model)
        {
            if (Assigned(x, model))
            {
                x = Whole(x);
                return x.Parent is not AssignmentExpressionSyntax { Right: var to } || to switch
                {
                    BaseObjectCreationExpressionSyntax made => made.ArgumentList?.Arguments.Count > 0 || made.Initializer?.Expressions.Count > 0,
                    InitializerExpressionSyntax held => held.Expressions.Count > 0,
                    CollectionExpressionSyntax held => held.Elements.Count > 0,
                    _ => true,
                };
            }
            x = Whole(x);
            switch (x.Parent)
            {
                case MemberAccessExpressionSyntax { Parent: InvocationExpressionSyntax call }:
                    return ChangesIt(model.GetSymbolInfo(call).Symbol as IMethodSymbol);
                case ConditionalAccessExpressionSyntax conditional:
                    return conditional.Expression == x && conditional.WhenNotNull.DescendantNodesAndSelf().OfType<InvocationExpressionSyntax>().Any(call => ChangesIt(model.GetSymbolInfo(call).Symbol as IMethodSymbol));
                case MemberAccessExpressionSyntax or ForEachStatementSyntax or BinaryExpressionSyntax or IsPatternExpressionSyntax or LambdaExpressionSyntax or QueryClauseSyntax or JoinClauseSyntax or ExpressionStatementSyntax:
                    return false;
                case ElementAccessExpressionSyntax cell:
                    return Assigned(cell, model);
                case ArgumentSyntax { Parent.Parent: InvocationExpressionSyntax given }:
                    return !(model.GetSymbolInfo(given).Symbol is IMethodSymbol { ContainingType.Name: "Enumerable" or "Queryable" } || given.ToString().StartsWith("nameof", System.StringComparison.Ordinal) || SpecSymbols.IsSpecClass(model.GetSymbolInfo(given).Symbol?.ContainingType));
                // (what a property gives: read where it is used)
                case ArrowExpressionClauseSyntax { Parent: PropertyDeclarationSyntax }:
                    return false;
                default:
                    return true;
            }
        }

        private static bool ChangesIt(IMethodSymbol m) =>
            m == null || !(m.IsExtensionMethod || m.Name is "Contains" or "Count" or "IndexOf" or "LastIndexOf" or "Find" or "FindIndex" or "FindAll" or "Exists" or "TrueForAll" or "ToArray" or "GetEnumerator" or "BinarySearch" or "ConvertAll" or "GetRange" or "CopyTo" or "AsReadOnly");

        /// <summary>
        /// body, of every object y (a variable of it), used where the solver has the term used: left to it, a fact that
        /// reads a navigation is one of the object it leads to too, and of that one's, without end.
        /// </summary>
        private static KQuant Said(KVar y, KExpr body, KExpr used, int weight = 0) =>
            new KQuant(true, "Ref", null, Nameless.CloseName(body, y.Name), new[] { Nameless.CloseName(used, y.Name) }) { Weight = weight };

        /// <summary>
        /// EF has detected the changes of the entities detected holds of (tracked by c; null: by any context a call may
        /// have reached): of their foreign keys nothing is known where the member changes navigations and the reference
        /// holds an entity of another key, or it changes collections; of a nullable one, where it changes either, or
        /// removes what a key may name.
        /// </summary>
        private void KeysMayFollow(KExpr c, SyntaxNode at, System.Func<KExpr, KExpr> detected = null)
        {
            if (_failed == null || LinksChanged == Links.None)
            {
                return;
            }
            bool changes = (LinksChanged & (Links.References | Links.Collections)) != 0;
            var y = new KVar("y$");
            var deletes = new Dictionary<EfModel.Entity, KExpr>();
            // (does the context hold a deleted one? Asked once: a question of each key's own principal names more objects)
            KExpr Deletes(EfModel.Entity principal)
            {
                if (!deletes.TryGetValue(principal, out var any))
                {
                    var known = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
                    Emit(KHavoc.Of(known));
                    deletes[principal] = any = new KVar(known);
                    var z = new KVar("z$");
                    Emit(KSpecStmt.AssumedFree(Implies(any, KQuant.Exists("z$", "Ref", AndAlso(Eq(State(c, z), I(Deleted)), Isa(z, principal)))), at, argumentAt: at));
                }
                return any;
            }
            foreach (var key in KernelTypes.Ef.ForeignKeyLinks().Where(l => IsField(l.Column)).GroupBy(l => l.Column, SymbolEqualityComparer.Default).OrderBy(g => g.Key.ToDisplayString(), System.StringComparer.Ordinal))
            {
                var column = (IPropertySymbol)key.Key;
                bool nullable = !column.Type.IsValueType || IsNullableValue(column.Type);
                if (!changes && !nullable)
                {
                    continue;
                }
                _p.AddField(column.OriginalDefinition);
                var other = new KVar(ValueMap(column.Type));
                var map = FieldMap(column.OriginalDefinition);
                var value = ColumnOf(column, y);
                KExpr may = KLit.False;
                foreach (var link in key)
                {
                    var simple = link.Principal.Key.Count == 1 && KeyMatches(column, link.Principal.Key[0]) && IsField(link.Principal.Key[0]);
                    if ((LinksChanged & Links.References) != 0)
                    {
                        if (link.ToPrincipal != null && IsField(link.ToPrincipal) && simple && (link.ToDependent == null || HoldsEntities(link.ToDependent.Type)))
                        {
                            _p.AddField(link.ToPrincipal.OriginalDefinition);
                            _p.AddField(link.Principal.Key[0].OriginalDefinition);
                            var held = Sel(FieldMap(link.ToPrincipal.OriginalDefinition), y);
                            var id = ColumnOf(link.Principal.Key[0], held);
                            var has = IsNullableValue(column.Type) ? AndAlso(NotNull(value), Eq(NullableValue(value, column.Type), id)) : Eq(value, id);
                            // (it isn't the key it has: it becomes that; or a temporary value, of one still to be generated)
                            may = OrElse(may, AndAlso(Ne(held, Null), OrElse(Not(has), NotSet(link.Principal.Key[0], id))));
                        }
                        // (one to one, set from either end; a key of several columns)
                        else
                        {
                            may = KLit.True;
                        }
                    }
                    if ((LinksChanged & Links.Collections) != 0 && link.ToDependent != null && HoldsEntities(link.ToDependent.Type))
                    {
                        may = KLit.True;
                    }
                    if (nullable && (changes || (LinksChanged & Links.Removes) != 0))
                    {
                        may = OrElse(may, changes || c == null ? KLit.True : Deletes(link.Principal));
                    }
                }
                if (may == KLit.False)
                {
                    continue;
                }
                var those = AndAlso(AndAlso(c == null ? KLit.True : Ne(State(c, y), I(EfDetached)), detected?.Invoke(y) ?? KLit.True), may);
                Emit(KRow.Of(map, null, MapLambda("y$", "Ref", Ite(AndAlso(HasColumn(column, y), those), ToHold(column, Sel(other, y)), Sel(map, y)))));
            }
        }
    }
}
