using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Database queries kept as values: in a local written on some paths only, one of two, or returned by a method of the
    /// program. Which query one is depends on the path, so of its rows only what every value it may have agrees on is
    /// known (its origin, a join over those values): some rows of one table, through that entity's query filters unless
    /// a value ignores them. Which rows, and in which order, isn't.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>What every value a query may have agrees on.</summary>
        private sealed record QueryOrigin(EfModel.Entity Entity)
        {
            /// <summary>The context's operand, where every value is read through that one; null: some context.</summary>
            public IOperation Context { get; init; }
            /// <summary>Does a value track its rows, does one not? (Both: which, depends on the path.)</summary>
            public bool Tracks { get; init; } = true;
            public bool TracksNot { get; init; }
            public bool IdentityResolution { get; init; }
            public bool IgnoreFilters { get; init; }
            public bool Includes { get; init; }

            /// <summary>No value found yet, on the way round a cycle (q = q.Where(...)): the join's least element.</summary>
            public static readonly QueryOrigin None = new QueryOrigin((EfModel.Entity)null);

            public static QueryOrigin Join(QueryOrigin a, QueryOrigin b) =>
                a == null || b == null ? null
                : ReferenceEquals(a, None) ? b
                : ReferenceEquals(b, None) ? a
                : !ReferenceEquals(a.Entity, b.Entity) ? null
                : new QueryOrigin(a.Entity)
                {
                    Context = SameContext(a.Context, b.Context) ? a.Context : null,
                    Tracks = a.Tracks || b.Tracks,
                    TracksNot = a.TracksNot || b.TracksNot,
                    IdentityResolution = a.IdentityResolution || b.IdentityResolution,
                    IgnoreFilters = a.IgnoreFilters || b.IgnoreFilters,
                    Includes = a.Includes || b.Includes,
                };

            private static bool SameContext(IOperation a, IOperation b) =>
                a != null && b != null && SymbolEqualityComparer.Default.Equals(ContextSymbol(a), ContextSymbol(b));
        }

        /// <summary>The origins of locals and methods of a compilation: each is asked for at every use.</summary>
        private static readonly ConditionalWeakTable<Compilation, System.Collections.Concurrent.ConcurrentDictionary<ISymbol, StrongBox<QueryOrigin>>> Origins = new();

        /// <summary>The origin of a query kept in a local or returned by a method of the program; null for any other expression, and where the values agree on no table.</summary>
        private static QueryOrigin KeptQuery(IOperation op)
        {
            op = Unconverted(op);
            ISymbol kept = op switch
            {
                ILocalReferenceOperation l when IsQueryHandle(l.Type) => l.Local,
                IInvocationOperation c when NavigationQuery(c) != null => c.TargetMethod,
                IInvocationOperation c when IsQueryHandle(c.Type) && ReturnsQuery(c) => c.TargetMethod,
                _ => null,
            };
            if (kept == null || KernelTypes.Ef == null)
            {
                return null;
            }
            // (one given queries, or another object's: of this call)
            if (kept is IMethodSymbol m && (NavigationQuery(op) != null || m.Parameters.Any(p => IsQueryHandle(p.Type)) || op is IInvocationOperation { Instance: not (null or IInstanceReferenceOperation) }))
            {
                return OriginOf(op, new Dictionary<ISymbol, QueryOrigin>(SymbolEqualityComparer.Default), new Dictionary<IParameterSymbol, IOperation>(SymbolEqualityComparer.Default)) is { Entity: not null } given ? given : null;
            }
            var origins = Origins.GetValue(KernelTypes.Compilation, _ => new(SymbolEqualityComparer.Default));
            if (!origins.TryGetValue(kept, out var known))
            {
                known = new StrongBox<QueryOrigin>(OriginOf(op, new Dictionary<ISymbol, QueryOrigin>(SymbolEqualityComparer.Default), new Dictionary<IParameterSymbol, IOperation>(SymbolEqualityComparer.Default)));
                origins[kept] = known;
            }
            return known.Value is { Entity: not null } o ? o : null;
        }

        /// <summary>Query() of an entry's navigation (Collection, Reference): the context of the entry and the entity the navigation leads to; null for any other.</summary>
        private static (IOperation context, EfModel.Entity entity)? NavigationQuery(IOperation op)
        {
            if (op is not IInvocationOperation { TargetMethod.Name: "Query", Arguments.Length: 0, Instance: { } nav } q || !IsEfMethod(q.TargetMethod) ||
                ElementOf(q.Type) is not { } row || KernelTypes.Ef.EntityOf(row) is not { } e ||
                Unconverted(nav) is not IInvocationOperation { TargetMethod.Name: "Collection" or "Reference", Instance: { } entry })
            {
                return null;
            }
            // (an entry kept in a local nothing assigns after: its value)
            var of = Unconverted(entry);
            of = of is ILocalReferenceOperation l && Initializer(l) is IOperation made ? Unconverted(made) : of;
            return of is IInvocationOperation { TargetMethod.Name: "Entry", Instance: { } context } && KernelTypes.Ef.IsContextType(context.Type) ? (context, e) : null;
        }

        /// <summary>A method of the program whose body is the one that runs, and whose value is a query it returns.</summary>
        private static bool ReturnsQuery(IInvocationOperation call) =>
            call.TargetMethod is { MethodKind: MethodKind.Ordinary, IsAbstract: false, IsExtern: false, IsAsync: false, DeclaringSyntaxReferences.Length: 1 } m &&
            (!(m.IsVirtual || m.IsOverride) || m.IsSealed || m.ContainingType.IsSealed) && m.Parameters.All(p => p.RefKind == RefKind.None) &&
            m.DeclaringSyntaxReferences[0].GetSyntax() is MethodDeclarationSyntax;

        /// <summary>The origin of a query: the join of its values' (<paramref name="seen"/>, the locals and methods being read, a local's as known so far; <paramref name="given"/>, what the calls read give).</summary>
        private static QueryOrigin OriginOf(IOperation op, Dictionary<ISymbol, QueryOrigin> seen, Dictionary<IParameterSymbol, IOperation> given)
        {
            op = Unconverted(op);
            switch (op)
            {
                case IPropertyReferenceOperation { Instance: { } instance } pr when DbSetEntity(pr.Type) is EfModel.Entity e && KernelTypes.Ef.IsContextType(instance.Type):
                    return new QueryOrigin(e) { Context = SteadyContext(instance) };
                case IInvocationOperation { TargetMethod.Name: "Set", Arguments.Length: 0, Instance: { } instance } set when DbSetEntity(set.Type) is EfModel.Entity e && KernelTypes.Ef.IsContextType(instance.Type):
                    return new QueryOrigin(e) { Context = SteadyContext(instance) };
                // (the rows of a navigation of an entry, Entry(o).Collection(...).Query(): tracked, as a set's are)
                case IInvocationOperation q when NavigationQuery(q) is var (of, navigated):
                    return new QueryOrigin(navigated) { Context = SteadyContext(of) };
                // (none: checked not null where it is read, CSV1013)
                case { ConstantValue: { HasValue: true, Value: null } }:
                    return QueryOrigin.None;
                case IConditionalOperation { WhenFalse: { } other } either:
                    return QueryOrigin.Join(OriginOf(either.WhenTrue, seen, given), OriginOf(other, seen, given));
                case ISwitchExpressionOperation arms:
                    return arms.Arms.Where(a => Unconverted(a.Value) is not IThrowOperation).Aggregate(QueryOrigin.None, (o, a) => QueryOrigin.Join(o, OriginOf(a.Value, seen, given)));
                case IParameterReferenceOperation p when given.TryGetValue(p.Parameter.OriginalDefinition, out var argument) && NeverWrittenIn(p.Parameter.ContainingSymbol.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax(), p.Parameter):
                    return OriginOf(argument, seen, given);
                case ILocalReferenceOperation l:
                {
                    if (seen.TryGetValue(l.Local, out var soFar))
                    {
                        return soFar;
                    }
                    if (ValuesOf(l.Local) is not { } values)
                    {
                        return null;
                    }
                    // (the least origin its values agree with, one made of itself (q = q.Where(...)) of what is known so
                    // far: each round only adds to it, and there are few origins)
                    var origin = QueryOrigin.None;
                    while (true)
                    {
                        seen[l.Local] = origin;
                        var next = values.Aggregate(origin, (o, v) => QueryOrigin.Join(o, OriginOf(v, seen, given)));
                        if (next == null || next == origin)
                        {
                            seen.Remove(l.Local);
                            return next;
                        }
                        origin = next;
                    }
                }
                case IInvocationOperation c when IsQueryableMethod(c.TargetMethod) || IsEfMethod(c.TargetMethod):
                    return Through(c, seen, given);
                case IInvocationOperation c when IsQueryHandle(c.Type) && ReturnsQuery(c):
                {
                    // (one that calls itself: its values are read already, but not of other arguments)
                    if (!seen.TryAdd(c.TargetMethod, null))
                    {
                        return null;
                    }
                    foreach (var a in c.Arguments.Where(a => IsQueryHandle(a.Parameter.Type)))
                    {
                        given[a.Parameter.OriginalDefinition] = a.Value;
                    }
                    var decl = c.TargetMethod.DeclaringSyntaxReferences[0].GetSyntax();
                    var origin = KernelTypes.Compilation.ModelOf(decl.SyntaxTree).GetOperation(decl) is IMethodBodyOperation body
                        ? Returned(body.BlockBody ?? body.ExpressionBody).Aggregate(QueryOrigin.None, (o, v) => QueryOrigin.Join(o, OriginOf(v, seen, given)))
                        : null;
                    seen.Remove(c.TargetMethod);
                    // (another object's: its own context)
                    return origin?.Context != null && c.Instance is not IInstanceReferenceOperation ? origin with { Context = null } : origin;
                }
                default:
                    return null;
            }
        }

        /// <summary>An operator that gives rows of its source's table, or of the table a one-to-many navigation of its rows leads to.</summary>
        private static QueryOrigin Through(IInvocationOperation c, Dictionary<ISymbol, QueryOrigin> seen, Dictionary<IParameterSymbol, IOperation> given)
        {
            var args = c.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            if (args.Count == 0 || OriginOf(args[0].Value, seen, given) is not QueryOrigin o)
            {
                return null;
            }
            switch (c.TargetMethod.Name)
            {
                case "Where" or "OrderBy" or "OrderByDescending" or "ThenBy" or "ThenByDescending" or "Skip" or "Take" or "AsQueryable" or "IgnoreAutoIncludes" or "AsSplitQuery" or "AsSingleQuery" or "TagWith" or "TagWithCallSite":
                    return o;
                case "AsNoTracking":
                    return ReferenceEquals(o, QueryOrigin.None) ? o : o with { Tracks = false, TracksNot = true };
                case "AsNoTrackingWithIdentityResolution":
                    return ReferenceEquals(o, QueryOrigin.None) ? o : o with { Tracks = false, TracksNot = true, IdentityResolution = true };
                case "AsTracking" when args.Count == 1:
                    return ReferenceEquals(o, QueryOrigin.None) ? o : o with { Tracks = true, TracksNot = false };
                case "IgnoreQueryFilters" when args.Count == 1:
                    return ReferenceEquals(o, QueryOrigin.None) ? o : o with { IgnoreFilters = true };
                // (one navigation; a path may be one a query without tracking refuses, which is checked where it is read: not here)
                case "Include":
                    return ReferenceEquals(o, QueryOrigin.None) ? o : o with { Includes = true };
                case "SelectMany" when args.Count == 2 && Unconverted(args[1].Value) is IAnonymousFunctionOperation { Body.Operations: [IReturnOperation { ReturnedValue: { } value }] } fn &&
                                       Unconverted(value) is IPropertyReferenceOperation { Instance: IParameterReferenceOperation of } nav && SymbolEqualityComparer.Default.Equals(of.Parameter, fn.Symbol.Parameters[0]) &&
                                       o.Entity != null && o.Entity.OneToMany.Contains(nav.Property.OriginalDefinition) &&
                                       KernelTypes.Ef.EntityOf(EfModel.NavigationTarget(nav.Property.Type, out _)) is EfModel.Entity held:
                    return new QueryOrigin(held)
                    {
                        Context = o.Context,
                        Tracks = o.Tracks,
                        TracksNot = o.TracksNot,
                        IdentityResolution = o.IdentityResolution,
                        IgnoreFilters = o.IgnoreFilters,
                    };
                default:
                    return null;
            }
        }

        /// <summary>Every value a local is given, where each is written as one: its declaration's and its assignments'. Null where something else writes it.</summary>
        private static List<IOperation> ValuesOf(ILocalSymbol local)
        {
            if (local.IsRef || local.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is not VariableDeclaratorSyntax declarator ||
                declarator.Parent?.Parent is not (LocalDeclarationStatementSyntax or UsingStatementSyntax) ||
                local.ContainingSymbol?.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is not SyntaxNode owner)
            {
                return null;
            }
            var model = KernelTypes.Compilation.ModelOf(declarator.SyntaxTree);
            var values = new List<IOperation>();
            if (declarator.Initializer is { } initializer)
            {
                values.Add(Written(initializer.Value));
            }
            foreach (var id in owner.DescendantNodes().OfType<IdentifierNameSyntax>())
            {
                if (id.Identifier.Text != local.Name || !SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(id).Symbol, local) || !Writes.At(id, model))
                {
                    continue;
                }
                if (id.Parent is not AssignmentExpressionSyntax { RawKind: (int)SyntaxKind.SimpleAssignmentExpression } assigned || assigned.Left != id || assigned.Right is RefExpressionSyntax)
                {
                    return null;
                }
                values.Add(Written(assigned.Right));
            }
            return values.Contains(null) ? null : values;

            // (x! and (x) have no operation of their own: x's)
            IOperation Written(ExpressionSyntax value)
            {
                while (value is PostfixUnaryExpressionSyntax { RawKind: (int)SyntaxKind.SuppressNullableWarningExpression } or ParenthesizedExpressionSyntax)
                {
                    value = value is PostfixUnaryExpressionSyntax sure ? sure.Operand : ((ParenthesizedExpressionSyntax)value).Expression;
                }
                return model.GetOperation(value);
            }
        }

        /// <summary>What a body returns, its lambdas' and local functions' aside.</summary>
        private static IEnumerable<IOperation> Returned(IOperation body)
        {
            foreach (var child in body.ChildOperations)
            {
                if (child is IAnonymousFunctionOperation or ILocalFunctionOperation)
                {
                    continue;
                }
                if (child is IReturnOperation { ReturnedValue: { } value })
                {
                    yield return value;
                }
                foreach (var inner in Returned(child))
                {
                    yield return inner;
                }
            }
        }

        private static ISymbol ContextSymbol(IOperation context) => Unconverted(context) switch
        {
            IFieldReferenceOperation { Field: { IsReadOnly: true, IsStatic: false } f, Instance: IInstanceReferenceOperation } => f,
            // (a primary constructor's parameter: a field of the object's)
            IParameterReferenceOperation { Parameter: { ContainingSymbol: IMethodSymbol { MethodKind: MethodKind.Constructor } } p } => p,
            _ => null,
        };

        /// <summary>A context that is one whenever it is read, in this method or one of the same object that it calls: what the object holds it in, never written; else null.</summary>
        private static IOperation SteadyContext(IOperation context) =>
            ContextSymbol(context) is ISymbol s && (s is IFieldSymbol || NeverWrittenIn(s.ContainingSymbol.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax(), s)) ? context : null;

        /// <summary>The table of a query kept as a value, some rows of which it gives; null for any other.</summary>
        private DbTable KeptTable(IOperation op)
        {
            if (KeptQuery(op) is not QueryOrigin o)
            {
                return null;
            }
            return new DbTable
            {
                Context = o.Context != null ? ContextValue(o.Context) : null,
                Entity = o.Entity,
                NoTracking = !o.Tracks,
                TracksMaybe = o.Tracks && o.TracksNot,
                IdentityResolution = o.IdentityResolution,
                IgnoreFilters = o.IgnoreFilters,
                UnknownInclude = o.Includes,
                Kept = Unconverted(op),
                At = op.Syntax,
            };
        }

        /// <summary>
        /// The rows of a query kept as a value: some of its table's. The value is evaluated here where it is read (a local's
        /// not null, a method called), as C# does before the query runs.
        /// </summary>
        private LSeq ReadKept(DbTable t)
        {
            // (a call the flow graph captured has run already, where it stands)
            bool ran = _captured.Values.Any(v => ReferenceEquals(Unconverted(v), t.Kept));
            if (!ran && (_tableReads == null || !_tableReads.ContainsKey(t.Key)))
            {
                var (reads, inDatabase, known, result) = (_tableReads, _inDatabase, _known, _dbResult);
                (_tableReads, _inDatabase, _known, _dbResult) = (null, 0, null, null);
                try
                {
                    var value = Expr(t.Kept);
                    Emit(KCheck.Of(NotNull(value), "CSV1013", t.Kept.Syntax, $"'{t.Kept.Syntax}' might be null: LINQ would throw ArgumentNullException"));
                }
                finally
                {
                    (_tableReads, _inDatabase, _known, _dbResult) = (reads, inDatabase, known, result);
                }
            }
            var rows = ReadTable(t);
            var keep = LinqMapTerm("bool", "int");
            var i = Atom();
            return FilterAt(rows, KAbs.Of(i, Sel(keep, i)), t.Kept.Syntax);
        }

        /// <summary>
        /// A query as a value: its source evaluated (one kept as a value or given: not null), what the database refuses in
        /// its operators checked (it may be read where its operators are not known: <see cref="ReadKept"/>), and an
        /// object, not null. Null for what isn't one.
        /// </summary>
        private KExpr QueryValue(IOperation e)
        {
            if (KernelTypes.Ef == null || !IsQueryHandle(e.Type) || !InSubset(e.Type) || !MadeQuery(e))
            {
                return null;
            }
            MakeQuery(e);
            var q = Declare("t$" + _temps++, e.Type);
            Emit(KHavoc.Of(q));
            Emit(KAssume.Of(NotNull(new KVar(q)), Why.Library));
            return new KVar(q);
        }

        /// <summary>The operators a query is made with, the first last, and what they are applied to.</summary>
        private static (List<IInvocationOperation> stages, IOperation source) Stages(IOperation e)
        {
            var stages = new List<IInvocationOperation>();
            var source = Unconverted(e);
            while (source is IInvocationOperation c && (IsQueryableMethod(c.TargetMethod) || IsEfMethod(c.TargetMethod)) && c.Arguments.Length > 0 && IsQueryHandle(c.Type))
            {
                stages.Add(c);
                source = Unconverted(c.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value);
            }
            return (stages, source);
        }

        /// <summary>Is it a query made of a context's set, or of one kept as a value or given, by operators that run nothing else?</summary>
        private static bool MadeQuery(IOperation e)
        {
            if (QueryChain(e))
            {
                return true;
            }
            var (stages, source) = Stages(e);
            return stages.Count > 0 && IsQueryHandle(source.Type) &&
                   (QueryChain(source) || source is ILocalReferenceOperation or IParameterReferenceOperation or IFlowCaptureReferenceOperation || KeptQuery(source) != null) &&
                   stages.SelectMany(s => s.Arguments.Where(a => a.Parameter.Ordinal > 0)).All(a =>
                       a.Value.ConstantValue.HasValue || Unconverted(a.Value) is var value &&
                       (value is IAnonymousFunctionOperation or IFlowAnonymousFunctionOperation or IDelegateCreationOperation or IParameterReferenceOperation or ILocalReferenceOperation ||
                        IsQueryHandle(value.Type) && (KeptQuery(value) != null || MadeQuery(value))));
        }

        private void MakeQuery(IOperation e)
        {
            var (stages, source) = Stages(e);
            if (stages.Count > 0 && !QueryChain(source))
            {
                var value = Expr(source);
                Emit(KCheck.Of(NotNull(value), "CSV1013", source.Syntax, $"'{source.Syntax}' might be null: LINQ would throw ArgumentNullException"));
            }
            stages.Reverse();
            foreach (var stage in stages)
            {
                foreach (var a in stage.Arguments.Where(a => a.Parameter.Ordinal > 0 && IsQueryHandle(Unconverted(a.Value).Type)))
                {
                    var inner = Expr(Unconverted(a.Value));
                    Emit(KCheck.Of(NotNull(inner), "CSV1013", a.Value.Syntax, $"'{a.Value.Syntax}' might be null: LINQ would throw ArgumentNullException"));
                }
                if (DatabaseRoot(stage, out _) == null)
                {
                    continue;
                }
                TranslationChecks(stage);
                // (how many rows match when it runs isn't known here: by a key, or by columns at most one row has)
                if (stage.TargetMethod.Name is "Skip" or "Take" && _lazyValue != e && RelOf(stage.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value) is not ({ Ordered: true } or { AtMostOne: true }))
                {
                    Emit(KCheck.Of(KLit.False, "CSV1031", stage.Syntax, notAssumedAfter: true,
                        message: $"'{stage.Syntax}' keeps rows by their place in an order the database doesn't fix: order the query by a key (OrderBy, or ThenBy, ending in the key or a unique index)"));
                }
            }
        }

        /// <summary>A query being given to a local it is read through (<see cref="LazyQuery"/>): its order is checked there.</summary>
        private IOperation _lazyValue;
    }
}
