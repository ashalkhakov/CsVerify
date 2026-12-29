using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Entity Framework Core's queries (StaticChecks.EntityFramework, its model
    /// EfModel): a query on a context's DbSet is LINQ over the table as it is when the query runs, a sequence in no order
    /// the database promises, whose rows are not null, have distinct keys (and distinct values of each unique index),
    /// and pass the entity's query filters unless the query ignores them. Queryable's operators and EF's ...Async forms
    /// (awaited where they're called) are LINQ to Objects' (Lowering.Linq), over that sequence.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>A table as a query reads it: its context, its entity, and how (EF's calls on it).</summary>
        private sealed class DbTable
        {
            public KExpr Context;
            public EfModel.Entity Entity;
            public bool NoTracking, IdentityResolution, IgnoreFilters, UnknownInclude, IgnoreAutoIncludes;
            public SyntaxNode At;
            /// <summary>The query kept as a value that this is some rows of the table of (Lowering.QueryValues); else null.</summary>
            public IOperation Kept;
            /// <summary>Tracked on some paths and not on others.</summary>
            public bool TracksMaybe;
            /// <summary>What Include and ThenInclude load: each path's navigations, in order; the first ones, Include's.</summary>
            public List<List<IPropertySymbol>> IncludePaths = new List<List<IPropertySymbol>>();
            public HashSet<IPropertySymbol> Includes = new HashSet<IPropertySymbol>(SymbolEqualityComparer.Default);
            /// <summary>The types on the last path, to find a navigation that goes back by its inverse (CSV1032 without tracking).</summary>
            public List<ITypeSymbol> IncludePath = new List<ITypeSymbol>();
            public SyntaxNode Cycle;

            public bool AddInclude(IPropertySymbol include) => Includes.Add(include);

            public void AddIncludePath(List<IPropertySymbol> includePath) => IncludePaths.Add(includePath);

            public void AddToIncludePath(ITypeSymbol toIncludePath) => IncludePath.Add(toIncludePath);

            public void ClearIncludePath() => IncludePath.Clear();
            public string Key => $"{(Context as KVar)?.Name}/{Entity.Type.ToDisplayString()}/{NoTracking}/{IdentityResolution}/{IgnoreFilters}/{UnknownInclude}/{Kept?.Syntax.SpanStart}/" +
                                 string.Join(";", IncludePaths.Select(p => string.Join(".", p.Select(n => n.Name))));
        }

        private static bool IsEfMethod(IMethodSymbol m) =>
            m?.ContainingNamespace?.ToDisplayString() is string ns && (ns == "Microsoft.EntityFrameworkCore" || ns.StartsWith("Microsoft.EntityFrameworkCore."));

        private static bool IsQueryableMethod(IMethodSymbol m) => m?.ContainingType?.ToDisplayString() == "System.Linq.Queryable";

        /// <summary>An EF ...Async query operator (ToListAsync, FirstOrDefaultAsync, CountAsync...): the LINQ operator's name it is.</summary>
        private static string EfAsyncTwin(IMethodSymbol m) =>
            m != null && IsEfMethod(m) && m.Name.EndsWith("Async") && (m.ReducedFrom ?? m).ContainingType?.Name == "EntityFrameworkQueryableExtensions"
                ? m.Name.Substring(0, m.Name.Length - "Async".Length) : null;

        /// <summary>DbSet&lt;T&gt; of an entity type: its entity.</summary>
        private static EfModel.Entity DbSetEntity(ITypeSymbol t) =>
            KernelTypes.Ef != null && t is INamedTypeSymbol n && n.Name == "DbSet" && n.TypeArguments.Length == 1 &&
            n.ContainingNamespace?.ToDisplayString() == "Microsoft.EntityFrameworkCore" ? KernelTypes.Ef.EntityOf(n.TypeArguments[0]) : null;

        /// <summary>
        /// The table a query's source is, as it reads it: a context's DbSet property, ctx.Set&lt;T&gt;(), and EF's calls that
        /// don't change which rows it gives (AsNoTracking, IgnoreQueryFilters, Include...). Null for anything else.
        /// </summary>
        private DbTable TableOf(IOperation op)
        {
            if (KernelTypes.Ef == null || op == null)
            {
                return null;
            }
            op = Unconverted(op);
            while (op is IFlowCaptureReferenceOperation r && _captured.TryGetValue(r.Id, out var v) ||
                   HelperSource(op) != null)
            {
                op = Unconverted(op is IFlowCaptureReferenceOperation fc ? _captured[fc.Id] : HelperSource(op));
            }
            switch (op)
            {
                case IPropertyReferenceOperation pr when pr.Instance != null && DbSetEntity(pr.Type) is EfModel.Entity e && KernelTypes.Ef.IsContextType(pr.Instance.Type):
                    return new DbTable
                    {
                        Context = ContextValue(pr.Instance),
                        Entity = e,
                        At = pr.Syntax,
                    };
                case IInvocationOperation set when set.TargetMethod.Name == "Set" && set.Arguments.Length == 0 && set.Instance != null &&
                                                   KernelTypes.Ef.IsContextType(set.Instance.Type) && DbSetEntity(set.Type) is EfModel.Entity se:
                    return new DbTable
                    {
                        Context = ContextValue(set.Instance),
                        Entity = se,
                        At = set.Syntax,
                    };
                case IInvocationOperation ef when IsEfMethod(ef.TargetMethod) && ef.Arguments.Length >= 1:
                {
                    var src = TableOf(ef.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value);
                    if (src == null)
                    {
                        return null;
                    }
                    return ModifiedTable(ef, src);
                }
                default: return KeptTable(op);
            }
        }

        /// <summary>The table a query reads, below its operators (Where, OrderBy and the rest); null where it has none.</summary>
        private DbTable TableBelow(IOperation op)
        {
            for (int depth = 0; depth < 64 && op != null; depth++)
            {
                if (TableOf(op) is DbTable t)
                {
                    return t;
                }
                op = Unconverted(op);
                while (op is IFlowCaptureReferenceOperation r && _captured.TryGetValue(r.Id, out var v))
                {
                    op = Unconverted(v);
                }
                if (!(op is IInvocationOperation c && (IsQueryableMethod(c.TargetMethod) || IsEfMethod(c.TargetMethod)) && c.Arguments.Length > 0))
                {
                    return null;
                }
                op = c.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value;
            }
            return null;
        }

        /// <summary>
        /// SelectMany(x => x.Nav) of a database query, Nav a one-to-many navigation of the rows' entity: the table of the
        /// entity it holds, read as the query's own table is (the same context, tracked or not, its filters applied or
        /// not). Each of its rows belongs to one row of the outer table at most. Null for any other call.
        /// </summary>
        private DbTable NavigatedTable(IInvocationOperation q)
        {
            if (KernelTypes.Ef == null || q.TargetMethod.Name != "SelectMany")
            {
                return null;
            }
            var args = q.Arguments.OrderBy(a => a.Parameter.Ordinal).Where(a => !IsToken(a.Parameter.Type)).ToList();
            if (args.Count != 2 || !(PureLambda(args[1].Value) is var (body, p1, _)) || p1 == null ||
                !(Unconverted(body) is IPropertyReferenceOperation { Instance: IParameterReferenceOperation of } nav) || !SymbolEqualityComparer.Default.Equals(of.Parameter, p1) ||
                !(KernelTypes.Ef.EntityOf(p1.Type) is EfModel.Entity outer) || !outer.OneToMany.Contains(nav.Property.OriginalDefinition) ||
                !(KernelTypes.Ef.EntityOf(EfModel.NavigationTarget(nav.Property.Type, out _)) is EfModel.Entity held) || !(TableBelow(args[0].Value) is DbTable root))
            {
                return null;
            }
            return new DbTable
            {
                Context = root.Context,
                Entity = held,
                NoTracking = root.NoTracking,
                TracksMaybe = root.TracksMaybe,
                IdentityResolution = root.IdentityResolution,
                IgnoreFilters = root.IgnoreFilters,
                At = q.Syntax,
            };
        }

        /// <summary>
        /// What an EF operator that doesn't change which rows a query gives (AsNoTracking, IgnoreQueryFilters, Include...)
        /// makes of the table it reads; null for another.
        /// </summary>
        private DbTable ModifiedTable(IInvocationOperation ef, DbTable src)
        {
            switch (ef.TargetMethod.Name)
            {
                case "AsNoTracking":
                    src.NoTracking = true;
                    src.TracksMaybe = false;
                    return src;
                case "AsNoTrackingWithIdentityResolution":
                    src.NoTracking = true;
                    src.TracksMaybe = false;
                    src.IdentityResolution = true;
                    return src;
                case "AsTracking" when ef.Arguments.Length == 1:
                    src.NoTracking = false;
                    src.TracksMaybe = false;
                    return src;
                case "IgnoreQueryFilters":
                    src.IgnoreFilters = true;
                    return src;
                case "IgnoreAutoIncludes":
                    src.IgnoreAutoIncludes = true;
                    return src;
                case "AsSplitQuery": case "AsSingleQuery": case "TagWith": case "TagWithCallSite": return src;
                case "Include": case "ThenInclude":
                {
                    // (a navigation of the lambda's parameter; by name, or another lambda: what it loads isn't known)
                    var lambda = ef.Arguments.FirstOrDefault(a => a.Parameter.Ordinal == 1)?.Value;
                    var nav = lambda != null && PureLambda(lambda) is var (body, p1, _) && Unconverted(body) is IPropertyReferenceOperation { Instance: IParameterReferenceOperation pr } np &&
                              SymbolEqualityComparer.Default.Equals(pr.Parameter, p1) ? (IPropertySymbol)np.Property.OriginalDefinition : null;
                    if (nav == null)
                    {
                        src.UnknownInclude = true;
                        // (a filtered one, of a collection: EF makes it, IncludedAreMade)
                        if (ef.TargetMethod.Name == "Include" && lambda != null && LambdaOf(Unconverted(lambda)) is { Symbol.Parameters: [var of] } filtered &&
                            filtered.Descendants().OfType<IPropertyReferenceOperation>().FirstOrDefault(p => p.Instance is IParameterReferenceOperation r && SymbolEqualityComparer.Default.Equals(r.Parameter, of)) is { } among)
                        {
                            src.AddInclude((IPropertySymbol)among.Property.OriginalDefinition);
                        }
                        return src;
                    }
                    if (ef.TargetMethod.Name == "Include")
                    {
                        src.AddIncludePath(new List<IPropertySymbol> { nav });
                        src.AddInclude(nav);
                        src.IncludePath = new List<ITypeSymbol> { src.Entity.Type.OriginalDefinition };
                    }
                    else if (src.IncludePaths.Count > 0)
                    {
                        src.IncludePaths[src.IncludePaths.Count - 1].Add(nav);
                    }
                    else
                    {
                        src.UnknownInclude = true;
                        return src;
                    }
                    var to = EfModel.NavigationTarget(nav.Type, out _)?.OriginalDefinition;
                    if (to == null)
                    {
                        src.ClearIncludePath();
                        return src;
                    }
                    // (a cycle, which a query without tracking refuses: a navigation followed by its inverse, back to the type it
                    // left; where the model doesn't say the two aren't each other's, it may be one, #129)
                    var path = src.IncludePaths[src.IncludePaths.Count - 1];
                    if (path.Count >= 2 && src.IncludePath.Count >= 2 && SymbolEqualityComparer.Default.Equals(to, src.IncludePath[src.IncludePath.Count - 2]))
                    {
                        var prev = path[path.Count - 2];
                        bool other = KernelTypes.Ef.KnownInverse(prev, out var prevInverse) && !SymbolEqualityComparer.Default.Equals(prevInverse, nav) ||
                                     KernelTypes.Ef.KnownInverse(nav, out var navInverse) && !SymbolEqualityComparer.Default.Equals(navInverse, prev);
                        if (!other)
                        {
                            src.Cycle ??= ef.Syntax;
                        }
                    }
                    src.AddToIncludePath(to);
                    return src;
                }
                default: return null;
            }
        }

        /// <summary>A context a query reads through: its value, not null (CSV1013).</summary>
        private KExpr ContextValue(IOperation instance)
        {
            var c = Spec(Unconverted(instance), null);
            return c;
        }

        /// <summary>The tables read in the query being lowered: one reading of each per run, as a definition may read its source twice.</summary>
        private Dictionary<string, LSeq> _tableReads;

        /// <summary>
        /// The table as the query sees it: n rows, a map of them, each not null, a different object at each index, no
        /// two with the same key or the same value of a unique index, each passing the query filters unless ignored.
        /// </summary>
        private LSeq ReadTable(DbTable t)
        {
            _tableReads ??= new Dictionary<string, LSeq>();
            t.UnknownInclude |= !t.IgnoreAutoIncludes && t.Entity.AutoIncluded.Count > 0 || !t.IncludePaths.All(path => ReadsPath(t, path));
            var read = t.Key;
            if (_tableReads.TryGetValue(read, out var known))
            {
                return known;
            }
            if (t.TracksMaybe && (_dbResult == null || MayGive(_dbResult, t.Entity.Type)))
            {
                throw new NotTranslated("a query tracked on some paths and not on others: " + (t.Kept ?? (object)t.At));
            }
            // (of a query kept as a value, maybe not known which: some context, any there is)
            if (t.Context == null)
            {
                var some = "t$" + _temps++;
                _p.AddLocal(KLocal.Of(some, "Ref"));
                Emit(KHavoc.Of(some));
                Emit(KAssume.Of(NotNull(new KVar(some)), Why.Library));
                t.Context = new KVar(some);
            }
            // (the context is read here, once: held in a field, it is code, which no map of what the query tracks may hold)
            t.Context = RefOnce(t.Context);
            var e = t.Entity;
            var at = t.At;
            // (a path that goes back by a navigation's inverse: a query without tracking refuses it, CSV1032)
            if (t.Cycle != null && t.NoTracking && !t.IdentityResolution)
            {
                Emit(KCheck.Of(
                    KLit.False,
                    "CSV1032",
                    t.Cycle,
                    notAssumedAfter: true,
                    message: $"'{t.Cycle}' makes an Include path that follows a navigation back by its inverse, which a query without tracking refuses " +
                                           "(EF throws when it runs): track the query, or use AsNoTrackingWithIdentityResolution"));
            }
            // (its rows tracked from here on, and what its paths load: linked to what the context tracked before)
            if (!t.NoTracking && (_dbResult == null || MayGive(_dbResult, e.Type)))
            {
                NavigationsMayLink(t.Context, t.IncludePaths.SelectMany(x => x).Select(nav => KernelTypes.Ef.EntityOf(EfModel.NavigationTarget(nav.Type, out _))).Where(x => x != null).Append(e).Distinct(), at);
            }
            var rows = new KVar(LinqMap("[int]Ref"));
            var n = Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Int32));
            Emit(KHavoc.Of(n));
            var len = new KVar(n);
            // (some rows, none null: tracked or not)
            ShapeFact(Le(KLit.Zero, len), at);
            var i2 = Atom();
            ShapeFact(Over(KLit.Zero, len, i2, NotNull(Sel(rows, i2))), at);
            // no two rows share a key, or a unique index's value: the index of a row is a function of its key's values (said
            // of each two rows, the solver would ask it of every two)
            foreach (var key in e.Identifying.Where(k => k.All(IsField)))
            {
                foreach (var p in key)
                {
                    _p.AddField(p.OriginalDefinition);
                }
                var i = Atom();
                if (key.All(p => !IsString(p.Type) || !KernelTypes.Ef.ExactStrings))
                {
                    var of = new KVar(LinqMap(string.Concat(key.Select(p => "[" + (IsString(p.Type) ? "int" : TypeOf(p.Type)) + "]")) + "int"));
                    var values = key.Select(p => Column(p, Sel(rows, i)) is var v && IsString(p.Type) ? new KOp("$ckey", v) : v);
                    LinqFact(Over(KLit.Zero, len, i, Eq(values.Aggregate((KExpr)of, (map, v) => Sel(map, v)), i), trigger: new KExpr[] { Sel(rows, i) }), at);
                    continue;
                }
                var j = Atom();
                LinqFact(Over(KLit.Zero, len, i, Over(KLit.Zero, len, j, OrElse(Eq(i, j),
                    Not(AndAll(key.Select(p => SameColumn(p, Column(p, Sel(rows, i)), Column(p, Sel(rows, j))))))))), at);
            }
            // each passes the entity's query filters, unless the query ignores them
            if (!t.IgnoreFilters)
            {
                foreach (var filter in e.Filters)
                {
                    var i = Atom();
                    if (FilterOf(filter, Sel(rows, i)) is KExpr passes)
                    {
                        LinqFact(Over(KLit.Zero, len, i, passes), at);
                    }
                }
            }
            // (each an entity of the type; which objects are rows, and which row each is, the inverse of Row. The inverse
            // is stated of an object that is a row, at the question whether it is one: asked of any object, the row at
            // its index would be one more row, whose objects are asked the same, without end)
            var i4 = Atom();
            LinqFact(Over(KLit.Zero, len, i4, Isa(Sel(rows, i4), e)), at);
            var index = new KVar(LinqMap("[Ref]int"));
            var member = new KVar(LinqMap("[Ref]bool"));
            var i5 = Atom();
            LinqFact(Over(KLit.Zero, len, i5, AndAlso(Sel(member, Sel(rows, i5)), Eq(Sel(index, Sel(rows, i5)), i5))), at);
            var z = Atom();
            LinqFact(new KQuant(true, "Ref", null, Nameless.Close(Implies(Sel(member, z), AndAlso(Between(KLit.Zero, Sel(index, z), len), Eq(Sel(rows, Sel(index, z)), z))), z),
                new[] { Nameless.Close(Sel(member, z), z) }), at);
            var y = new KVar("y$");
            var isRow = Sel(member, y);
            // (a query that gives no entity of the type, Count, Any, a projection of columns: the database's values, no objects)
            if (_dbResult != null && !MayGive(_dbResult, e.Type))
            {
                var i = Atom();
                if (ColumnsValid(e, Sel(rows, i), new HashSet<ISymbol>(SymbolEqualityComparer.Default), at) is KExpr valid)
                {
                    LinqFact(Over(KLit.Zero, len, i, valid, trigger: new KExpr[] { Sel(rows, i) }), at);
                }
            }
            else if (t.NoTracking)
            {
                Materialized(t, rows, len, at, member);
                ReadRows(t.Context, e, isRow);
            }
            // (with tracking: what is known of the rows past their reading, only where the context tracked none of the type
            // before; and tracked from here on)
            else
            {
                var k = "ef$known" + _temps++;
                _p.AddLocal(KLocal.Of(k, "bool"));
                Emit(KHavoc.Of(k));
                var o = new KVar("o$");
                var none = KQuant.ForAll("o$", "Ref", Implies(Ne(State(t.Context, o), I(EfDetached)), Not(Isa(o, e))));
                var outer = _known;
                _known = null;
                LinqFact(Eq(new KVar(k), none), at);
                TrackedIncludes(t, rows, len, member, at, new KVar(k));
                _known = null;
                RowsThere(RowsMade(e, rows, len, member), at);
                // (a row the context didn't track is the database's, and holds its class's invariants; one it tracked is
                // the instance the program left)
                if (HasTrustedInvariant(e.Type))
                {
                    _known = outer;
                    var iv = Atom();
                    LinqFact(Over(KLit.Zero, len, iv, Implies(Eq(State(t.Context, Sel(rows, iv)), I(EfDetached)), TrustedInvariant(e.Type, Sel(rows, iv), at)), trigger: new KExpr[] { Sel(rows, iv) }), at);
                }
                _known = outer == null ? new KVar(k) : (KExpr)AndAlso(outer, new KVar(k));
                TrackedRows(t.Context, isRow);
            }
            var i6 = Atom();
            var seq = new LSeq
            {
                Length = len,
                Elem = KAbs.Of(i6, Sel(rows, i6)),
                Type = e.Type,
            };
            _tableReads[read] = seq;
            return seq;
        }

        /// <summary>
        /// Objects a read without tracking made, of one level, their entity: the rows (Rows at each index below Length,
        /// IsRow the objects that are rows); or, of each object of the level above (Parent), what a path's navigation loads: its value
        /// (Of, a term over the object; maybe null where MaybeNull), the elements of the list it is (Size over the list, El
        /// over it and an index), or the members of the set it is (Member over it and an object). ParentOf, IndexOf: the
        /// inverse maps, which object of the level above, which index of its list.
        /// </summary>
        private sealed class Made
        {
            public EfModel.Entity Entity;
            public Made Parent;
            public KVar Rows, IsRow;
            public KExpr Length;
            public KAbs Of;
            public bool MaybeNull;
            public KAbs Size, El;
            public KAbs Member;
            public KVar ParentOf, IndexOf;
        }

        private static Made RowsMade(EfModel.Entity entity, KVar rows, KExpr length, KVar isRow) => new Made
        {
            Entity = entity,
            Rows = rows,
            Length = length,
            IsRow = isRow,
        };

        /// <summary>forall (or exists) z: Ref :: body, z an atom in it.</summary>
        private static KQuant Objects(KVar z, KExpr body, bool forall = true) => new KQuant(forall, "Ref", null, Nameless.Close(body, z));

        /// <summary>body (a term over an object) of each object of the level (forall), or of some one (exists).</summary>
        private KExpr Each(Made m, KAbs body, bool forall)
        {
            if (m.Parent == null)
            {
                var i = Atom();
                return Over(KLit.Zero, m.Length, i, body.At(Sel(m.Rows, i)), forall);
            }
            var x = Atom();
            KExpr ofX;
            if (m.Of != null)
            {
                var o = m.Of.At(x);
                var b = body.At(o);
                ofX = !m.MaybeNull ? b : forall ? Implies(Ne(o, KLit.Null), b) : AndAlso(Ne(o, KLit.Null), b);
            }
            else if (m.El != null)
            {
                var j = Atom();
                ofX = Over(KLit.Zero, m.Size.At(x), j, body.At(m.El.At(x, j)), forall);
            }
            else
            {
                var z = Atom();
                var member = m.Member.At(x, z);
                ofX = Objects(z, forall ? Implies(member, body.At(z)) : AndAlso(member, body.At(z)), forall);
            }
            return Each(m.Parent, KAbs.Of(x, ofX), forall);
        }

        /// <summary>body (a term over x, an atom) of every object x of the level.</summary>
        private KExpr All(Made m, KVar x, KExpr body) => Each(m, KAbs.Of(x, body), forall: true);

        /// <summary>body (a term over x, an atom) of some object x of the level.</summary>
        private KExpr Any(Made m, KVar x, KExpr body) => Each(m, KAbs.Of(x, body), forall: false);

        /// <summary>An object is one of the level's: quantifier-free, by the inverse maps (which row, which of its list).</summary>
        private static KExpr Has(Made m, KExpr r)
        {
            if (m.Parent == null)
            {
                return Sel(m.IsRow, r);
            }
            var parent = Sel(m.ParentOf, r);
            var inParent = Has(m.Parent, parent);
            if (m.Of != null)
            {
                return AndAlso(AndAlso(Ne(r, KLit.Null), inParent), Eq(m.Of.At(parent), r));
            }
            if (m.El != null)
            {
                var index = Sel(m.IndexOf, r);
                return AndAlso(AndAlso(inParent, Between(KLit.Zero, index, m.Size.At(parent))), Eq(m.El.At(parent, index), r));
            }
            return AndAlso(inParent, m.Member.At(parent, r));
        }

        /// <summary>What one navigation of each object of a level holds (of, over the object; where not null): a level of its own, each with its parent known.</summary>
        private Made ChildOf(Made parent, KAbs of, bool maybeNull, EfModel.Entity entity, SyntaxNode at)
        {
            var parentOf = new KVar(LinqMap("[Ref]Ref"));
            var x = Atom();
            var o = of.At(x);
            var known = Eq(Sel(parentOf, o), x);
            LinqFact(All(parent, x, maybeNull ? Implies(Ne(o, KLit.Null), known) : known), at);
            return new Made
            {
                Entity = entity,
                Parent = parent,
                Of = of,
                MaybeNull = maybeNull,
                ParentOf = parentOf,
            };
        }

        /// <summary>The elements of a list each object of a level holds (size, over it; el, over it and an index): a level, each with its list's object and its index known.</summary>
        private Made ElementsOf(Made parent, KAbs size, KAbs el, EfModel.Entity entity, SyntaxNode at)
        {
            var parentOf = new KVar(LinqMap("[Ref]Ref"));
            var indexOf = new KVar(LinqMap("[Ref]int"));
            var x = Atom();
            var j = Atom();
            var element = el.At(x, j);
            var known = AndAlso(Eq(Sel(parentOf, element), x), Eq(Sel(indexOf, element), j));
            LinqFact(All(parent, x, Over(KLit.Zero, size.At(x), j, known)), at);
            return new Made
            {
                Entity = entity,
                Parent = parent,
                Size = size,
                El = el,
                ParentOf = parentOf,
                IndexOf = indexOf,
            };
        }

        /// <summary>The members of a set each object of a level holds (member, over it and an object): a level, each with its set's object known.</summary>
        private Made MembersOf(Made parent, KAbs member, EfModel.Entity entity, SyntaxNode at)
        {
            var parentOf = new KVar(LinqMap("[Ref]Ref"));
            var x = Atom();
            var z = Atom();
            LinqFact(All(parent, x, Objects(z, Implies(member.At(x, z), Eq(Sel(parentOf, z), x)))), at);
            return new Made
            {
                Entity = entity,
                Parent = parent,
                Member = member,
                ParentOf = parentOf,
            };
        }

        /// <summary>
        /// Rows read without tracking (StaticChecks.EntityFramework's Navigations): new
        /// objects, each a different one; a reference navigation not included null, a collection one as its initializer
        /// made it (a new empty List, or null), but where a path loads its type (EF may fix it up then); an included
        /// reference the row its foreign key names, an included List the rows whose foreign key is this row's key, each
        /// through its type's filters, and so on down each path (Loaded). With identity resolution, or an Include not read
        /// here, EF fixes up navigations from the other rows it loads: nothing is known of them.
        /// </summary>
        private void Materialized(DbTable t, KVar rows, KVar len, SyntaxNode at, KVar isRow)
        {
            var e = t.Entity;
            KExpr Zero = KLit.Zero;
            KExpr Null = KLit.Null;
            var i2 = Atom();
            LinqFact(Over(Zero, len, i2, Not(Sel("$Alloc", Sel(rows, i2)))), at);
            var top = RowsMade(e, rows, len, isRow);
            var made = new List<Made> { top };
            IncludedAreMade(t, top, at);
            var loadedTypes = new HashSet<ITypeSymbol>(t.IncludePaths.SelectMany(x => x).Select(nav => EfModel.NavigationTarget(nav.Type, out _)?.OriginalDefinition)
                .Where(x => x != null), SymbolEqualityComparer.Default);
            if (!t.IdentityResolution && !t.UnknownInclude)
            {
                foreach (var nav in e.References.Where(IsField))
                {
                    _p.AddField(nav.OriginalDefinition);
                    if (t.Includes.Contains(nav.OriginalDefinition) || loadedTypes.Contains(nav.Type.OriginalDefinition))
                    {
                        continue;
                    }
                    var x = Atom();
                    LinqFact(All(top, x, Eq(Column(nav, x), Null)), at);
                }
                foreach (var nav in e.Collections.Where(IsField))
                {
                    _p.AddField(nav.OriginalDefinition);
                    if (t.Includes.Contains(nav.OriginalDefinition) || loadedTypes.Contains(EfModel.NavigationTarget(nav.Type, out _)?.OriginalDefinition))
                    {
                        continue;
                    }
                    switch (EmptyListInitializer(nav))
                    {
                        case false:
                            var x2 = Atom();
                            LinqFact(All(top, x2, Eq(Column(nav, x2), Null)), at);
                            break;
                        case true when MadeAsList(nav) is INamedTypeSymbol list:
                        {
                            foreach (var m in ModelsOf(list))
                            {
                                _p.Models[m.Name] = m;
                            }
                            // a new list at each row, empty
                            var x3 = Atom();
                            LinqFact(All(top, x3, ListMade(Column(nav, x3))), at);
                            var x4 = Atom();
                            LinqFact(All(top, x4, Eq(Sel(SizeMap, Column(nav, x4)), Zero)), at);
                            var x = Atom();
                            made.Add(ChildOf(top, KAbs.Of(x, Column(nav, x)), false, null, at));
                            break;
                        }
                        case true when MadeAsSet(nav) is INamedTypeSymbol set:
                        {
                            // a new set at each row, empty
                            foreach (var m in ModelsOf(set))
                            {
                                _p.Models[m.Name] = m;
                            }
                            var members = ModelOf("Members", set).Name;
                            var x3 = Atom();
                            LinqFact(All(top, x3, ListMade(Column(nav, x3))), at);
                            var x4 = Atom();
                            LinqFact(All(top, x4, Eq(Sel(SizeMap, Column(nav, x4)), Zero)), at);
                            var x5 = Atom();
                            var z = Atom();
                            LinqFact(All(top, x5, Objects(z, Not(Sel(members, Column(nav, x5), Key(z, set.TypeArguments[0]))))), at);
                            var x = Atom();
                            made.Add(ChildOf(top, KAbs.Of(x, Column(nav, x)), false, null, at));
                            break;
                        }
                        case true:
                            throw new NotTranslated($"what a row's {nav.Name} is, read without tracking");
                        default:
                            // (an initializer not read here: nothing is known of it)
                            break;
                    }
                }
                Loaded(t, top, t.IncludePaths, made, at);
            }
            // (one included is the database's)
            foreach (var nav in e.References.Where(n => IsField(n) && t.Includes.Contains(n.OriginalDefinition) && _dbNamed?.Contains(n.OriginalDefinition) == true))
            {
                var x = Atom();
                LinqFact(All(top, x, Eq(Sel(NavigationMap(nav), x), Column(nav, x))), at);
            }
            // (allocated now: the rows, and what was made for them; no other object)
            var before = Allocate(made, null, at);
            // (no other code reaches them, if the method lets none out: an await leaves their columns as they were)
            if (_unshared != null)
            {
                Emit(KAssign.Of(_unshared, MapLambda("r$", "Ref", OrElse(Sel(_unshared, new KVar("r$")), IsNew(new KVar("r$"), before)))));
                // (the columns of the entities this method reaches, as UnsharedBefore keeps them)
                var reached = ReachedEntities();
                foreach (var p in KernelTypes.Ef.Entities.Where(x => reached.Contains(x.Type.OriginalDefinition)).SelectMany(x => EfModel.PropertiesOf(x.Type)).Where(IsField))
                {
                    _p.AddField(p.OriginalDefinition);
                }
            }
        }

        private KExpr IsNew(KExpr x, string before) => AndAlso(Sel("$Alloc", x), Not(Sel(before, x)));

        /// <summary>EF makes each collection a query includes, where the row's class doesn't: it isn't null.</summary>
        private void IncludedAreMade(DbTable t, Made rows, SyntaxNode at)
        {
            foreach (var nav in t.Entity.Collections.Where(c => t.Includes.Contains(c.OriginalDefinition) && IsField(c)))
            {
                _p.AddField(nav.OriginalDefinition);
                var x = Atom();
                LinqFact(All(rows, x, Ne(Column(nav, x), KLit.Null)), at);
            }
        }

        /// <summary>
        /// What a tracked query's Include loads: where the context tracked no entity of the
        /// rows' type before (<paramref name="known"/>), an included reference is null or the row its foreign key names;
        /// where it tracked none of the types the paths load either, what they load is the database's, as without
        /// tracking (Loaded), and tracked from here on, unchanged (of an entity of those types the context didn't track,
        /// whether it does now isn't known, so that a later query doesn't take it for untracked).
        /// </summary>
        private void TrackedIncludes(DbTable t, KVar rows, KVar len, KVar isRow, SyntaxNode at, KExpr known)
        {
            IncludedAreMade(t, RowsMade(t.Entity, rows, len, isRow), at);
            if (t.UnknownInclude || t.IncludePaths.Count == 0)
            {
                return;
            }
            var e = t.Entity;
            KExpr Null = KLit.Null;
            var top = RowsMade(e, rows, len, isRow);
            _known = known;
            foreach (var nav in e.References.Where(r => t.Includes.Contains(r.OriginalDefinition) && IsField(r)))
            {
                if (e.ForeignKeys.TryGetValue(nav, out var fk) && KernelTypes.Ef.EntityOf(nav.Type) is EfModel.Entity p && p.Key.Count == 1 && KeyMatches(fk, p.Key[0]))
                {
                    _p.AddField(nav.OriginalDefinition);
                    var x = Atom();
                    LinqFact(All(top, x, OrElse(Eq(Column(nav, x), Null), AndAlso(Isa(Column(nav, x), p), ForeignKey(fk, x, p.Key[0], Column(nav, x))))), at);
                }
                // (a foreign key of the database's only, a shadow property: null or one of the type's rows, #129)
                else if (KernelTypes.Ef.EntityOf(nav.Type) is EfModel.Entity shadowed && !e.ForeignKeys.ContainsKey(nav))
                {
                    _p.AddField(nav.OriginalDefinition);
                    var x = Atom();
                    LinqFact(All(top, x, OrElse(Eq(Column(nav, x), Null), Isa(Column(nav, x), shadowed))), at);
                }
                else
                {
                    throw new NotTranslated("EF's Include of " + nav.Name + ", tracked");
                }
            }
            // (none of the types the paths load tracked before either)
            var types = t.IncludePaths.SelectMany(x => x).Select(nav => KernelTypes.Ef.EntityOf(EfModel.NavigationTarget(nav.Type, out _))).Where(x => x != null).Distinct().ToList();
            var all = "ef$known" + _temps++;
            _p.AddLocal(KLocal.Of(all, "bool"));
            Emit(KHavoc.Of(all));
            var o = new KVar("o$");
            KExpr none = known;
            foreach (var d in types)
            {
                none = AndAlso(none, KQuant.ForAll(
                    "o$",
                    "Ref",
                    Implies(Ne(State(t.Context, o), I(EfDetached)), Not(Isa(o, d)))));
            }
            _known = null;
            LinqFact(Eq(new KVar(all), none), at);
            var made = new List<Made> { top };
            _known = new KVar(all);
            Loaded(t, top, t.IncludePaths, made, at);
            Allocate(made.Skip(1).ToList(), new KVar(all), at);
            _known = null;
            // (tracked now: of those types, maybe)
            var maybe = new KVar(LinqMap("[Ref]bool"));
            var y = new KVar("y$");
            KExpr ofTypes = OrAny(types.Select(d => Isa(y, d)));
            // (those are allocated: the rows read, and what was loaded with them)
            if (KernelTypes.FreshGuids)
            {
                Emit(KSpecStmt.AssumedFree(KQuant.ForAll("y$", "Ref", Implies(Sel(maybe, y), Sel(AllocMap, y))), at, argumentAt: at));
            }
            SetStates(t.Context, MapLambda("y$", "Ref", Ite(AndAlso(Eq(State(t.Context, y), I(EfDetached)), ofTypes),
                Ite(Sel(maybe, y), I(Unchanged), I(EfDetached)), State(t.Context, y))));
        }

        /// <summary>
        /// What a query made below its rows allocated (where <paramref name="guard"/>): no other object; their references
        /// to allocated objects, as every object's are. The allocation before, for what's new.
        /// </summary>
        private string Allocate(List<Made> made, KExpr guard, SyntaxNode at)
        {
            KExpr Null = KLit.Null;
            _p.AddModifies("$Alloc");
            _p.AddAnyWrite("$Alloc");
            var before = "ef$alloc" + _temps++;
            _p.AddLocal(KLocal.Of(before, "[Ref]bool"));
            Emit(KAssign.Of(before, new KVar("$Alloc")));
            if (made.Count == 0)
            {
                return before;
            }
            var known = _known;
            _known = null;
            var after = new KVar(LinqMap("[Ref]bool"));
            var r = new KVar("r$");
            // (what's made: by the inverse maps, no quantifier in it, so the solver finds no more objects than these)
            KExpr isMade = OrAny(made.Select(m => Has(m, r)));
            if (guard != null)
            {
                isMade = AndAlso(guard, isMade);
            }
            LinqFact(KQuant.ForAll(
                "r$",
                "Ref",
                Eq(Sel(after, r), OrElse(Sel("$Alloc", r), AndAlso(Ne(r, Null), isMade)))), at);
            Emit(KRow.Of("$Alloc", null, after));
            _known = guard;
            foreach (var m in made.Where(m => m.Entity != null))
            {
                foreach (var p in EfModel.PropertiesOf(m.Entity.Type).Where(p => IsField(p) && IsRef(p.Type)))
                {
                    _p.AddField(p.OriginalDefinition);
                    var x = Atom();
                    LinqFact(All(m, x, OrElse(Eq(Column(p, x), Null), Sel("$Alloc", Column(p, x)))), at);
                }
                // (and the Guids its columns hold are Guids there are: none a later Guid.NewGuid gives)
                GuidsOfRows(m, at);
                // (each as the database has it: its class's invariants hold, the database being trusted code)
                if (HasTrustedInvariant(m.Entity.Type))
                {
                    var x = Atom();
                    LinqFact(All(m, x, TrustedInvariant(m.Entity.Type, x, at)), at);
                }
            }
            _known = known;
            return before;
        }

        /// <summary>
        /// The columns a query projects of a row are the database's, so they are as the row's class's invariants say; and
        /// those of the rows it goes to by the navigations the query names. (null: nothing to say)
        /// </summary>
        private KExpr ColumnsValid(EfModel.Entity e, KExpr row, HashSet<ISymbol> through, SyntaxNode at)
        {
            var all = new List<KExpr>();
            if (HasTrustedInvariant(e.Type) && !MayHold(_dbResult, e.Type))
            {
                all.Add(TrustedInvariant(e.Type, row, at));
            }
            foreach (var nav in e.References.Where(n => IsField(n) && _dbNamed != null && _dbNamed.Contains(n.OriginalDefinition) && !through.Contains(n.OriginalDefinition)))
            {
                // (one the result gives as an object may be one its context tracked, as the program left it)
                if (KernelTypes.Ef.EntityOf(nav.Type) is not EfModel.Entity to || MayHold(_dbResult, to.Type))
                {
                    continue;
                }
                _p.AddField(nav.OriginalDefinition);
                var further = new HashSet<ISymbol>(through, SymbolEqualityComparer.Default) { nav.OriginalDefinition };
                if (ColumnsValid(to, Column(nav, row), further, at) is KExpr valid)
                {
                    // (a key that can't be null names a row)
                    bool required = e.ForeignKeys.TryGetValue(nav, out var fk) && fk.Type.IsValueType && !IsNullableValue(fk.Type);
                    all.Add(required ? AndAlso(Ne(Column(nav, row), KLit.Null), valid) : OrElse(Eq(Column(nav, row), KLit.Null), valid));
                }
            }
            return all.Count == 0 ? null : AndAll(all);
        }

        /// <summary>The Guids in the columns of a level's rows are Guids there are: stated where the program makes new Guids.</summary>
        private void GuidsOfRows(Made m, SyntaxNode at)
        {
            foreach (var p in KernelTypes.FreshGuids ? GuidColumns(m.Entity) : Enumerable.Empty<IPropertySymbol>())
            {
                _p.AddField(p.OriginalDefinition);
                var x = Atom();
                LinqFact(All(m, x, AndAll(GuidsThere(Column(p, x), p.Type))), at);
            }
        }

        /// <summary>
        /// The rows a tracked query gives are allocated from here on (the context's own, or made now): what a call
        /// leaves as it was, it leaves of them. And the Guids in their columns are Guids there are, where the program
        /// makes new Guids.
        /// </summary>
        private void RowsThere(Made top, SyntaxNode at)
        {
            _p.AddModifies("$Alloc");
            _p.AddAnyWrite("$Alloc");
            var r = new KVar("r$");
            Emit(KRow.Of("$Alloc", null, MapLambda("r$", "Ref", OrElse(Sel("$Alloc", r), Sel(top.IsRow, r)))));
            GuidsOfRows(top, at);
        }

        /// <summary>A foreign key the kernel compares with its principal's key: of its type, or of its type made nullable.</summary>
        private bool KeyMatches(IPropertySymbol fk, IPropertySymbol key)
        {
            if (!IsField(fk) || !IsField(key))
            {
                return false;
            }
            var t = IsNullableValue(fk.Type) ? Underlying(fk.Type) : fk.Type;
            if (!SymbolEqualityComparer.Default.Equals(t, key.Type) || !(IsIntegral(t) || t.SpecialType == SpecialType.System_Boolean))
            {
                return false;
            }
            _p.AddField(fk.OriginalDefinition);
            _p.AddField(key.OriginalDefinition);
            return true;
        }

        /// <summary>The dependent's foreign key is the principal's key (a nullable one: has a value, and it's that).</summary>
        private KExpr ForeignKey(IPropertySymbol fk, KExpr dependent, IPropertySymbol key, KExpr principal) =>
            IsNullableValue(fk.Type)
                ? AndAlso(NotNull(Column(fk, dependent)), Eq(NullableValue(Column(fk, dependent), fk.Type), Column(key, principal)))
                : Eq(Column(fk, dependent), Column(key, principal));

        /// <summary>Is what an Include path loads read here (Loaded, TrackedIncludes)? If not, nothing is said of the rows' navigations.</summary>
        private bool ReadsPath(DbTable t, List<IPropertySymbol> path)
        {
            var e = t.Entity;
            foreach (var nav in path)
            {
                if (e == null || !IsField(nav) || KernelTypes.Ef.EntityOf(EfModel.NavigationTarget(nav.Type, out _)) is not EfModel.Entity to ||
                    !(e.References.Contains(nav) ? !e.ForeignKeys.TryGetValue(nav, out var fk) || to.Key.Count == 1 && KeyMatches(fk, to.Key[0])
                      : (MadeAsList(nav) ?? MadeAsSet(nav)) != null && e.CollectionKeys.TryGetValue(nav, out var cfk) && e.Key.Count == 1 && KeyMatches(cfk, e.Key[0])))
                {
                    return false;
                }
                e = to;
            }
            return true;
        }

        /// <summary>A new List, not yet allocated.</summary>
        private static KExpr ListMade(KExpr l) =>
            AndAlso(AndAlso(NotNull(l), Not(Sel("$Alloc", l))), AndAlso(new KOp("$seq", l), Not(new KOp("$arr", l))));

        private static List<List<IPropertySymbol>> PathsAfter(List<List<IPropertySymbol>> paths, IPropertySymbol nav) =>
            paths.Where(p => p.Count > 1 && SymbolEqualityComparer.Default.Equals(p[0], nav)).Select(p => p.Skip(1).ToList()).ToList();

        /// <summary>
        /// What the paths load of each object of a level: an included reference is the row its
        /// foreign key names (not null where the key can't be), an included List holds only rows with this object's key,
        /// each through its type's filters; new objects, each; no two of them alike by a key of their type (AlikeByAKey:
        /// they are rows of one table, read at once); and so on down each path.
        /// </summary>
        private void Loaded(DbTable t, Made level, List<List<IPropertySymbol>> paths, List<Made> made, SyntaxNode at)
        {
            var e = level.Entity;
            KExpr Null = KLit.Null;
            foreach (var nav in paths.Select(p => p[0]).Distinct<IPropertySymbol>(SymbolEqualityComparer.Default))
            {
                if (!IsField(nav))
                {
                    throw new NotTranslated("EF's Include of " + nav.Name);
                }
                _p.AddField(nav.OriginalDefinition);
                var after = PathsAfter(paths, nav);
                Made child;
                if (e.References.Contains(nav) && e.ForeignKeys.TryGetValue(nav, out var fk) && KernelTypes.Ef.EntityOf(nav.Type) is EfModel.Entity p && p.Key.Count == 1 &&
                    KeyMatches(fk, p.Key[0]))
                {
                    var x2 = Atom();
                    LinqFact(All(level, x2, IsNullableValue(fk.Type) ? OrElse(Eq(Column(nav, x2), Null), NavigationLoadedByKey(x2, nav, Null, p, fk, t)) : NavigationLoadedByKey(x2, nav, Null, p, fk, t)), at);
                    var x = Atom();
                    child = ChildOf(level, KAbs.Of(x, Column(nav, x)), IsNullableValue(fk.Type), p, at);
                    made.Add(child);
                }
                // (a reference whose foreign key is EF's own, a shadow property: a row of its type, through its filters, a
                // new object; or null, where nothing says there is one)
                else if (e.References.Contains(nav) && !e.ForeignKeys.ContainsKey(nav) && KernelTypes.Ef.EntityOf(nav.Type) is EfModel.Entity sp)
                {
                    var x2 = Atom();
                    LinqFact(All(level, x2, OrElse(Eq(Column(nav, x2), Null), NavigationLoaded(x2, nav, Null, sp, t))), at);
                    var x = Atom();
                    child = ChildOf(level, KAbs.Of(x, Column(nav, x)), true, sp, at);
                    made.Add(child);
                }
                else if (e.Collections.Contains(nav) && MadeAsList(nav) is INamedTypeSymbol list && e.CollectionKeys.TryGetValue(nav, out var cfk) && e.Key.Count == 1 &&
                         KernelTypes.Ef.EntityOf(EfModel.NavigationTarget(nav.Type, out _)) is EfModel.Entity d && KeyMatches(cfk, e.Key[0]))
                {
                    foreach (var m in ModelsOf(list))
                    {
                        _p.Models[m.Name] = m;
                    }
                    var x2 = Atom();
                    LinqFact(All(level, x2, ListMade(Column(nav, x2))), at);
                    var j2 = Atom();
                    var x3 = Atom();
                    LinqFact(All(level, x3, Over(KLit.Zero, Sel(SizeMap, Column(nav, x3)), j2, AndAlso(AndAlso(Ne(ListItem(list, Column(nav, x3), j2), Null), Not(Sel("$Alloc", ListItem(list, Column(nav, x3), j2)))),
                        AndAlso(AndAlso(Isa(ListItem(list, Column(nav, x3), j2), d), ForeignKey(cfk, ListItem(list, Column(nav, x3), j2), e.Key[0], x3)), Filtered(t, d, ListItem(list, Column(nav, x3), j2)))))), at);
                    foreach (var alike in AlikeByAKey(d, cfk, !t.IgnoreFilters))
                    {
                        var x4 = Atom();
                        var first = Atom();
                        var second = Atom();
                        var items = Column(nav, x4);
                        LinqFact(All(level, x4, Over(KLit.Zero, Sel(SizeMap, items), first, Over(KLit.Zero, Sel(SizeMap, items), second,
                            Implies(Ne(first, second), Not(alike(ListItem(list, items, first), ListItem(list, items, second))))))), at);
                    }
                    var x = Atom();
                    var lists = ChildOf(level, KAbs.Of(x, Column(nav, x)), false, null, at);
                    made.Add(lists);
                    var l = Atom();
                    var j = Atom();
                    child = ElementsOf(lists, KAbs.Of(l, Sel(SizeMap, l)), KAbs.Of(l, j, ListItem(list, l, j)), d, at);
                    made.Add(child);
                }
                else if (e.Collections.Contains(nav) && MadeAsSet(nav) is INamedTypeSymbol set && e.CollectionKeys.TryGetValue(nav, out var sfk) && e.Key.Count == 1 &&
                         KernelTypes.Ef.EntityOf(EfModel.NavigationTarget(nav.Type, out _)) is EfModel.Entity sd && KeyMatches(sfk, e.Key[0]))
                {
                    // (a new set, of rows of this key, each through its type's filters, new objects)
                    foreach (var m in ModelsOf(set))
                    {
                        _p.Models[m.Name] = m;
                    }
                    var members = ModelOf("Members", set).Name;
                    var x2 = Atom();
                    LinqFact(All(level, x2, ListMade(Column(nav, x2))), at);
                    var x3 = Atom();
                    var z = Atom();
                    var fresh = AndAlso(Ne(z, Null), Not(Sel("$Alloc", z)));
                    var row = AndAlso(AndAlso(Isa(z, sd), ForeignKey(sfk, z, e.Key[0], x3)), Filtered(t, sd, z));
                    LinqFact(All(level, x3, Objects(z, Implies(Sel(members, Column(nav, x3), Key(z, set.TypeArguments[0])), AndAlso(fresh, row)))), at);
                    foreach (var alike in AlikeByAKey(sd, sfk, !t.IgnoreFilters))
                    {
                        var x4 = Atom();
                        var first = Atom();
                        var second = Atom();
                        var held = Column(nav, x4);
                        LinqFact(All(level, x4, Objects(first, Objects(second, Implies(
                            AndAlso(AndAlso(Sel(members, held, Key(first, set.TypeArguments[0])), Sel(members, held, Key(second, set.TypeArguments[0]))), Ne(first, second)),
                            Not(alike(first, second)))))), at);
                    }
                    var x = Atom();
                    var sets = ChildOf(level, KAbs.Of(x, Column(nav, x)), false, null, at);
                    made.Add(sets);
                    var s = Atom();
                    var member = Atom();
                    child = MembersOf(sets, KAbs.Of(s, member, Sel(members, s, Key(member, set.TypeArguments[0]))), sd, at);
                    made.Add(child);
                }
                else
                {
                    throw new NotTranslated("EF's Include of " + nav.Name);
                }
                if (after.Count > 0)
                {
                    Loaded(t, child, after, made, at);
                }
            }
        }

        private KExpr NavigationLoaded(KExpr x, IPropertySymbol nav, KExpr Null, EfModel.Entity sp, DbTable t) => AndAlso(AndAlso(Ne(Column(nav, x), Null), Not(Sel("$Alloc", Column(nav, x)))),
            AndAlso(Isa(Column(nav, x), sp), Filtered(t, sp, Column(nav, x))));

        // (a key that can't be null: there is one; one that can: there is one, or it's null)
        private KExpr NavigationLoadedByKey(KExpr x, IPropertySymbol nav, KExpr Null, EfModel.Entity p, IPropertySymbol fk, DbTable t) => AndAlso(AndAlso(Ne(Column(nav, x), Null), Not(Sel("$Alloc", Column(nav, x)))),
            AndAlso(AndAlso(Isa(Column(nav, x), p), ForeignKey(fk, x, p.Key[0], Column(nav, x))), Filtered(t, p, Column(nav, x))));

        /// <summary>The entity passes its type's query filters (true where the query ignores them), as the database evaluates them.</summary>
        /// <summary>
        /// What a query filter says of a row, where the kernel reads it; else null: a filter it doesn't read says nothing
        /// of the rows, as one left out (#129: a shadow column's, a base configuration's of another assembly).
        /// </summary>
        private KExpr FilterOf(IAnonymousFunctionOperation filter, KExpr row)
        {
            if (filter.Body.Operations.Length != 1 || filter.Body.Operations[0] is not IReturnOperation { ReturnedValue: { } body } || DatabaseLambdaNotYet(filter, false) != null)
            {
                return null;
            }
            try
            {
                return Apply((body, filter.Symbol.Parameters[0], null), row);
            }
            catch (NotTranslated)
            {
                return null;
            }
        }

        private KExpr Filtered(DbTable t, EfModel.Entity of, KExpr o)
        {
            if (t.IgnoreFilters)
            {
                return KLit.True;
            }
            KExpr all = KLit.True;
            _inDatabase++;
            try
            {
                foreach (var filter in of.Filters)
                {
                    if (FilterOf(filter, o) is KExpr passes)
                    {
                        all = AndAlso(all, passes);
                    }
                }
            }
            finally
            {
                _inDatabase--;
            }
            return all;
        }

        /// <summary>
        /// Before an await: the entities' columns (and lists' models), to keep at the objects no other code reaches. After
        /// it, each as it was there.
        /// </summary>
        private List<(string map, string snapshot, bool whole)> UnsharedBefore()
        {
            if (KernelTypes.Ef == null)
            {
                return null;
            }
            var kept = new List<(string, string, bool)>();
            // (the heap as it is now: the columns are kept as fields of it, all those of one kind in one frame)
            var heap = "ef$kept" + _temps++;
            _p.AddLocal(KLocal.Of(heap, HeapType));
            Emit(KAssign.Of(heap, new KVar(HeapVar)));
            // (the tracker's state, whole: a context is this code's alone while it runs, CSV1036)
            if (_failed != null)
            {
                foreach (var m in new[] { StateMap, UnsavedMap, InTxMap })
                {
                    KeepMap(m, _p.Models[m].Type, true, kept);
                }
            }
            // (a column of the entities reached that no code writes once its object is made, whole, entities let out or not:
            // a private or init setter only constructors use; only EF writes it after, when a context saves or reloads it, and
            // none runs here meanwhile, #127)
            var reached = ReachedEntities();
            var made = KernelTypes.Ef.Entities.Where(x => reached.Contains(x.Type.OriginalDefinition)).SelectMany(x => EfModel.PropertiesOf(x.Type))
                .Where(p => IsField(p) && WrittenOnlyWhenMade(p.OriginalDefinition)).Select(p => p.OriginalDefinition)
                .Distinct<IPropertySymbol>(SymbolEqualityComparer.Default).ToList();
            foreach (var p in made)
            {
                _p.AddField(p);
                kept.Add((FieldMap(p), heap, true));
            }
            // (the context itself, that this object keeps in a readonly field: once it is set, it is that one)
            foreach (var f in _failed == null || _m == null || _m.IsStatic || _p.IsCtor ? Enumerable.Empty<IFieldSymbol>()
                : _m.ContainingType.GetMembers().OfType<IFieldSymbol>().Where(f => KernelTypes.Ef.IsContextType(f.Type) && IsField(f) && SetOnce(f)))
            {
                _p.AddField(f.OriginalDefinition);
                _keptContexts.Add((f.OriginalDefinition, heap));
            }
            if (_unshared == null)
            {
                return kept;
            }
            // (of the entities this method's code can reach: a column of another isn't read here, and keeping it is a fact of
            // no use, one per column of the model at every await, #90)
            var columns = KernelTypes.Ef.Entities.Where(x => reached.Contains(x.Type.OriginalDefinition)).SelectMany(x => EfModel.PropertiesOf(x.Type))
                .Where(IsField).Select(p => p.OriginalDefinition).Distinct<IPropertySymbol>(SymbolEqualityComparer.Default).ToList();
            foreach (var p in columns)
            {
                _p.AddField(p);
            }
            var maps = columns.Select(p => (FieldMap(p), "[Ref]" + TypeOf(FieldType(p)))).ToList();
            var lists = _p.Models.Values.Where(m => m.Kind is not (MapKind.Tracker or MapKind.Cell)).ToList();
            foreach (var m in lists)
            {
                maps.Add((m.Name, m.Type));
            }
            if (lists.Count > 0)
            {
                _p.Models[SizeMap] = MapOf(SizeMap);
                maps.Add((SizeMap, "[Ref]int"));
            }
            foreach (var (map, type) in maps.Distinct().Where(m => !kept.Any(k => k.Item1 == m.Item1)))
            {
                if (InHeap(map))
                {
                    kept.Add((map, heap, false));
                } else
                {
                    KeepMap(map, type, false, kept);
                }
            }
            return kept;
        }

        /// <summary>
        /// Of a program, by type: the properties the type's code writes outside its constructors. A fact of the program,
        /// found once: asked again by each method at each await, with the type's bodies bound again each time, it was
        /// most of the time a program of many entities took to translate.
        /// </summary>
        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Compilation, System.Collections.Concurrent.ConcurrentDictionary<INamedTypeSymbol, HashSet<ISymbol>>> _writtenLater =
            new System.Runtime.CompilerServices.ConditionalWeakTable<Compilation, System.Collections.Concurrent.ConcurrentDictionary<INamedTypeSymbol, HashSet<ISymbol>>>();

        /// <summary>
        /// Does no code write the property once its object is made? Without a setter or with an init one; or with a private
        /// one its type's code assigns only in its constructors, of the object they make.
        /// </summary>
        private bool WrittenOnlyWhenMade(IPropertySymbol p)
        {
            if (p.IsStatic || p.DeclaringSyntaxReferences.Length == 0)
            {
                return false;
            }
            if (p.SetMethod == null || p.SetMethod.IsInitOnly)
            {
                return true;
            }
            if (p.SetMethod.DeclaredAccessibility != Accessibility.Private)
            {
                return false;
            }
            var compilation = _model.Compilation;
            var later = _writtenLater.GetValue(compilation, _ => new System.Collections.Concurrent.ConcurrentDictionary<INamedTypeSymbol, HashSet<ISymbol>>(SymbolEqualityComparer.Default))
                .GetOrAdd(p.ContainingType, t => WrittenOutsideItsConstructors(t, compilation));
            return !later.Contains(p);
        }

        /// <summary>The type's properties that its code writes elsewhere than in a constructor of it, of the object made.</summary>
        private static HashSet<ISymbol> WrittenOutsideItsConstructors(INamedTypeSymbol type, Compilation compilation)
        {
            var later = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            var names = type.GetMembers().OfType<IPropertySymbol>().Select(p => p.Name).ToHashSet();
            foreach (var r in type.DeclaringSyntaxReferences)
            {
                var node = r.GetSyntax();
                SemanticModel model = null;
                // (a write of a property names it: of anything else, no symbol is asked for)
                foreach (var name in node.DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.SimpleNameSyntax>().Where(x => names.Contains(x.Identifier.Text)))
                {
                    model ??= compilation.ModelOf(node.SyntaxTree);
                    var target = name.Parent is Microsoft.CodeAnalysis.CSharp.Syntax.MemberAccessExpressionSyntax of && of.Name == name ? of : (Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionSyntax)name;
                    if (Writes.At(name, model) && model.GetSymbolInfo(name).Symbol?.OriginalDefinition is IPropertySymbol written && SymbolEqualityComparer.Default.Equals(written.ContainingType, type) &&
                        !InOwnConstructor(target, type, model))
                    {
                        later.Add(written);
                    }
                }
            }
            return later;
        }

        /// <summary>A write of this object's, in an instance constructor of the type, not in a lambda or local function there.</summary>
        private static bool InOwnConstructor(Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionSyntax target, INamedTypeSymbol type, SemanticModel model)
        {
            if (!(target is Microsoft.CodeAnalysis.CSharp.Syntax.IdentifierNameSyntax ||
                  target is Microsoft.CodeAnalysis.CSharp.Syntax.MemberAccessExpressionSyntax { Expression: Microsoft.CodeAnalysis.CSharp.Syntax.ThisExpressionSyntax }))
            {
                return false;
            }
            foreach (var up in target.Ancestors())
            {
                switch (up)
                {
                    case Microsoft.CodeAnalysis.CSharp.Syntax.AnonymousFunctionExpressionSyntax or Microsoft.CodeAnalysis.CSharp.Syntax.LocalFunctionStatementSyntax:
                        return false;
                    case Microsoft.CodeAnalysis.CSharp.Syntax.ConstructorDeclarationSyntax ctor:
                        return !ctor.Modifiers.Any(SyntaxKind.StaticKeyword) && SymbolEqualityComparer.Default.Equals(model.GetDeclaredSymbol(ctor)?.ContainingType, type);
                    case Microsoft.CodeAnalysis.CSharp.Syntax.MemberDeclarationSyntax:
                        return false;
                }
            }
            return false;
        }

        private HashSet<ITypeSymbol> _reachedEntities;

        /// <summary>
        /// The entity types this method's code can reach: those of its expressions (and their type arguments: a query's,
        /// a list's), and what their navigations lead to.
        /// </summary>
        private HashSet<ITypeSymbol> ReachedEntities()
        {
            if (_reachedEntities != null)
            {
                return _reachedEntities;
            }
            _reachedEntities = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
            var model = _decl == null ? _model : ModelAt(_decl);
            if (model == null)
            {
                foreach (var e in KernelTypes.Ef.Entities)
                {
                    _reachedEntities.Add(e.Type.OriginalDefinition);
                }
                return _reachedEntities;
            }
            var work = new Stack<ITypeSymbol>();
            foreach (var x in _decl.DescendantNodesAndSelf().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionSyntax>())
            {
                if (model.GetTypeInfo(x).Type is ITypeSymbol t)
                {
                    work.Push(t);
                }
            }
            var seen = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
            while (work.Count > 0)
            {
                var t = work.Pop();
                if (t == null || !seen.Add(t))
                {
                    continue;
                }
                if (t is IArrayTypeSymbol a)
                {
                    work.Push(a.ElementType);
                }
                if (t is INamedTypeSymbol n)
                {
                    foreach (var arg in n.TypeArguments)
                    {
                        work.Push(arg);
                    }
                }
                if (KernelTypes.Ef.EntityOf(t) is EfModel.Entity e && _reachedEntities.Add(e.Type.OriginalDefinition))
                {
                    foreach (var nav in e.References.Concat(e.Collections))
                    {
                        work.Push(nav.Type);
                    }
                }
            }
            return _reachedEntities;
        }

        private void KeepMap(string map, string type, bool whole, List<(string, string, bool)> kept)
        {
            var snap = "ef$kept" + _temps++;
            _p.AddLocal(KLocal.Of(snap, type));
            Emit(KAssign.Of(snap, new KVar(map)));
            kept.Add((map, snap, whole));
        }

        /// <summary>The fields of this object that hold a context, with the heap before the await being lowered.</summary>
        private readonly List<(IFieldSymbol field, string heap)> _keptContexts = new List<(IFieldSymbol, string)>();

        /// <summary>
        /// Is a field readonly, and set once by each constructor at most (in no loop, and by none that chains to another)?
        /// Then it keeps the value it is seen to have, though its object may still be being made.
        /// </summary>
        private static bool SetOnce(IFieldSymbol f)
        {
            if (!f.IsReadOnly || f.IsStatic || f.DeclaringSyntaxReferences.Length != 1)
            {
                return false;
            }
            bool initialized = f.DeclaringSyntaxReferences[0].GetSyntax() is VariableDeclaratorSyntax { Initializer: not null };
            return f.ContainingType.InstanceConstructors.Where(c => !c.IsImplicitlyDeclared).SelectMany(c => c.DeclaringSyntaxReferences).Select(r => r.GetSyntax())
                .OfType<ConstructorDeclarationSyntax>().All(c =>
                {
                    var named = c.DescendantNodes().OfType<IdentifierNameSyntax>().Where(n => n.Identifier.ValueText == f.Name).ToList();
                    var set = named.Select(n => n.Parent is MemberAccessExpressionSyntax { Expression: ThisExpressionSyntax } a ? (ExpressionSyntax)a : n)
                        .Where(x => !(x.Parent is MemberAccessExpressionSyntax m && m.Expression == x) && !(x.Parent is AssignmentExpressionSyntax right && right.Right == x)).ToList();
                    return set.Count <= (initialized ? 0 : 1) && c.Initializer?.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.ThisConstructorInitializer) != true &&
                        !set.Any(x => x.Ancestors().Any(y => y is WhileStatementSyntax or DoStatementSyntax or ForStatementSyntax or CommonForEachStatementSyntax or AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax or LabeledStatementSyntax));
                });
        }

        private void UnsharedAfter(List<(string map, string snapshot, bool whole)> kept)
        {
            if (kept == null)
            {
                return;
            }
            foreach (var (field, heap) in _keptContexts)
            {
                KExpr In(string h) => Sel(new KOp(FieldIn, new KVar(h), new KLit(FieldMap(field))), new KVar("this"));
                Emit(KAssume.Of(Implies(Ne(In(heap), Null), Eq(Sel(FieldMap(field), new KVar("this")), In(heap))), Why.Unchanged));
            }
            _keptContexts.Clear();
            // (the fields in the heap: those kept at every object, and those kept at the objects no other code reaches,
            // each kind one frame of the heap kept before, Dafny's)
            foreach (var of in kept.Where(k => InHeap(k.map)).GroupBy(k => (k.snapshot, k.whole)))
            {
                Emit(KAssume.Of(new KOp(HeapKept, new KExpr[] { new KVar(of.Key.snapshot), of.Key.whole ? KLit.True : new KVar(_unshared) }
                    .Concat(of.Select(k => (KExpr)new KLit(k.map)).OrderBy(k => ((KLit)k).Text, System.StringComparer.Ordinal)).ToArray()), Why.Unchanged));
            }
            foreach (var (map, snap, whole) in kept.Where(k => !InHeap(k.map)))
            {
                if (whole)
                {
                    Emit(KAssume.Of(Eq(new KVar(map), new KVar(snap)), Why.Unchanged));
                }
                else
                {
                    LinqFact(KQuant.ForAll(
                        "r$",
                        "Ref",
                        Implies(Sel(_unshared, new KVar("r$")),
                                                         Eq(Sel(map, new KVar("r$")), Sel(snap, new KVar("r$"))))), _decl);
                }
            }
        }

        private bool? _entitiesStayHere;

        /// <summary>
        /// Does the method keep the entities it has to itself? None is passed to the
        /// program's code, to a library call on something not local, or to a constructor, stored anywhere but in a local,
        /// captured by a lambda that isn't a query's, or yielded. (EF's calls and LINQ's take them without letting other
        /// code reach them.)
        /// </summary>
        private bool EntitiesStayHere() => _entitiesStayHere ??= !_decl.DescendantNodes().Any(LetsAnEntityOut);

        /// <summary>
        /// Does this node of the method hand an entity to code that could keep it: a call (but EF's and LINQ's), a
        /// constructor, a store anywhere but in a local, a yield, a lambda that isn't a query's?
        /// </summary>
        private bool LetsAnEntityOut(SyntaxNode n)
        {
            switch (n)
            {
                case Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax call when SymbolAt(call).Symbol is IMethodSymbol m && !EntitySafe(m):
                    return CallLetsAnEntityOut(call, m);
                case Microsoft.CodeAnalysis.CSharp.Syntax.BaseObjectCreationExpressionSyntax made when made.ArgumentList != null &&
                        made.ArgumentList.Arguments.Any(a => IsEntityType(TypeAt(a.Expression).Type)):
                    return true;
                case Microsoft.CodeAnalysis.CSharp.Syntax.AssignmentExpressionSyntax assign when IsEntityType(TypeAt(assign.Right).Type) &&
                        !(SymbolAt(assign.Left).Symbol is ILocalSymbol):
                    return true;
                case Microsoft.CodeAnalysis.CSharp.Syntax.YieldStatementSyntax y when y.Expression != null && IsEntityType(TypeAt(y.Expression).Type):
                    return true;
                case Microsoft.CodeAnalysis.CSharp.Syntax.AnonymousFunctionExpressionSyntax lambda when !(lambda.Parent is Microsoft.CodeAnalysis.CSharp.Syntax.ArgumentSyntax arg &&
                        arg.Parent?.Parent is Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax q && SymbolAt(q).Symbol is IMethodSymbol qm && EntitySafe(qm)):
                    return CapturesAnEntity(lambda);
                default: return false;
            }
        }

        /// <summary>A call, not EF's or LINQ's, handed an entity: as its receiver (but .NET's), or an argument (but to .NET's instance method of a local).</summary>
        private bool CallLetsAnEntityOut(Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax call, IMethodSymbol m)
        {
            var receiver = call.Expression is Microsoft.CodeAnalysis.CSharp.Syntax.MemberAccessExpressionSyntax ma ? ma.Expression : null;
            bool argOut = call.ArgumentList.Arguments.Any(a => IsEntityType(TypeAt(a.Expression).Type));
            bool thisOut = receiver != null && !m.IsStatic && IsEntityType(TypeAt(receiver).Type) && !DotNets(m);
            return thisOut || argOut && (!DotNets(m) || m.IsStatic || receiver == null || !(receiver is Microsoft.CodeAnalysis.CSharp.Syntax.IdentifierNameSyntax id && SymbolAt(id).Symbol is ILocalSymbol));
        }

        /// <summary>A lambda that reads an entity of a local or parameter declared outside it.</summary>
        private bool CapturesAnEntity(Microsoft.CodeAnalysis.CSharp.Syntax.AnonymousFunctionExpressionSyntax lambda) =>
            lambda.Body.DescendantNodesAndSelf().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.IdentifierNameSyntax>().Any(id =>
                SymbolAt(id).Symbol is ISymbol s && (s is ILocalSymbol || s is IParameterSymbol) &&
                IsEntityType(s is ILocalSymbol l ? l.Type : ((IParameterSymbol)s).Type) && !s.DeclaringSyntaxReferences.Any(r => lambda.Span.Contains(r.Span)));

        /// <summary>A type that is, or holds, one of the model's entities.</summary>
        private bool IsEntityType(ITypeSymbol t) => t != null && KernelTypes.Ef.Entities.Any(e => MayGive(t, e.Type));

        /// <summary>A member that takes entities without letting other code reach them: EF's, a context's, LINQ's.</summary>
        private static bool EntitySafe(IMethodSymbol m) => IsEfMethod(m) || KernelTypes.Ef.IsContextType(m.ContainingType) || m.ContainingNamespace?.ToDisplayString() == "System.Linq";

        /// <summary>A member of .NET's own (System's, but threading's, the runtime's, reflection's).</summary>
        private static bool DotNets(IMethodSymbol m)
        {
            var type = m.ContainingType;
            if (type == null || type.DeclaringSyntaxReferences.Length > 0)
            {
                return false;
            }
            var ns = type.ContainingNamespace?.ToDisplayString() ?? "";
            return (ns == "System" || ns.StartsWith("System.")) && !ns.StartsWith("System.Threading") && !ns.StartsWith("System.Runtime") && !ns.StartsWith("System.Reflection");
        }

        /// <summary>Lowering a database query: its lambdas are the database's to evaluate (strings compared by its collation).</summary>
        private int _inDatabase;

        /// <summary>
        /// While a database query read with tracking is lowered (from its table's reading to its last operator): that the
        /// context tracked no entity of the table's type before, which what LINQ says of its rows assumes.
        /// </summary>
        private KExpr _known;

        /// <summary>What the database query being lowered gives (its last operator's type, or its task's T), for whether it gives entities.</summary>
        private ITypeSymbol _dbResult;

        /// <summary>The properties that query names, for the navigations it goes by.</summary>
        private HashSet<ISymbol> _dbNamed;

        private static HashSet<ISymbol> NamedIn(IOperation query)
        {
            // (by its syntax: a flow graph's operations end at a lambda)
            var model = KernelTypes.Compilation.ModelOf(query.Syntax.SyntaxTree);
            return new HashSet<ISymbol>(
                query.Syntax.DescendantNodesAndSelf().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.SimpleNameSyntax>().Select(n => model.GetSymbolInfo(n).Symbol).OfType<IPropertySymbol>().Select(x => x.OriginalDefinition),
                SymbolEqualityComparer.Default);
        }

        /// <summary>
        /// == or != of strings in a database query's lambda, with SQL's nulls (UseRelationalNulls): where an operand that may
        /// be null (declared so, and not the literal null) is, unknown, for each comparison; else as it is.
        /// </summary>
        private KExpr RelationalStrings(Operator b, KExpr value, KExpr l, KExpr r)
        {
            if (_inDatabase == 0 || KernelTypes.Ef?.RelationalNulls != true || !(b.OperatorKind is BinaryOperatorKind.Equals or BinaryOperatorKind.NotEquals))
            {
                return value;
            }
            if (Unconverted(b.LeftOperand).ConstantValue is { HasValue: true, Value: null } || Unconverted(b.RightOperand).ConstantValue is { HasValue: true, Value: null })
            {
                return value;
            }
            KExpr isNull = KLit.False;
            if (MayBeNull(b.LeftOperand))
            {
                isNull = OrElse(isNull, IsNull(l));
            }
            if (MayBeNull(b.RightOperand))
            {
                isNull = OrElse(isNull, IsNull(r));
            }
            if (isNull is KLit)
            {
                return value;
            }
            var unknown = new KVar(LinqMap("[Ref][Ref]bool"));
            var eq = b.OperatorKind == BinaryOperatorKind.Equals ? value : Not(value);
            var result = Ite(isNull, Sel(unknown, l, r), eq);
            return b.OperatorKind == BinaryOperatorKind.Equals ? result : Not(result);
        }

        private bool MayBeNull(IOperation op) => !(Unconverted(op).ConstantValue is { HasValue: true, Value: null }) && Unconverted(op).Type?.NullableAnnotation != NullableAnnotation.NotAnnotated;

        private KExpr StringEqual(KExpr l, KExpr r) =>
            _inDatabase > 0 && KernelTypes.Ef != null && !KernelTypes.Ef.ExactStrings ? new KOp("$collate", l, r) : new KOp("streq", l, r);

        /// <summary>A HashSet navigation (as declared), of objects: that type, for its models.</summary>
        private static INamedTypeSymbol MadeAsSet(IPropertySymbol nav) =>
            nav.Type is INamedTypeSymbol { Name: "HashSet", Arity: 1 } h && h.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic" && IsCollection(h) &&
            h.TypeArguments[0].IsReferenceType ? h : null;

        /// <summary>A collection navigation EF makes a List of: of List&lt;T&gt;, or an interface its initializer makes a List for. That List type.</summary>
        private INamedTypeSymbol MadeAsList(IPropertySymbol nav)
        {
            if (IsList(nav.Type))
            {
                return (INamedTypeSymbol)nav.Type;
            }
            if (!(nav.Type is INamedTypeSymbol { TypeKind: TypeKind.Interface, TypeArguments.Length: 1 } n))
            {
                return null;
            }
            var decl = nav.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() as Microsoft.CodeAnalysis.CSharp.Syntax.PropertyDeclarationSyntax;
            var init = decl?.Initializer?.Value;
            while (init is Microsoft.CodeAnalysis.CSharp.Syntax.PostfixUnaryExpressionSyntax bang && bang.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.SuppressNullableWarningExpression))
            {
                init = bang.Operand;
            }
            // (none, or null: an IList EF makes a List of)
            if (init == null || init is Microsoft.CodeAnalysis.CSharp.Syntax.LiteralExpressionSyntax l && (l.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.NullLiteralExpression) || l.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.DefaultLiteralExpression)))
            {
                return n.OriginalDefinition.ToDisplayString() == "System.Collections.Generic.IList<T>"
                    ? KernelTypes.Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(n.TypeArguments[0]) : null;
            }
            if (nav.ContainingType.InstanceConstructors.Any(c => !c.IsImplicitlyDeclared))
            {
                return null;
            }
            var made = _model.Compilation.ModelOf(init.SyntaxTree).GetTypeInfo(init).Type;
            return made != null && IsList(made) ? (INamedTypeSymbol)made : null;
        }

        /// <summary>A navigation's initializer: true for an empty new collection, false for none (or null), null for anything else (or a constructor of the type's own).</summary>
        internal static bool? EmptyListInitializer(IPropertySymbol nav)
        {
            if (nav.ContainingType.InstanceConstructors.Any(c => !c.IsImplicitlyDeclared))
            {
                return null;
            }
            if (!(nav.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is Microsoft.CodeAnalysis.CSharp.Syntax.PropertyDeclarationSyntax decl))
            {
                return null;
            }
            var init = decl.Initializer?.Value;
            while (init is Microsoft.CodeAnalysis.CSharp.Syntax.PostfixUnaryExpressionSyntax bang && bang.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.SuppressNullableWarningExpression))
            {
                init = bang.Operand;
            }
            switch (init)
            {
                case null: return false;
                case Microsoft.CodeAnalysis.CSharp.Syntax.LiteralExpressionSyntax l when l.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.NullLiteralExpression) || l.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.DefaultLiteralExpression): return false;
                case Microsoft.CodeAnalysis.CSharp.Syntax.ImplicitObjectCreationExpressionSyntax io when io.ArgumentList.Arguments.Count == 0 && io.Initializer == null: return true;
                case Microsoft.CodeAnalysis.CSharp.Syntax.ObjectCreationExpressionSyntax oc when (oc.ArgumentList?.Arguments.Count ?? 0) == 0 && oc.Initializer == null: return true;
                case Microsoft.CodeAnalysis.CSharp.Syntax.CollectionExpressionSyntax ce when ce.Elements.Count == 0: return true;
                default: return null;
            }
        }

        /// <summary>
        /// The objects read without tracking that no other code reaches (a [Ref]bool local), where the method lets none of
        /// them out (<see cref="EntitiesStayHere"/>) and awaits; null otherwise.
        /// </summary>
        private string _unshared;

        private void EfNotYet()
        {
            if (KernelTypes.Ef == null || OperationAt(_decl) is not IOperation root)
            {
                return;
            }
            TrackerModels();
            if (root.DescendantsAndSelf().OfType<IAwaitOperation>().Any() && EntitiesStayHere())
            {
                _unshared = "ef$unshared";
                _p.AddLocal(KLocal.Of(_unshared, "[Ref]bool"));
            }
            foreach (var op in root.DescendantsAndSelf())
            {
                switch (op)
                {
                    case IInvocationOperation inv when EfTrackerOp(inv) is string why:
                        throw new NotTranslated(why);
                    case IInvocationOperation q when EfQueryNotYet(q) is string whyQ:
                        throw new NotTranslated(whyQ);
                    case IPropertyReferenceOperation pr when pr.Instance != null && (pr.Property.GetMethod ?? pr.Property.SetMethod) is IMethodSymbol acc && IsEfMethod(acc) && TrackerReceiver(pr.Instance.Type) && !TrackerProperty(pr):
                        throw new NotTranslated($"EF's {pr.Property.Name}");
                }
            }
        }

        private static readonly HashSet<string> RowLimits = new HashSet<string>
        { "First", "FirstOrDefault", "Last", "LastOrDefault", "ElementAt", "ElementAtOrDefault", "Take", "Skip", "TakeLast", "SkipLast" };

        private static readonly HashSet<string> EqualityOperators = new HashSet<string>
        {
            "Distinct", "DistinctBy", "GroupBy", "GroupJoin", "Join", "LeftJoin", "RightJoin", "Union", "UnionBy", "Intersect", "IntersectBy", "Except", "ExceptBy",
            "Contains", "SequenceEqual", "CountBy", "AggregateBy", "IndexOf",
        };

        /// <summary>
        /// Why an operator of a query the database runs isn't translated yet, or null. Not yet: keeping rows by their place
        /// (First, Take, Single...: CSV1031's order check, and what one row matching proves), lambdas EF can't translate
        /// (CSV1032), strings the database compares by its collation, SQL's nulls (UseRelationalNulls), equality of keys
        /// the database and .NET don't compare alike, the rows of an entity with navigations (what a read loads of them),
        /// and rows read without tracking in a method that awaits (kept across it where no other code reaches them).
        /// </summary>
        private string EfQueryNotYet(IInvocationOperation inv)
        {
            var m = inv.TargetMethod;
            bool query = IsQueryableMethod(m) || IsEfMethod(m) && (m.ReducedFrom ?? m).IsExtensionMethod;
            if (!query && !IsEnumerableCall(m))
            {
                return null;
            }
            if (DatabaseRoot(inv, out bool noTracking) is not EfModel.Entity root)
            {
                return null;
            }
            var name = m.Name.EndsWith("Async") ? m.Name.Substring(0, m.Name.Length - "Async".Length) : m.Name;
            var receiver = (inv.Instance ?? inv.Arguments.OrderBy(a => a.Parameter.Ordinal).FirstOrDefault()?.Value) is IOperation r0 ? Unconverted(r0).Type : null;
            int given = inv.Arguments.Count(a => !IsToken(a.Parameter.Type) && a.ArgumentKind == ArgumentKind.Explicit);
            if (query)
            {
                // (First and Last: CSV1031's check where the order isn't by a key, DatabaseOrder; of a tracked query, only
                // where the context tracked no rows of the type before)
                if (RowLimits.Contains(name) && !(name is "First" or "FirstOrDefault" or "Last" or "LastOrDefault" or "Single" or "SingleOrDefault" or "Take" or "Skip"))
                {
                    return $"EF's {m.Name} on a database query";
                }
                // (a join on keys the database and .NET compare alike: LINQ's, in no order)
                // (a join on keys the database and .NET compare alike: LINQ's, in no order; Distinct and Contains of values
                // compared alike: LINQ's, Distinct's in no order)
                bool alike = name is "Join" or "LeftJoin" or "GroupJoin" && inv.Arguments.FirstOrDefault(a => a.Parameter.Ordinal == 2)?.Value is IOperation key &&
                             PureLambda(key) is var (kb, _, _) && ComparedAlike(Unconverted(kb).Type ?? kb.Type) && ComparedAlike(kb.Type) ||
                             name == "GroupBy" && given == 2 && inv.Arguments.FirstOrDefault(a => a.Parameter.Ordinal == 1)?.Value is IOperation gkey &&
                             PureLambda(gkey) is var (gkb, _, _) && ComparedAlike(gkb.Type) ||
                             name is "Distinct" or "Contains" or "Union" && given <= (name == "Distinct" ? 1 : 2) && ElementOf(receiver) is ITypeSymbol el && ComparedAlike(el);
                // (one that compares what the database and .NET don't compare alike, and RightJoin: a library call that says
                // nothing of what it gives: Lowering.Linq's DatabaseUnknown)
                if (EqualityOperators.Contains(name) && !alike && !DatabaseUnknown(inv))
                {
                    return $"EF's {m.Name} on a database query";
                }
                foreach (var a in inv.Arguments)
                {
                    if (Unconverted(a.Value) is IAnonymousFunctionOperation fn && DatabaseLambdaNotYet(fn, name is "Select" or "SelectMany") is string why)
                    {
                        return why;
                    }
                }
            }
            return null;
        }

        private readonly HashSet<SyntaxNode> _translationChecked = new HashSet<SyntaxNode>();

        /// <summary>
        /// The lambdas of a Queryable or EF operator the database runs (CSV1032): what
        /// depends on their parameters may only read mapped properties and navigations, and call what EF translates.
        /// Code of the program, or a property computed in C#, can't be sent to the database: EF throws when the query
        /// runs. A projection runs on the client when it is the query's last, so anything may be called there: Select's
        /// and SelectMany's are left out, and Include's.
        /// </summary>
        private bool TranslationChecks(IInvocationOperation inv)
        {
            var m = inv.TargetMethod;
            if (!(IsQueryableMethod(m) || IsEfMethod(m)) || m.Name is "Select" or "SelectMany" || m.Name.StartsWith("Include") || m.Name.StartsWith("ThenInclude"))
            {
                return false;
            }
            if (!_translationChecked.Add(inv.Syntax))
            {
                return _untranslatable.Contains(inv.Syntax);
            }
            foreach (var a in inv.Arguments)
            {
                if (a.Parameter.Type is INamedTypeSymbol { Name: "Expression" } &&
                    (Unconverted(a.Value) is IAnonymousFunctionOperation f ? f : Unconverted(a.Value) is IFlowAnonymousFunctionOperation fq ? LambdaBySymbol(fq) : null) is IAnonymousFunctionOperation fn)
                {
                    var parameters = new HashSet<IParameterSymbol>(SymbolEqualityComparer.Default);
                    foreach (var l in fn.DescendantsAndSelf().OfType<IAnonymousFunctionOperation>())
                    {
                        parameters.UnionWith(l.Symbol.Parameters);
                    }
                    foreach (var op in fn.Body.Descendants())
                    {
                        string why = null;
                        switch (op)
                        {
                            case IInvocationOperation call when Depends(call, parameters) && !Translates(call.TargetMethod):
                                why = $"'{call.TargetMethod.ToDisplayString()}' has no translation to SQL";
                                break;
                            case IPropertyReferenceOperation pr when pr.Instance != null && Depends(pr.Instance, parameters) && KernelTypes.Ef.EntityOf(pr.Property.ContainingType) is EfModel.Entity e && !Mapped(pr.Property, e):
                                why = $"'{pr.Property.Name}' isn't a column of {e.Type.Name} (it is computed in C#, or [NotMapped])";
                                break;
                        }
                        if (why != null)
                        {
                            Emit(KCheck.Of(
                                KLit.False,
                                "CSV1032",
                                op.Syntax,
                                notAssumedAfter: true,
                                message: $"'{op.Syntax}' can't be translated to SQL: {why}; EF throws when the query runs. Compute it before the query, or after it (AsEnumerable)"));
                            _untranslatable.Add(inv.Syntax);
                        }
                    }
                }
            }
            return _untranslatable.Contains(inv.Syntax);
        }

        private bool Depends(IOperation op, HashSet<IParameterSymbol> parameters) => op.DescendantsAndSelf().OfType<IParameterReferenceOperation>().Any(p => parameters.Contains(p.Parameter));

        /// <summary>The database queries' operators with a lambda EF can't translate (CSV1032): what they give isn't known.</summary>
        private readonly HashSet<SyntaxNode> _untranslatable = new HashSet<SyntaxNode>();

        /// <summary>A column or a navigation: an auto-property with a setter, or one the configuration names, not [NotMapped].</summary>
        internal static bool Mapped(IPropertySymbol p, EfModel.Entity e) =>
            e.References.Contains(p) || e.Collections.Contains(p) || e.Configured.Contains(p.OriginalDefinition) ||
            IsField(p) && (p.SetMethod != null || MetadataEntities.Current?.Columns.Contains(p.OriginalDefinition) == true) &&
            !p.GetAttributes().Any(a => a.AttributeClass?.Name == "NotMappedAttribute");

        private static readonly HashSet<string> TranslatedTypes = new HashSet<string>
        {
            "System.Math", "System.MathF", "System.String", "System.DateTime", "System.DateTimeOffset", "System.DateOnly", "System.TimeOnly",
            "System.TimeSpan", "System.Guid", "System.Convert", "System.Linq.Enumerable", "System.Linq.Queryable",
            "Microsoft.EntityFrameworkCore.EF", "Microsoft.EntityFrameworkCore.DbFunctionsExtensions",
            "Microsoft.EntityFrameworkCore.SqlServerDbFunctionsExtensions", "Microsoft.EntityFrameworkCore.RelationalDbFunctionsExtensions",
        };

        /// <summary>Does EF translate a call of this member (whose arguments depend on the row)?</summary>
        /// <summary>
        /// In a database query's lambda: a library member EF translates that the kernel has no function of (a string's
        /// ToUpper, Math's Round), of the subset's values. The database's function of its arguments.
        /// </summary>
        private bool DatabaseFunction(IInvocationOperation inv)
        {
            var m = inv.TargetMethod;
            return _inDatabase > 0 && KernelTypes.Ef != null && m.DeclaringSyntaxReferences.Length == 0 && Translates(m) && !m.ReturnsVoid && InSubset(m.ReturnType) &&
                   !m.IsGenericMethod && !LoweredOtherwise(inv) &&
                   (inv.Instance == null || InSubset(inv.Instance.Type)) && inv.Arguments.All(a => a.Parameter.RefKind == RefKind.None && InSubset(a.Value.Type) && !IsDelegate(a.Value.Type));
        }

        /// <summary>A call the kernel lowers another way, in a query too: a stub's function, a string's equality, LINQ's, Math's.</summary>
        private bool LoweredOtherwise(IInvocationOperation inv) =>
            IsStub(inv.TargetMethod.OriginalDefinition) || StringEquals(inv) != null || IsEnumerableCall(inv.TargetMethod) || IsQueryableMethod(inv.TargetMethod) ||
            inv.TargetMethod.ContainingType?.ToDisplayString() == "System.Math";

        private static bool Translates(IMethodSymbol m)
        {
            var type = (m.ReducedFrom ?? m).ContainingType;
            if (type == null)
            {
                return false;
            }
            var name = type.OriginalDefinition.ContainingNamespace?.ToDisplayString() + "." + type.OriginalDefinition.MetadataName;
            if (type.SpecialType != SpecialType.None && (m.Name == "Equals" || m.Name == "CompareTo" || m.Name == "ToString"))
            {
                return true;
            }
            if (type.OriginalDefinition.SpecialType == SpecialType.System_Nullable_T)
            {
                return true;
            }
            if (m.Name == "Equals" && m.IsStatic && type.SpecialType == SpecialType.System_Object)
            {
                return true;
            }
            if (m.Name == "Contains" && type.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic")
            {
                return true; // (a list passed in: IN)
            } // (a list passed in: IN)
            return TranslatedTypes.Contains(name);
        }

        /// <summary>
        /// First or Last of a database query (CSV1031): the database gives its rows in no order but the one the query
        /// sorts them by, so unless that is by a key (or a unique index), at most one row may match, or rows all alike.
        /// </summary>
        private void DatabaseOrder(IInvocationOperation call, IOperation source, KExpr count)
        {
            if (KernelTypes.Ef == null || DatabaseRoot(call, out _) == null || RelOf(source) is { Ordered: true } or { Alike: true })
            {
                return;
            }
            Emit(KCheck.Of(
                _known == null ? Le(count, KLit.One) : Implies(_known, Le(count, KLit.One)),
                "CSV1031",
                call.Syntax,
                notAssumedAfter: true,
                message: $"'{call.Syntax}' keeps rows by their place in an order the database doesn't fix: order the query by a key " +
                                       "(OrderBy, or ThenBy, ending in the key or a unique index), or show that at most one row matches"));
        }

        /// <summary>
        /// A database query's operator that compares values for equality as the database does (strings by its collation,
        /// rows by every column), not as LINQ's definition says, or RightJoin (EF Core applies the left side's filters after
        /// the join): read as a library call, which says nothing of what it gives.
        /// </summary>
        private bool DatabaseUnknown(IInvocationOperation inv)
        {
            var m = inv.TargetMethod;
            if (!IsQueryableMethod(m) || DatabaseRoot(inv, out _) == null || !IsQueryHandle(inv.Type) && !inv.Type.AllInterfaces.Any(i => i.Name == "IQueryable"))
            {
                return false;
            }
            if (m.Name == "RightJoin")
            {
                return true;
            }
            ITypeSymbol compared = m.Name switch
            {
                "Join" or "LeftJoin" or "GroupJoin" or "GroupBy" => inv.Arguments.FirstOrDefault(a => a.Parameter.Ordinal == 2 || m.Name == "GroupBy" && a.Parameter.Ordinal == 1)?.Value is IOperation key &&
                                                                   PureLambda(key) is var (kb, _, _) ? kb.Type : null,
                "Distinct" or "Union" or "Intersect" or "Except" => ElementOf(inv.Type),
                _ => null,
            };
            return compared != null && !ComparedAlike(compared);
        }

        /// <summary>
        /// Keys the database and .NET compare alike (not nullable ones yet, nor tuples): integers, bool, enums, Guid; strings where it compares them exactly.
        /// </summary>
        private static bool ComparedAlike(ITypeSymbol t) =>
            t != null && (t is INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Nullable_T } n ? ComparedAlike(n.TypeArguments[0]) :
            t.SpecialType == SpecialType.System_String ? KernelTypes.Ef.ExactStrings :
            t.TypeKind == TypeKind.Enum ||
            t.SpecialType is SpecialType.System_Boolean or SpecialType.System_SByte or SpecialType.System_Byte or SpecialType.System_Int16 or
                SpecialType.System_UInt16 or SpecialType.System_Int32 or SpecialType.System_UInt32 or SpecialType.System_Int64 or SpecialType.System_UInt64 ||
            t.ToDisplayString() == "System.Guid");

        /// <summary>May a value of a type hold an entity: be one, or have one in its type arguments or, of the program's or an anonymous type, its members.</summary>
        private static bool MayHold(ITypeSymbol t, ITypeSymbol entity, HashSet<ITypeSymbol> seen = null) => MayHold(t, entity, seen, throughEntities: true);

        /// <summary>
        /// May a query's result of a type have been given one of the query's rows: hold one (MayHold), but for what only
        /// another entity's navigations lead to.
        /// </summary>
        private static bool MayGive(ITypeSymbol t, ITypeSymbol entity) => MayHold(t, entity, null, throughEntities: false);

        private static bool MayHold(ITypeSymbol t, ITypeSymbol entity, HashSet<ITypeSymbol> seen, bool throughEntities)
        {
            seen ??= new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
            return t != null && seen.Add(t) && t switch
            {
                IArrayTypeSymbol a => MayHold(a.ElementType, entity, seen, throughEntities),
                INamedTypeSymbol n => n.SpecialType == SpecialType.System_Object || Inherits(entity, n) || Inherits(n, entity) || entity.AllInterfaces.Any(i => SymbolEqualityComparer.Default.Equals(i.OriginalDefinition, n.OriginalDefinition)) ||
                                      n.TypeArguments.Any(a => MayHold(a, entity, seen, throughEntities)) ||
                                      (throughEntities || KernelTypes.Ef.EntityOf(n) == null) && (n.IsAnonymousType || n.DeclaringSyntaxReferences.Length > 0) && n.GetMembers().Any(m => m switch
                                      {
                                          IFieldSymbol { IsStatic: false } f => MayHold(f.Type, entity, seen, throughEntities),
                                          IPropertySymbol { IsStatic: false } x => MayHold(x.Type, entity, seen, throughEntities),
                                          _ => false,
                                      }) || n.BaseType != null && MayHoldBase(n, entity, seen, throughEntities),
                _ => true,
            };
        }

        private static bool MayHoldBase(INamedTypeSymbol n, ITypeSymbol entity, HashSet<ITypeSymbol> seen, bool throughEntities) =>
            n.DeclaringSyntaxReferences.Length > 0 && n.BaseType.SpecialType is not (SpecialType.System_Object or SpecialType.System_ValueType or SpecialType.System_Enum) && MayHold(n.BaseType, entity, seen, throughEntities);

        /// <summary>The entity of the table a query reads (through its first sources), or null; whether it's read without tracking.</summary>
        /// <summary>
        /// A lambda EF translates to SQL: an expression tree given to a Queryable or EF operator of a database query, or
        /// a lambda in one. It isn't run as C#: a null member there is a null, not a throw. Its translation is checked at
        /// its query (CSV1032).
        /// </summary>
        internal static bool TranslatedToSql(IAnonymousFunctionOperation fn)
        {
            for (IOperation op = fn; op != null; op = op.Parent)
            {
                if (op is IArgumentOperation { Parameter.Type: INamedTypeSymbol { Name: "Expression" } } a && a.Parent is IInvocationOperation inv &&
                    (IsQueryableMethod(inv.TargetMethod) || IsEfMethod(inv.TargetMethod)) && DatabaseRootIn(inv, out _, null) != null)
                {
                    return true;
                }
                // (and the model's, a builder's HasQueryFilter(x => ...), HasIndex(x => ...): EF reads them, never runs them, #129)
                if (op is IArgumentOperation { Parameter.Type: INamedTypeSymbol { Name: "Expression" } } ma && ma.Parent is IInvocationOperation builder &&
                    IsEfMethod(builder.TargetMethod) && builder.TargetMethod.ContainingNamespace?.ToDisplayString() == "Microsoft.EntityFrameworkCore.Metadata.Builders")
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>A lambda of a value converter (HasConversion): EF calls it with a value, never null (unless the converter says ConvertsNulls).</summary>
        internal static bool ConvertsForEf(IAnonymousFunctionOperation fn)
        {
            IOperation op = fn;
            while (op.Parent is IConversionOperation or IDelegateCreationOperation or IParenthesizedOperation)
            {
                op = op.Parent;
            }
            return op.Parent is IArgumentOperation { Parent: IInvocationOperation { TargetMethod.Name: "HasConversion" } inv } && IsEfMethod(inv.TargetMethod);
        }

        private EfModel.Entity DatabaseRoot(IOperation op, out bool noTracking) => DatabaseRootIn(op, out noTracking, _helperArguments);

        /// <summary>The parameters of source helpers read here (HelperSource): the arguments their calls give, which nothing writes.</summary>
        private readonly Dictionary<IParameterSymbol, IOperation> _helperArguments = new Dictionary<IParameterSymbol, IOperation>(SymbolEqualityComparer.Default);

        /// <summary>A source helper's query (SourceHelper), its parameters read as the call's arguments from here on; else null.</summary>
        private IOperation HelperSource(IOperation op)
        {
            // (within one: the query it is given)
            if (op is IParameterReferenceOperation given && IsQueryHandle(given.Type) && _helperArguments.TryGetValue(given.Parameter.OriginalDefinition, out var query))
            {
                return Unconverted(query);
            }
            if (SourceHelper(op) is not IOperation source)
            {
                return null;
            }
            foreach (var a in ((IInvocationOperation)op).Arguments)
            {
                var p = a.Parameter.OriginalDefinition;
                // (a query is read where it runs, after another call's of the same helper maybe: one value for each parameter)
                if (_helperArguments.TryGetValue(p, out var before) && !SameArgument(before, a.Value))
                {
                    throw new NotTranslated($"{((IInvocationOperation)op).TargetMethod.Name}, a query of its arguments, called with different ones in one method");
                }
                _helperArguments[p] = a.Value;
            }
            return source;
        }

        private static bool SameArgument(IOperation a, IOperation b)
        {
            var (x, y) = (Unconverted(a), Unconverted(b));
            return a.Syntax == b.Syntax || (a.ConstantValue.HasValue && b.ConstantValue.HasValue ? Equals(a.ConstantValue.Value, b.ConstantValue.Value)
                : x is IParameterReferenceOperation p && y is IParameterReferenceOperation q ? SymbolEqualityComparer.Default.Equals(p.Parameter, q.Parameter)
                : x is ILocalReferenceOperation l && y is ILocalReferenceOperation m && SymbolEqualityComparer.Default.Equals(l.Local, m.Local));
        }

        /// <summary>An argument that is the same whenever it is read: a constant, or a method's parameter or a local that nothing writes once it has its value.</summary>
        private static bool SteadyArgument(IArgumentOperation a)
        {
            if (a.Value.ConstantValue.HasValue)
            {
                return true;
            }
            ISymbol s = Unconverted(a.Value) switch
            {
                IParameterReferenceOperation { Parameter: { RefKind: RefKind.None } p } => p,
                ILocalReferenceOperation { Local: { RefKind: RefKind.None } l } when Initializer((ILocalReferenceOperation)Unconverted(a.Value)) != null => l,
                _ => null,
            };
            // (not a lambda's parameter, which is another at each call)
            return s?.ContainingSymbol is IMethodSymbol { MethodKind: not MethodKind.AnonymousFunction } m &&
                   m.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is SyntaxNode owner && NeverWrittenIn(owner, s);
        }

        /// <summary>A query written as a helper's argument, the only one its caller gives that helper (a parameter is read as one argument).</summary>
        private static bool QueryArgument(IArgumentOperation a) =>
            IsQueryHandle(a.Parameter.Type) && QueryChain(a.Value) && a.Parent is IInvocationOperation call &&
            call.Syntax.FirstAncestorOrSelf<Microsoft.CodeAnalysis.CSharp.Syntax.MemberDeclarationSyntax>() is { } caller &&
            caller.DescendantNodes().OfType<InvocationExpressionSyntax>().Count(i =>
                (i.Expression is MemberAccessExpressionSyntax by ? by.Name : i.Expression) is SimpleNameSyntax name && name.Identifier.Text == call.TargetMethod.Name) == 1;

        /// <summary>The helpers being read by this thread: one that calls itself is none.</summary>
        [System.ThreadStatic] private static HashSet<IMethodSymbol> _readingHelpers;

        /// <summary>
        /// A source helper's call: a private method of the same type or a static one, given only constants, what its caller
        /// doesn't write (SteadyArgument) and a query (QueryArgument), returning a query in one expression made of
        /// Queryable's and EF's operators on a context's set or on the query given. What it returns; else null.
        /// </summary>
        private static IOperation SourceHelper(IOperation op)
        {
            if (op is not IInvocationOperation call || !call.Arguments.All(a => SteadyArgument(a) || QueryArgument(a)) || call.TargetMethod is not { } m || m.Parameters.Any(p => p.RefKind != RefKind.None) || !IsQueryHandle(m.ReturnType) ||
                !(m.DeclaredAccessibility == Accessibility.Private || m.IsStatic) || m.MethodKind != MethodKind.Ordinary || m.IsVirtual || m.IsAbstract || m.IsOverride || m.IsGenericMethod ||
                m.IsAsync || !(m.IsStatic || call.Instance is IInstanceReferenceOperation) || m.DeclaringSyntaxReferences.Length != 1 ||
                m.DeclaringSyntaxReferences[0].GetSyntax() is not Microsoft.CodeAnalysis.CSharp.Syntax.MethodDeclarationSyntax decl ||
                KernelTypes.Compilation.ModelOf(decl.SyntaxTree).GetOperation(decl) is not IMethodBodyOperation body ||
                (body.ExpressionBody ?? body.BlockBody) is not { Operations: [IReturnOperation { ReturnedValue: { } value }] })
            {
                return null;
            }
            _readingHelpers ??= new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            if (!_readingHelpers.Add(m))
            {
                return null;
            }
            try
            {
                return QueryChain(value) ? Unconverted(value) : null;
            }
            finally
            {
                _readingHelpers.Remove(m);
            }
        }

        private static EfModel.Entity DatabaseRootIn(IOperation op, out bool noTracking, Dictionary<IParameterSymbol, IOperation> queryArgs)
        {
            noTracking = false;
            for (int depth = 0; depth < 64 && op != null; depth++)
            {
                op = Unconverted(op);
                switch (op)
                {
                    case IPropertyReferenceOperation pr when DbSetEntity(pr.Type) is EfModel.Entity e:
                        return e;
                    case IInvocationOperation set when set.TargetMethod.Name == "Set" && DbSetEntity(set.Type) is EfModel.Entity se:
                        return se;
                    // (an inlined helper's query parameter: the caller's argument)
                    case IParameterReferenceOperation qp when queryArgs != null && queryArgs.TryGetValue(qp.Parameter.OriginalDefinition, out var qa):
                        op = qa;
                        continue;
                    case IInvocationOperation sh when SourceHelper(sh) is IOperation shv:
                        // (its parameters: what this call gives)
                        if (sh.Arguments.Length > 0)
                        {
                            queryArgs = queryArgs == null ? new Dictionary<IParameterSymbol, IOperation>(SymbolEqualityComparer.Default) : new Dictionary<IParameterSymbol, IOperation>(queryArgs, SymbolEqualityComparer.Default);
                            foreach (var a in sh.Arguments)
                            {
                                queryArgs[a.Parameter.OriginalDefinition] = a.Value;
                            }
                        }
                        op = shv;
                        continue;
                    case IInvocationOperation kc when KeptQuery(kc) is QueryOrigin ko:
                        noTracking |= !ko.Tracks;
                        return ko.Entity;
                    case IInvocationOperation c:
                        if (c.TargetMethod.Name is "AsNoTracking" or "AsNoTrackingWithIdentityResolution")
                        {
                            noTracking = true;
                        }
                        op = c.Instance ?? c.Arguments.OrderBy(a => a.Parameter.Ordinal).FirstOrDefault()?.Value;
                        continue;
                    // (either branch's table, where both read the same)
                    case IConditionalOperation cond:
                    {
                        var e = DatabaseRootIn(cond.WhenTrue, out bool t, queryArgs);
                        var f = DatabaseRootIn(cond.WhenFalse, out bool u, queryArgs);
                        noTracking |= t && u;
                        return e != null && e == f ? e : null;
                    }
                    // (a local only its declaration sets: its initializer's)
                    case ILocalReferenceOperation l when Initializer(l) is IOperation init:
                        op = init;
                        continue;
                    case ILocalReferenceOperation kl when KeptQuery(kl) is QueryOrigin kept:
                        noTracking |= !kept.Tracks;
                        return kept.Entity;
                    default:
                        return null;
                }
            }
            return null;
        }

        /// <summary>The value a local is declared with, where nothing else writes it (no assignment, no ref or out); else null.</summary>
        private static IOperation Initializer(ILocalReferenceOperation l)
        {
            if (l.Local.IsRef || l.Local.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is not Microsoft.CodeAnalysis.CSharp.Syntax.VariableDeclaratorSyntax declarator)
            {
                return null;
            }
            // (a reference of the control flow graph's has no model of its own: its tree's)
            var model = l.SemanticModel ?? KernelTypes.Compilation.ModelOf(declarator.SyntaxTree);
            if (model.GetOperation(declarator) is not IVariableDeclaratorOperation { Initializer.Value: { } value })
            {
                return null;
            }
            // (the method's, lambdas in it included)
            if (l.Local.ContainingSymbol?.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is not SyntaxNode body ||
                body.SyntaxTree != declarator.SyntaxTree || model.GetOperation(body) is not IOperation root)
            {
                return null;
            }
            bool written = root.Descendants().Any(o =>
                o is IAssignmentOperation { Target: ILocalReferenceOperation t } && SymbolEqualityComparer.Default.Equals(t.Local, l.Local) ||
                o is IArgumentOperation { Parameter.RefKind: RefKind.Ref or RefKind.Out, Value: ILocalReferenceOperation r } && SymbolEqualityComparer.Default.Equals(r.Local, l.Local) ||
                o is IDeconstructionAssignmentOperation d && d.Target.Descendants().OfType<ILocalReferenceOperation>().Any(r2 => SymbolEqualityComparer.Default.Equals(r2.Local, l.Local)));
            return written ? null : value;
        }

        /// <summary>Why a lambda the database runs isn't translated yet: CSV1032's check, strings, SQL's nulls.</summary>
        private string DatabaseLambdaNotYet(IAnonymousFunctionOperation fn, bool projection)
        {
            return null;
        }

        /// <summary>The properties Lowering.EfTracker reads: Database and ChangeTracker where their calls are its, CurrentTransaction, an entry's State.</summary>
        private bool TrackerProperty(IPropertyReferenceOperation pr)
        {
            switch (pr.Property.Name)
            {
                case "Database" or "ChangeTracker" when KernelTypes.Ef.IsContextType(pr.Instance.Type):
                    return pr.Parent is IInvocationOperation inv && inv.Instance == pr && EfTrackerOp(inv) == null ||
                           pr.Parent is IPropertyReferenceOperation { Property.Name: "CurrentTransaction" };
                // (EF's own model, an object of the library's: its members are library calls)
                case "Model" when KernelTypes.Ef.IsContextType(pr.Instance.Type):
                    return true;
                case "CurrentTransaction":
                    return Unconverted(pr.Instance) is IPropertyReferenceOperation { Property.Name: "Database", Instance: { } db } && KernelTypes.Ef.IsContextType(db.Type);
                // (an entry's: Lowering.EfEntries')
                case "State" or "CurrentValue" or "OriginalValue":
                    return IsEntryType(pr.Instance.Type);
                case "Entity":
                    return IsEntryType(pr.Instance.Type) && !IsPropertyEntry(pr.Instance.Type);
                case "IsModified":
                    return IsPropertyEntry(pr.Instance.Type);
                // (an entry's values: one by a constant name, cast to its type or set; or SetValues)
                case "CurrentValues" or "OriginalValues" when EntryValues(pr) != null:
                    return pr.Parent is IPropertyReferenceOperation { Property.IsIndexer: true } by && TrackerProperty(by) ||
                           pr.Parent is IInvocationOperation call && call.Instance == pr && EfTrackerOp(call) == null;
                case "this[]" when NamedValue(pr) != null:
                    return pr.Parent is IConversionOperation || pr.Parent is ISimpleAssignmentOperation set && set.Target == pr;
                // (a local view, read by LINQ or for its Count)
                case "Local" when DbSetEntity(pr.Instance.Type) != null:
                {
                    IOperation up = pr.Parent;
                    while (up is IConversionOperation)
                    {
                        up = up.Parent;
                    }
                    return up is IPropertyReferenceOperation { Property.Name: "Count" } || up is IArgumentOperation { Parent: IInvocationOperation q } && IsEnumerableCall(q.TargetMethod);
                }
                case "Count" when IsLocalView(pr.Instance):
                    return true;
                default:
                    return false;
            }
        }

        /// <summary>Calls of Queryable's and EF's operators down to a context's set (its lambdas aside): nothing else runs.</summary>
        private static bool QueryChain(IOperation op)
        {
            op = Unconverted(op);
            switch (op)
            {
                case IInvocationOperation sh when SourceHelper(sh) != null:
                    return true;
                // (the query a helper being read is given)
                case IParameterReferenceOperation { Parameter: { ContainingSymbol: IMethodSymbol helper } given } when IsQueryHandle(given.Type):
                    return _readingHelpers?.Contains(helper.OriginalDefinition) == true && NeverWrittenIn(helper.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax(), given);
                case IPropertyReferenceOperation pr when DbSetEntity(pr.Type) != null:
                    return pr.Instance is IInstanceReferenceOperation or IParameterReferenceOperation or ILocalReferenceOperation or IFieldReferenceOperation;
                case IInvocationOperation set when set.TargetMethod.Name == "Set" && DbSetEntity(set.Type) != null:
                    return set.Instance is null or IInstanceReferenceOperation or IParameterReferenceOperation or ILocalReferenceOperation or IFieldReferenceOperation;
                case IInvocationOperation c when IsQueryableMethod(c.TargetMethod) || IsEfMethod(c.TargetMethod):
                    var args = c.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
                    return args.Count > 0 && QueryChain(args[0].Value) &&
                           args.Skip(1).All(a => Unconverted(a.Value) is IAnonymousFunctionOperation or IFlowAnonymousFunctionOperation or IDelegateCreationOperation || a.Value.ConstantValue.HasValue ||
                                                 Unconverted(a.Value) is IParameterReferenceOperation or ILocalReferenceOperation || QueryChain(a.Value));
                default:
                    return false;
            }
        }

        /// <summary>The parameters of a compiled query's lambda being read at its call: locals q$name, its arguments.</summary>
        private readonly HashSet<IParameterSymbol> _compiledParams = new HashSet<IParameterSymbol>(SymbolEqualityComparer.Default);

        /// <summary>
        /// A compiled query (a static readonly field made by EF.CompileQuery, in this file) that gives a value (First,
        /// Single, Count, Any...) called: the query its lambda writes, on the arguments, read at the call.
        /// Null for any other call.
        /// </summary>
        private KExpr CompiledQueryCall(IInvocationOperation call)
        {
            if (KernelTypes.Ef == null || call.TargetMethod.MethodKind != MethodKind.DelegateInvoke || !(Unconverted(call.Instance) is IFieldReferenceOperation fr) ||
                !fr.Field.IsStatic || !fr.Field.IsReadOnly)
            {
                return null;
            }
            var declarator = fr.Field.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() as Microsoft.CodeAnalysis.CSharp.Syntax.VariableDeclaratorSyntax;
            if (declarator?.Initializer?.Value is not Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionSyntax init || init.SyntaxTree != _decl.SyntaxTree)
            {
                return null;
            }
            if (!(OperationAt(init) is IInvocationOperation compile) || compile.TargetMethod.Name != "CompileQuery" || compile.TargetMethod.ContainingType?.Name != "EF" ||
                !IsEfMethod(compile.TargetMethod) || compile.Arguments.Length != 1)
            {
                return null;
            }
            var lambda = Unconverted(compile.Arguments[0].Value) is IDelegateCreationOperation dc ? dc.Target as IAnonymousFunctionOperation : Unconverted(compile.Arguments[0].Value) as IAnonymousFunctionOperation;
            if (lambda == null || lambda.Body.Operations.Length != 1 || !(lambda.Body.Operations[0] is IReturnOperation { ReturnedValue: { } body }) ||
                !(Unconverted(body) is IInvocationOperation query) || IsQueryHandle(query.Type) || query.Type.AllInterfaces.Any(i => i.Name == "IEnumerable"))
            {
                return null;
            }
            // (what isn't translated yet, in it)
            foreach (var op in lambda.Body.DescendantsAndSelf())
            {
                if (op is IInvocationOperation inv && (EfTrackerOp(inv) ?? EfQueryNotYet(inv)) is string why)
                {
                    throw new NotTranslated(why + ", in a compiled query");
                }
            }
            var args = call.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            if (args.Count != lambda.Symbol.Parameters.Length)
            {
                return null;
            }
            for (int k = 0; k < args.Count; k++)
            {
                var p = lambda.Symbol.Parameters[k];
                var local = Declare("q$" + p.Name, p.Type);
                Emit(KAssign.Of(local, Expr(args[k].Value)));
                _compiledParams.Add(p);
            }
            try
            {
                return Linq(query);
            }
            finally
            {
                foreach (var p in lambda.Symbol.Parameters)
                {
                    _compiledParams.Remove(p);
                }
            }
        }

        /// <summary>
        /// A compiled query of a sequence (EF.CompileQuery's lambda giving IEnumerable or IQueryable), called: a library
        /// call, which says nothing of the rows it gives. Its arguments read; null for any other source.
        /// </summary>
        private LSeq CompiledSequence(IOperation src)
        {
            if (KernelTypes.Ef == null || !(Unconverted(src) is IInvocationOperation call) || call.TargetMethod.MethodKind != MethodKind.DelegateInvoke ||
                !(Unconverted(call.Instance) is IFieldReferenceOperation fr) || !fr.Field.IsStatic || !fr.Field.IsReadOnly)
            {
                return null;
            }
            var declarator = fr.Field.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() as Microsoft.CodeAnalysis.CSharp.Syntax.VariableDeclaratorSyntax;
            if (declarator?.Initializer?.Value is not Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionSyntax init ||
                !(_model.Compilation.ModelOf(init.SyntaxTree).GetOperation(init) is IInvocationOperation compile) ||
                compile.TargetMethod.Name != "CompileQuery" || compile.TargetMethod.ContainingType?.Name != "EF" || !IsEfMethod(compile.TargetMethod))
            {
                return null;
            }
            var elem = ElementOf(call.Type);
            if (elem == null || !InSubset(elem))
            {
                return null;
            }
            foreach (var a in call.Arguments.OrderBy(a => a.Parameter.Ordinal))
            {
                var v = Expr(a.Value);
                if (KernelTypes.Ef.IsContextType(a.Value.Type))
                {
                    Emit(KCheck.Of(NotNull(v), "CSV1013", a.Value.Syntax, $"'{a.Value.Syntax}' might be null in '{call.Syntax}'"));
                }
            }
            return SomeOf(elem, call.Syntax);
        }

        /// <summary>A context, or what EF's tracker hangs on one: a DbSet, its Database, ChangeTracker, an entry, a transaction, a factory.</summary>
        private static bool TrackerReceiver(ITypeSymbol t) =>
            t != null && (KernelTypes.Ef.IsContextType(t) || t is INamedTypeSymbol { Name: "DbSet" or "DatabaseFacade" or "ChangeTracker" or "PropertyValues" or "ReferenceEntry" or "CollectionEntry" or "EntityEntry" or "PropertyEntry" or "IDbContextTransaction" or "IDbContextFactory" } ||
                          t.AllInterfaces.Any(i => i.Name is "IDbContextTransaction" or "IDbContextFactory"));

        /// <summary>Why an EF call isn't translated yet, or null: a query's (Lowering.Linq), ctx.Set&lt;T&gt;(), a context's disposal, the model's configuration.</summary>
        private string EfTrackerOp(IInvocationOperation inv)
        {
            var m = inv.TargetMethod;
            var name = m.Name.EndsWith("Async") ? m.Name.Substring(0, m.Name.Length - "Async".Length) : m.Name;
            var receiverOp = inv.Instance ?? (m.IsExtensionMethod || m.ReducedFrom != null ? inv.Arguments.OrderBy(a => a.Parameter.Ordinal).FirstOrDefault()?.Value : null);
            var receiver = receiverOp == null ? null : Unconverted(receiverOp).Type;
            int given = inv.Arguments.Count(a => !IsToken(a.Parameter.Type) && a.ArgumentKind == ArgumentKind.Explicit);
            // (SQL written as text isn't read: rejected, wherever it is called)
            if (IsEfMethod(m) && (name.StartsWith("FromSql", System.StringComparison.Ordinal) || name.StartsWith("SqlQuery", System.StringComparison.Ordinal) || name.StartsWith("ExecuteSql", System.StringComparison.Ordinal)))
            {
                return $"EF's {m.Name}, raw SQL: the verifier doesn't read SQL, so what it gives or changes can't be checked. Write it in LINQ (or ExecuteUpdate, ExecuteDelete), " +
                       "or call it in a [Trusted] method whose contract says what it does";
            }
            // (the tracker's, Lowering.EfTracker)
            if (name is "ExecuteUpdate" or "ExecuteDelete" && IsEfMethod(m))
            {
                return RootTable(receiverOp) != null ? null : "EF's " + m.Name;
            }
            if (EfAsyncTwin(m) != null)
            {
                return null;
            }
            if (!TrackerReceiver(receiver) || !(IsEfMethod(m) || KernelTypes.Ef.IsContextType(m.ContainingType) || IsTransactionType(m.ContainingType)))
            {
                return null;
            }
            if (m.Name == "Set" && inv.Arguments.Length == 0 && KernelTypes.Ef.IsContextType(receiver))
            {
                return null;
            }
            if (m.Name is "Dispose" or "DisposeAsync" && KernelTypes.Ef.IsContextType(receiver))
            {
                return null;
            }
            // (a context's OnModelCreating, OnConfiguring or ConfigureConventions calling its base's, a library context's:
            // the library's part of the model and the options, which EF's own model has; nothing of the program's state)
            if (m.Name is "OnModelCreating" or "OnConfiguring" or "ConfigureConventions" && inv.Instance is IInstanceReferenceOperation &&
                _m != null && _m.Name == m.Name && _m.IsOverride)
            {
                return null;
            }
            // (a context's constructor calling DbContext's, or a library context's: IdentityDbContext's)
            if (IsLibraryContextsConstructor(inv))
            {
                return null;
            }
            // (a query's operators on a DbSet: AsNoTracking, Include, Where... are the query's)
            if (receiver is INamedTypeSymbol { Name: "DbSet" } && (m.ReducedFrom ?? m).IsExtensionMethod &&
                (IsQueryHandle(inv.Type) || inv.Type.AllInterfaces.Any(i => i.Name == "IQueryable" && i.ContainingNamespace?.ToDisplayString() == "System.Linq")))
            {
                return null;
            }
            var r = SetKept(Unconverted(receiverOp));
            bool onContext = KernelTypes.Ef.IsContextType(receiver) || AnySet(r) != null && name != "Find" ||
                             receiver is INamedTypeSymbol { Name: "DbSet" } && TableOf(r) is DbTable t && !t.NoTracking && !t.IgnoreFilters && (r is IPropertyReferenceOperation || r is IInvocationOperation { TargetMethod.Name: "Set" });
            switch (name)
            {
                // (the set itself, as a query)
                case "AsQueryable" when receiver is INamedTypeSymbol { Name: "DbSet" } && given == 0:
                case "Add" or "Attach" or "Update" or "Remove" when onContext && given == 1:
                case "AddRange" or "RemoveRange" when onContext && given == 1 && Discarded(inv):
                case "SaveChanges" when onContext && (given == 0 || given == 1 && m.Parameters[0].Type.SpecialType == SpecialType.System_Boolean):
                case "Find" when onContext && receiver is INamedTypeSymbol { Name: "DbSet" } && (!m.Name.EndsWith("Async") || AwaitedHere(inv)):
                    return null;
                // (entries: Lowering.EfEntries' values, which say where one is used another way)
                case "Entry" when KernelTypes.Ef.IsContextType(receiver) && given == 1:
                case "Property" when IsEntryType(receiver) && given == 1:
                case "Reload" when IsEntryType(receiver) && Discarded(inv):
                    return null;
                // (a reference loaded, its task given on too)
                case "Reference" when inv.Parent is IInvocationOperation load && ReferenceLoaded(load) != null:
                case "Collection" or "Reference" when inv.Parent is IInvocationOperation loads && NavigationLoaded(loads) != null:
                case "Load" when NavigationLoaded(inv) != null && (m.Name == "LoadAsync" || Discarded(inv)):
                case "Load" when ReferenceLoaded(inv) != null && (m.Name == "LoadAsync" || Discarded(inv)):
                case "GetValue" when NamedValue(inv) != null:
                case "ToObject" when given == 0 && EntryValues(inv.Instance) != null:
                case "SetValues" when given == 1 && Discarded(inv) && EntryValues(inv.Instance) is (_, true) && m.Parameters[0].Type.SpecialType == SpecialType.System_Object:
                    return null;
                case "HasChanges" when NothingUnsaved(inv.Parent) != null:
                case "BeginTransaction" when r is IPropertyReferenceOperation { Property.Name: "Database", Instance: { } db } && KernelTypes.Ef.IsContextType(db.Type) && given == 0:
                case "Clear" when r is IPropertyReferenceOperation { Property.Name: "ChangeTracker", Instance: { } db2 } && KernelTypes.Ef.IsContextType(db2.Type) && given == 0:
                    return null;
                case "Commit" or "Rollback" or "Dispose" when IsTransactionType(receiver) && given == 0:
                // (the rows of an entry's navigation, a query: Entry(o).Collection(...).Query())
                case "Query" when NavigationQuery(inv) != null:
                case "Collection" or "Reference" when inv.Parent is IInvocationOperation ofNavigation && NavigationQuery(ofNavigation) != null:
                case "CreateDbContext" when IsEfFactory(receiver) && given == 0:
                    return null;
            }
            return "EF's " + m.Name;
        }

        /// <summary>A call whose value isn't used (awaited or not).</summary>
        private static bool IsLibraryContextsConstructor(IInvocationOperation inv) =>
            inv.TargetMethod is { MethodKind: MethodKind.Constructor, ContainingType: { } t } && inv.Instance is IInstanceReferenceOperation &&
            t.DeclaringSyntaxReferences.Length == 0 && KernelTypes.Ef?.IsContextType(t) == true;

        private static bool AwaitedHere(IOperation op)
        {
            var p = op.Parent;
            while (p is IConversionOperation || p is IInvocationOperation { TargetMethod.Name: "ConfigureAwait" })
            {
                p = p.Parent;
            }
            return p is IAwaitOperation;
        }

        private static bool Discarded(IOperation op)
        {
            var p = op.Parent;
            while (p is IConversionOperation || p is IAwaitOperation || p is IInvocationOperation { TargetMethod.Name: "ConfigureAwait" })
            {
                p = p.Parent;
            }
            return p is IExpressionStatementOperation;
        }


        /// <summary>Two rows' values of a column the same, as the database compares them (strings by its collation).</summary>
        private KExpr SameColumn(IPropertySymbol p, KExpr a, KExpr b)
        {
            if (!IsString(p.Type))
            {
                return Eq(a, b);
            }
            _inDatabase++;
            try
            {
                return StringEqual(a, b);
            }
            finally
            {
                _inDatabase--;
            }
        }

        /// <summary>
        /// The entity whose values a comparison in a database query's lambda is of, or null: the database compares two by
        /// their keys, whatever instances they are, and whatever == the class has.
        /// </summary>
        private EfModel.Entity ComparedByKey(ITypeSymbol t) => _inDatabase > 0 && t != null ? KernelTypes.Ef?.EntityOf(t) : null;

        private EfModel.Entity ComparedByKey(Operator b) =>
            b.OperatorKind is BinaryOperatorKind.Equals or BinaryOperatorKind.NotEquals ? ComparedByKey(Unconverted(b.LeftOperand).Type) ?? ComparedByKey(Unconverted(b.RightOperand).Type) : null;

        /// <summary>Two entities the same, as the database compares them: both none, or of one key (not known, of a key that isn't the class's properties).</summary>
        private KExpr SameByKey(KExpr a, KExpr b, EfModel.Entity e)
        {
            foreach (var p in e.Key.Where(IsField))
            {
                _p.AddField(p.OriginalDefinition);
            }
            var alike = e.Key.Count > 0 && e.Key.All(IsField) ? AndAll(e.Key.Select(p => SameColumn(p, Column(p, a), Column(p, b)))) : Sel(new KVar(LinqMap("[Ref][Ref]bool")), a, b);
            return Ite(OrElse(IsNull(a), IsNull(b)), AndAlso(IsNull(a), IsNull(b)), alike);
        }

        /// <summary>The navigations the database goes by, of each query (its _dbNamed): the row each leads to from a row.</summary>
        private readonly Dictionary<(HashSet<ISymbol> query, string nav), KVar> _navigationMaps = new Dictionary<(HashSet<ISymbol>, string), KVar>();

        private KVar NavigationMap(IPropertySymbol nav)
        {
            var key = (_dbNamed, nav.OriginalDefinition.ToDisplayString());
            if (!_navigationMaps.TryGetValue(key, out var map))
            {
                _navigationMaps[key] = map = new KVar(LinqMap("[Ref]Ref"));
            }
            return map;
        }

        /// <summary>
        /// A navigation a query's lambda goes by, of a row the query gives as an object: where the database's foreign key
        /// leads, not what the object made of the row holds (null, of one not included). Null for any other read.
        /// </summary>
        private KExpr DatabaseNavigation(IPropertyReferenceOperation read, System.Func<IOperation, KExpr> value)
        {
            if (_inDatabase == 0 || _dbNamed == null || read.Instance == null || KernelTypes.Ef?.EntityOf(read.Instance.Type) is not { } entity ||
                !entity.References.Concat(entity.Collections).Any(n => SymbolEqualityComparer.Default.Equals(n.OriginalDefinition, read.Property.OriginalDefinition)) ||
                _dbResult != null && !MayGive(_dbResult, entity.Type))
            {
                return null;
            }
            // (of an object the query captures, the program's value is sent)
            var of = Unconverted(read.Instance);
            while (of is IPropertyReferenceOperation { Instance: { } inner })
            {
                of = Unconverted(inner);
            }
            return of is IParameterReferenceOperation { Parameter.ContainingSymbol: IMethodSymbol { MethodKind: MethodKind.AnonymousFunction } } ? Sel(NavigationMap(read.Property), value(read.Instance)) : null;
        }

        /// <summary>A column of a row: the entity's property, as a field.</summary>
        private KExpr Column(IPropertySymbol p, KExpr row) => Held(p,
            new KField
            {
                Field = p.OriginalDefinition,
                Instance = row,
                OnThis = false,
                At = _decl,
                InstanceAt = _decl,
            });

        /// <summary>A column of a row, as mathematics: its map's value, where a map or a quantifier holds it.</summary>
        private static KExpr ColumnOf(IPropertySymbol p, KExpr row) => Held(p, Sel(FieldMap(p.OriginalDefinition), row));

        /// <summary>What a column's field holds, as the entity has it: a generic base's (Keyed&lt;TKey&gt;.Id) holds a box.</summary>
        private static KExpr Held(IPropertySymbol p, KExpr stored) => Unbox(stored, FieldType(p), p.Type);

        /// <summary>A value of a column, as its field holds it.</summary>
        private static KExpr ToHold(IPropertySymbol p, KExpr value) => Box(value, FieldType(p), p.Type);

        /// <summary>
        /// Is y an entity that has the column with this type? Any object where the field is of one type; a generic base's
        /// field is every instantiation's, and what is written of one leaves the others'. (Any object too where no entity
        /// is found to have it: then nothing is known of whose it is.)
        /// </summary>
        private static KExpr HasColumn(IPropertySymbol p, KExpr y)
        {
            if (SymbolEqualityComparer.Default.Equals(FieldType(p), p.Type))
            {
                return KLit.True;
            }
            var having = KernelTypes.Ef.Entities.Where(e => EfModel.PropertiesOf(e.Type).Contains(p, SymbolEqualityComparer.Default)).ToList();
            return having.Count == 0 ? KLit.True : OrAny(having.Select(e => Isa(y, e)));
        }
    }
}
