using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// The relational type of a database query: of the rows of one table, through operators that keep or drop rows and
    /// map each to one value, which columns identify a row (its keys), which a filter fixes, and what order the rows
    /// are in. Keys follow the standard derivation of unique keys: a table's are its key and unique indexes, and those
    /// of what a one-to-one navigation leads to; a filter that fixes every column of a key keeps one row at most; a
    /// projection keeps the rows, one to one, in their order. Columns are paths of property names from the table's
    /// row; a projection's members are read back to them.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>
        /// A column of a relation's rows, as it is read from a row: through these navigations, by its name last
        /// (no names: the row itself).
        /// </summary>
        private sealed class ColumnPath : System.IEquatable<ColumnPath>
        {
            public static readonly ColumnPath Row = new ColumnPath(System.Array.Empty<string>());

            public readonly IReadOnlyList<string> Names;

            private ColumnPath(IEnumerable<string> names)
            {
                Names = names.ToArray();
            }

            public bool IsRow => Names.Count == 0;

            public ColumnPath Then(string name) => new ColumnPath(Names.Append(name));

            public ColumnPath Then(IEnumerable<string> names) => new ColumnPath(Names.Concat(names));

            /// <summary>What of a path comes after this one, where it starts with this one; else null.</summary>
            public IReadOnlyList<string> RestOf(ColumnPath whole) =>
                whole.Names.Count >= Names.Count && Names.SequenceEqual(whole.Names.Take(Names.Count)) ? whole.Names.Skip(Names.Count).ToArray() : null;

            public bool Equals(ColumnPath other) => other != null && Names.SequenceEqual(other.Names);

            public override bool Equals(object other) => Equals(other as ColumnPath);

            public override int GetHashCode() => Names.Aggregate(17, (h, n) => unchecked(h * 31 + System.StringComparer.Ordinal.GetHashCode(n)));

            public override string ToString() => string.Join(".", Names);
        }

        private sealed class RelKey
        {
            public HashSet<ColumnPath> Columns;
            /// <summary>Every column NOT NULL, of the row itself: no two rows tie in an order by them.</summary>
            public bool Total;
            /// <summary>
            /// Of a unique index with a filter: a key only among the rows that hold these values in these columns, or
            /// don't (EfModel.Entity.KeysAmong). Empty: a key of all the rows.
            /// </summary>
            public List<(ColumnPath column, EfRuntimeModel.StoredValue value, bool holds)> Among = new List<(ColumnPath, EfRuntimeModel.StoredValue, bool)>();
        }

        private sealed class Rel
        {
            public EfModel.Entity Table;
            public List<RelKey> Keys;
            public HashSet<ColumnPath> Constant = new HashSet<ColumnPath>();
            /// <summary>
            /// What each constant column is fixed to (a bool column the predicate has as a conjunct, C or !C: Truth), and
            /// what a predicate says a column is not (C != v).
            /// </summary>
            public Dictionary<ColumnPath, IOperation> Fixed = new Dictionary<ColumnPath, IOperation>();
            public Dictionary<ColumnPath, bool> Truth = new Dictionary<ColumnPath, bool>();
            public List<(ColumnPath column, IOperation value)> Not = new List<(ColumnPath, IOperation)>();
            /// <summary>The columns the rows are sorted by, outermost first (null: an order the database doesn't fix).</summary>
            public List<ColumnPath> Order;
            /// <summary>Of a projection: each member's column (or the row itself); null: the rows are the table's.</summary>
            public Dictionary<string, ColumnPath> Projection;
            /// <summary>Of a projection whose value is a column or the row: that; else null.</summary>
            public ColumnPath ProjectedValue;
            public bool Projected;
            /// <summary>Of a projection to a column or an anonymous type: every part of it is a column, in Projection or ProjectedValue.</summary>
            public bool OfColumns;

            /// <summary>
            /// All its rows are alike: each part of the projection is a value of one row, a key of which is fixed. So
            /// which of them is first doesn't matter.
            /// </summary>
            public bool Alike => OfColumns && Closure() is var known &&
                (ProjectedValue != null ? new[] { ProjectedValue } : Projection.Values.AsEnumerable()).All(c => ColumnAt(Table, c) is { Scalar: true } &&
                    ColumnPath.Row.Then(c.Names.Take(c.Names.Count - 1)) is var row && EntityAt(Table, row.Names) is { } entity &&
                    KeysOf(entity, row, OwnKeysOnly, false, filtered: false).Any(k => k.Among.Count == 0 && k.Columns.IsSubsetOf(known)));

            public bool AtMostOne => Closure() is var known && Keys.Any(k => k.Among.Count == 0 && k.Columns.IsSubsetOf(known));

            /// <summary>
            /// The columns fixed, and those they fix: a key of the row a reference navigation leads to, fixed, fixes the
            /// foreign key that names that row (the closure of the columns under those functional dependencies).
            /// </summary>
            private HashSet<ColumnPath> Closure()
            {
                var known = new HashSet<ColumnPath>(Constant);
                for (bool grown = true; grown;)
                {
                    grown = false;
                    foreach (var row in known.SelectMany(c => Enumerable.Range(0, c.Names.Count).Select(n => ColumnPath.Row.Then(c.Names.Take(n)))).Distinct().ToList())
                    {
                        if (EntityAt(Table, row.Names) is not { } entity)
                        {
                            continue;
                        }
                        foreach (var (nav, columns) in ReferencesOf(entity))
                        {
                            var foreign = columns.Select(row.Then).ToList();
                            if (!foreign.All(known.Contains) && KernelTypes.Ef.EntityOf(nav.Type) is { } to &&
                                KeysOf(to, row.Then(nav.Name), OwnKeysOnly, false, filtered: false).Any(k => k.Among.Count == 0 && k.Columns.IsSubsetOf(known)))
                            {
                                known.UnionWith(foreign);
                                grown = true;
                            }
                        }
                    }
                }
                return known;
            }
            public bool Ordered => Order != null && Keys.Any(k => k.Among.Count == 0 && k.Total && k.Columns.IsSubsetOf(Order));

            public Rel Copy() => new Rel
            {
                Table = Table,
                Keys = Keys,
                Constant = new HashSet<ColumnPath>(Constant),
                Fixed = new Dictionary<ColumnPath, IOperation>(Fixed),
                Truth = new Dictionary<ColumnPath, bool>(Truth),
                Not = Not.ToList(),
                Order = Order?.ToList(),
                Projection = Projection,
                ProjectedValue = ProjectedValue,
                Projected = Projected,
                OfColumns = OfColumns,
            };
        }

        /// <summary>The relational type of a database query, or null where it isn't one table's rows through such operators.</summary>
        private Rel RelOf(IOperation op)
        {
            for (int depth = 0; depth < 64 && op != null; depth++)
            {
                op = Unconverted(op);
                switch (op)
                {
                    case IPropertyReferenceOperation pr when DbSetEntity(pr.Type) is EfModel.Entity e:
                        return Scan(e);
                    case IInvocationOperation set when set.TargetMethod.Name == "Set" && DbSetEntity(set.Type) is EfModel.Entity se:
                        return Scan(se);
                    // (one of two: what they agree on, below)
                    case ILocalReferenceOperation l when Initializer(l) is IOperation init && Unconverted(init) is not (IConditionalOperation or ISwitchExpressionOperation):
                        op = init;
                        continue;
                    case ILocalReferenceOperation or IInvocationOperation when SourceHelper(op) == null && KeptQuery(op) is QueryOrigin kept:
                        return new Rel { Table = kept.Entity, Keys = KeysOf(kept.Entity, ColumnPath.Row, 0, true, filtered: !kept.IgnoreFilters).ToList() };
                    case IFlowCaptureReferenceOperation c when _captured.TryGetValue(c.Id, out var cv):
                        op = cv;
                        continue;
                    case IInvocationOperation or IParameterReferenceOperation when HelperSource(op) is IOperation helped:
                        op = helped;
                        continue;
                    case IInvocationOperation c when (IsQueryableMethod(c.TargetMethod) || IsEfMethod(c.TargetMethod)) && c.Arguments.Length > 0:
                        return Step(c);
                    default:
                        return null;
                }
            }
            return null;
        }

        private static Rel Scan(EfModel.Entity e) => new Rel { Table = e, Keys = KeysOf(e, ColumnPath.Row, 0, true, filtered: true).ToList() };

        /// <summary>
        /// An entity's keys, as paths from its row. Its own: its key, alternate keys and unique indexes, by their columns,
        /// shadow ones too. A key that holds a reference navigation's foreign key is also one with that foreign key
        /// replaced by any key of the row it leads to (the foreign key names that row, and each of its keys names it).
        /// And of each one-to-one navigation, the keys of the entity it leads to (a row of either end has one row of the
        /// other at most). Those through a navigation, and a nullable column's, identify a row only where they aren't
        /// null.
        /// </summary>
        private static IEnumerable<RelKey> KeysOf(EfModel.Entity e, ColumnPath prefix, int depth, bool total, bool filtered)
        {
            // (filtered: of the rows the query filters keep, where a unique index is one only among those)
            var own = e.KeyColumns != null
                ? e.KeyColumns.Where(k => filtered || !k.whereFiltered).Select(k => k.columns).ToList()
                : e.Identifying.Concat(filtered ? e.UniqueWhereFiltered : Enumerable.Empty<List<IPropertySymbol>>()).Where(s => s.Count > 0).Select(s => s.Select(p => p.Name).ToList()).ToList();
            foreach (var key in own)
            {
                yield return new RelKey { Columns = key.Select(c => prefix.Then(c)).ToHashSet(), Total = total && key.All(c => ColumnNamed(e, c) is { NotNull: true }) };
            }
            // (and its unique indexes that are keys among the rows their filters keep)
            foreach (var (columns, among, whereFiltered) in e.KeysAmong.Where(k => filtered || !k.whereFiltered))
            {
                yield return new RelKey { Columns = columns.Select(c => prefix.Then(c)).ToHashSet(), Total = false, Among = among.Select(u => (prefix.Then(u.column), u.value, u.holds)).ToList() };
            }
            if (depth >= OwnKeysOnly)
            {
                yield break;
            }
            foreach (var (nav, columns) in ReferencesOf(e))
            {
                if (KernelTypes.Ef.EntityOf(nav.Type) is not EfModel.Entity to || ReferenceEquals(to, e))
                {
                    continue;
                }
                foreach (var key in own.Where(k => columns.All(k.Contains)))
                {
                    var rest = key.Where(c => !columns.Contains(c)).Select(c => prefix.Then(c)).ToList();
                    foreach (var k in KeysOf(to, prefix.Then(nav.Name), depth + 1, false, filtered))
                    {
                        yield return new RelKey { Columns = rest.Concat(k.Columns).ToHashSet(), Total = false, Among = k.Among };
                    }
                }
            }
            foreach (var nav in e.References.Where(n => KernelTypes.Ef.OneToOne(n, filtered)))
            {
                if (KernelTypes.Ef.EntityOf(nav.Type) is EfModel.Entity t && !ReferenceEquals(t, e))
                {
                    foreach (var k in KeysOf(t, prefix.Then(nav.Name), depth + 1, false, filtered))
                    {
                        yield return k;
                    }
                }
            }
        }

        /// <summary>The depth of navigations at which an entity's keys are its own alone (KeysOf).</summary>
        private const int OwnKeysOnly = 3;

        /// <summary>An entity's reference navigations, each with its foreign key's columns.</summary>
        private static List<(IPropertySymbol nav, List<string> columns)> ReferencesOf(EfModel.Entity e) =>
            e.KeyColumns != null
                ? e.ReferenceColumns.Select(x => (nav: x.Key, columns: x.Value)).ToList()
                : e.ForeignKeys.Select(x => (nav: x.Key, columns: new List<string> { x.Value.Name })).ToList();

        /// <summary>The entity these reference navigations lead to, from a table's row; null where one isn't a reference.</summary>
        private static EfModel.Entity EntityAt(EfModel.Entity table, IEnumerable<string> navigations)
        {
            var at = table;
            foreach (var name in navigations)
            {
                at = at?.References.FirstOrDefault(x => x.Name == name) is { } nav ? KernelTypes.Ef.EntityOf(nav.Type) : null;
            }
            return at;
        }

        /// <summary>
        /// A join on a key of the inner rows: each outer row once at most, so the outer rows' keys are keys of what it
        /// gives. Where the outer key is that key of the row a navigation leads to (or the foreign key that names it), the
        /// inner row is that row, and its columns are the outer row's through the navigation. Null for any other join.
        /// </summary>
        private Rel Joined(Rel outer, IReadOnlyList<IArgumentOperation> args)
        {
            if (RelOf(args[1].Value) is not { Projected: false } inner || LambdaBody(args[2].Value) is not var (outerKey, o) || o == null ||
                LambdaBody(args[3].Value) is not var (innerKey, i) || i == null || PathOf(innerKey, i, inner) is not { Names.Count: 1 } column ||
                !inner.Keys.Any(k => k.Among.Count == 0 && k.Columns.SetEquals(new[] { column })))
            {
                return null;
            }
            ColumnPath through = null;
            if (PathOf(outerKey, o, outer) is { IsRow: false } path)
            {
                var row = ColumnPath.Row.Then(path.Names.Take(path.Names.Count - 1));
                var name = path.Names[^1];
                if (name == column.Names[0] && !row.IsRow && ReferenceEquals(EntityAt(outer.Table, row.Names), inner.Table))
                {
                    through = row;
                }
                else if (EntityAt(outer.Table, row.Names) is { } holder && inner.Table.Key is [var only] && only.Name == column.Names[0])
                {
                    through = ReferencesOf(holder).Where(x => x.columns is [var foreign] && foreign == name && ReferenceEquals(KernelTypes.Ef.EntityOf(x.nav.Type), inner.Table) &&
                                                              holder.ForeignKeys.TryGetValue(x.nav, out var fk) && KeyMatches(fk, only)).Select(x => row.Then(x.nav.Name)).FirstOrDefault();
                }
            }
            var joined = outer.Copy();
            // (the order of a join's rows is the database's)
            joined.Order = null;
            if (through != null)
            {
                joined.Constant.UnionWith(inner.Constant.Select(c => through.Then(c.Names)));
            }
            var second = LambdaGiven(args[4].Value)?.Symbol.Parameters.ElementAtOrDefault(1);
            return Projected(joined, args[4].Value, (e, p) => PathOf(e, p, outer) ?? (through != null && second != null && PathOf(e, second, inner) is { } of ? through.Then(of.Names) : null));
        }

        /// <summary>A column of the model: a property of the class or a shadow column; its type and what the model says of it.</summary>
        private sealed class RelColumn
        {
            public EfModel.Entity Owner;
            public string Name;
            /// <summary>The class's property; null for a shadow column.</summary>
            public IPropertySymbol Property;
            public ITypeSymbol Type;
            public bool NotNull;
            /// <summary>Compared alike in the database and here: of a value type, a string, or stored by a converter.</summary>
            public bool Scalar;
        }

        /// <summary>An entity's column by its name; else null.</summary>
        private static RelColumn ColumnNamed(EfModel.Entity owner, string name)
        {
            // (a property that is a field, or one EF's model maps to a column: its value kept in a field written by hand)
            if (EfModel.PropertiesOf(owner.Type).FirstOrDefault(x => x.Name == name) is IPropertySymbol p && (IsField(p) || owner.Columns.Contains(p.OriginalDefinition)))
            {
                return new RelColumn
                {
                    Owner = owner,
                    Name = name,
                    Property = p,
                    Type = p.Type,
                    NotNull = owner.NotNullColumn(p),
                    Scalar = p.Type.IsValueType || p.Type.SpecialType == SpecialType.System_String || owner.Converted.Contains(p.OriginalDefinition),
                };
            }
            return owner.Shadow.TryGetValue(name, out var type)
                ? new RelColumn { Owner = owner, Name = name, Type = type, NotNull = owner.ShadowNotNull.Contains(name), Scalar = type.IsValueType || type.SpecialType == SpecialType.System_String }
                : null;
        }

        private Rel Step(IInvocationOperation c)
        {
            // (through a one-to-many navigation: rows of the table of what it holds, with that table's keys)
            if (NavigatedTable(c) is DbTable held)
            {
                return new Rel { Table = held.Entity, Keys = KeysOf(held.Entity, ColumnPath.Row, 0, true, filtered: !held.IgnoreFilters).ToList() };
            }
            var args = c.Arguments.OrderBy(a => a.Parameter.Ordinal).Where(a => !IsToken(a.Parameter.Type)).ToList();
            var r = RelOf(args[0].Value)?.Copy();
            if (r == null)
            {
                return null;
            }
            switch (c.TargetMethod.Name)
            {
                case "Where" when args.Count == 2:
                    return Filtered(r, args[1].Value);
                case "OrderBy" or "OrderByDescending" or "ThenBy" or "ThenByDescending" when args.Count == 2:
                {
                    // (the columns among the sort keys: a key that is no column, a ?? b, sorts by what it sorts by, and leaves
                    // its ties to the keys after it; the order is fixed where those columns hold a key of the rows)
                    var col = PureLambda(args[1].Value) is var (body, p, _) && p != null ? ColumnOf(body, p, r) : null;
                    var sorted = c.TargetMethod.Name is "ThenBy" or "ThenByDescending" ? r.Order?.ToList() ?? new List<ColumnPath>() : new List<ColumnPath>();
                    if (col != null)
                    {
                        sorted.Add(col);
                    }
                    r.Order = sorted;
                    return r;
                }
                case "Select" when args.Count == 2:
                    return Projected(r, args[1].Value);
                case "Join" when args.Count == 5:
                    return Joined(r, args);
                case "Distinct" when args.Count == 1:
                    r.Order = null;
                    return r;
                // (every row, the ones the query filters drop too: the keys that hold of them all)
                case "IgnoreQueryFilters":
                    r.Keys = KeysOf(r.Table, ColumnPath.Row, 0, true, filtered: false).ToList();
                    return r;
                case "Skip" or "Take" or "AsNoTracking" or "AsNoTrackingWithIdentityResolution" or "AsTracking" or "Include" or "ThenInclude" or "AsSplitQuery" or
                    "AsSingleQuery" or "IgnoreAutoIncludes" or "TagWith" or "TagWithCallSite":
                    return r;
                default:
                    return null;
            }
        }

        /// <summary>The rows a predicate keeps: each column it compares, in a conjunct, to a value not of the row is fixed.</summary>
        private Rel Filtered(Rel r, IOperation predicate)
        {
            if (r == null || PureLambda(predicate) is not var (body, p, _) || p == null)
            {
                return r;
            }
            r = r.Copy();
            foreach (var c in Conjuncts(Unconverted(body)))
            {
                if (c is IBinaryOperation { OperatorKind: BinaryOperatorKind.Equals } eq &&
                    (FixedColumn(eq.LeftOperand, eq.RightOperand, p, r) ?? FixedColumn(eq.RightOperand, eq.LeftOperand, p, r)) is ColumnPath col)
                {
                    r.Constant.Add(col);
                    r.Fixed[col] = col.Equals(PathOf(eq.LeftOperand, p, r)) ? eq.RightOperand : eq.LeftOperand;
                }
                // (a bool column, or its negation: fixed to that)
                else if ((c is IUnaryOperation { OperatorKind: UnaryOperatorKind.Not } no ? Unconverted(no.Operand) : c) is var flag && flag.Type?.SpecialType == SpecialType.System_Boolean &&
                         PathOf(flag, p, r) is { IsRow: false } truth && ColumnAt(r.Table, truth) is { Scalar: true })
                {
                    r.Constant.Add(truth);
                    r.Truth[truth] = ReferenceEquals(flag, c);
                }
                // (a navigation's rows, one of which is the one a key names: that is of one row at most, which is fixed)
                else if (c is IInvocationOperation { TargetMethod.Name: "Any", Arguments: { Length: 2 } held } && HolderOf(held, p, r) is { } holder)
                {
                    r.Constant.UnionWith(holder);
                }
                // (a column that isn't a value: the rows left are among those an index's filter [C] <> v keeps)
                else if (c is IBinaryOperation { OperatorKind: BinaryOperatorKind.NotEquals } ne)
                {
                    foreach (var (column, value) in new[] { (ne.LeftOperand, ne.RightOperand), (ne.RightOperand, ne.LeftOperand) })
                    {
                        if (!value.DescendantsAndSelf().OfType<IParameterReferenceOperation>().Any(x => SymbolEqualityComparer.Default.Equals(x.Parameter, p)) &&
                            PathOf(column, p, r) is { IsRow: false } path && ColumnAt(r.Table, path) is { Scalar: true })
                        {
                            r.Not.Add((path, value));
                        }
                    }
                }
            }
            return r;
        }

        /// <summary>
        /// Of row.Nav.Any(x => P(x)), Nav a one-to-many navigation and P a filter that fixes a key of what it holds, by
        /// values not of the row: the key of the row whose Nav it is, as each row there is of one row at most. Else null.
        /// </summary>
        private IEnumerable<ColumnPath> HolderOf(IReadOnlyList<IArgumentOperation> any, IParameterSymbol p, Rel r)
        {
            var args = any.OrderBy(a => a.Parameter.Ordinal).ToList();
            if (Unconverted(args[0].Value) is not IPropertyReferenceOperation { Instance: { } of } nav || PathOf(of, p, r) is not { } row ||
                EntityAt(r.Table, row.Names) is not { } entity || !entity.OneToMany.Contains(nav.Property.OriginalDefinition) || entity.Key.Count == 0 ||
                KernelTypes.Ef.EntityOf(EfModel.NavigationTarget(nav.Property.Type, out _)) is not EfModel.Entity held ||
                PureLambda(args[1].Value) is not var (body, inner, _) || inner == null ||
                body.DescendantsAndSelf().OfType<IParameterReferenceOperation>().Any(x => SymbolEqualityComparer.Default.Equals(x.Parameter, p)))
            {
                return null;
            }
            var rows = new Rel { Table = held, Keys = KeysOf(held, ColumnPath.Row, 0, true, filtered: false).ToList() };
            return Filtered(rows, args[1].Value).AtMostOne ? entity.Key.Select(k => row.Then(k.Name)) : null;
        }

        /// <summary>
        /// Where a filter's rows are one at most by a key that is one only among the rows an index's filter keeps
        /// (RelKey.Among): what makes each row the predicate keeps one of those. The predicate fixes the key's columns;
        /// for each value v a column C must hold, it fixes C to v; and for each v that C must not hold, it fixes C to a
        /// value that isn't v (rows equal to a value aren't null there) or says C != v itself. Null: no such key.
        /// </summary>
        private KExpr AtMostOneWhen(Rel r)
        {
            foreach (var key in r.Keys.Where(k => k.Among.Count > 0 && k.Columns.IsSubsetOf(r.Constant)))
            {
                var when = new List<KExpr>();
                foreach (var (column, value, holds) in key.Among)
                {
                    KExpr met = null;
                    try
                    {
                        // (no row is equal to null in SQL, nor to what no value is stored as: an index of none)
                        met = holds && value.Kind is EfRuntimeModel.StoredValue.Kinds.None or EfRuntimeModel.StoredValue.Kinds.Null ? null
                            : r.Truth.TryGetValue(column, out bool flag) ? (value.Kind is EfRuntimeModel.StoredValue.Kinds.True or EfRuntimeModel.StoredValue.Kinds.Default &&
                                                                              (flag == (value.Kind == EfRuntimeModel.StoredValue.Kinds.True)) == holds ? KLit.True : null)
                            : r.Fixed.TryGetValue(column, out var to) ? IsValue(to, value, holds)
                            : holds ? null
                            : r.Not.Where(n => n.column.Equals(column)).Select(n => IsValue(n.value, value, true)).FirstOrDefault(x => x != null);
                    }
                    catch (NotTranslated)
                    {
                    }
                    if (met == null)
                    {
                        when = null;
                        break;
                    }
                    when.Add(met);
                }
                if (when != null)
                {
                    return when.Aggregate((KExpr)KLit.True, AndAlso);
                }
            }
            return null;
        }

        /// <summary>
        /// That a value of the program's is (or isn't) the value an index's filter leaves out, as the model names it
        /// (EfRuntimeModel.Index.Excluded); null where that can't be said.
        /// </summary>
        private KExpr IsValue(IOperation operand, EfRuntimeModel.StoredValue value, bool equal)
        {
            var v = Unconverted(operand);
            bool isNull = v.ConstantValue is { HasValue: true, Value: null };
            switch (value.Kind)
            {
                // (no value is stored as it: a row equal to a value isn't one of it; nor is one that isn't it, null or not)
                case EfRuntimeModel.StoredValue.Kinds.None:
                    return equal ? null : KLit.True;
                case EfRuntimeModel.StoredValue.Kinds.Null:
                    return equal ? (isNull ? KLit.True : null) : KLit.True;
            }
            if (isNull || v.Type == null || v.Type is INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Nullable_T })
            {
                return null;
            }
            return Same(() => Expr(v), v.Type, value) is KExpr same ? (equal ? same : Not(same)) : null;
        }

        /// <summary>That a value of a type (not null) is the one the model names; null where that can't be said.</summary>
        private static KExpr Same(System.Func<KExpr> v, ITypeSymbol type, EfRuntimeModel.StoredValue value) => value.Kind switch
        {
            EfRuntimeModel.StoredValue.Kinds.Default when type.IsValueType => Eq(v(), KernelTypes.Default(type)),
            EfRuntimeModel.StoredValue.Kinds.True when type.SpecialType == SpecialType.System_Boolean => v(),
            EfRuntimeModel.StoredValue.Kinds.Number when IsIntegral(type) || type.TypeKind == TypeKind.Enum => Eq(v(), KLit.Of(value.Number)),
            EfRuntimeModel.StoredValue.Kinds.EmptyString when IsString(type) => Eq(new KOp("slen", v()), KLit.Zero),
            _ => null,
        };

        /// <summary>
        /// What no two rows of an entity that share a foreign key both meet, by each of the entity's own keys (its
        /// key, alternate keys, unique indexes): they hold the key's other columns alike, not null, and each is among
        /// the rows the key is one of (an index's filter, RelKey.Among). A key with a column that is no field of the
        /// class (a shadow column, a property with code), or a filter on a nullable column: none.
        /// </summary>
        private IEnumerable<System.Func<KExpr, KExpr, KExpr>> AlikeByAKey(EfModel.Entity d, IPropertySymbol shared, bool filtered)
        {
            foreach (var key in KeysOf(d, ColumnPath.Row, 0, true, filtered).Where(k => k.Columns.All(c => c.Names.Count == 1) && k.Among.All(a => a.column.Names.Count == 1)))
            {
                var columns = key.Columns.Select(c => c.Names[0]).Where(c => c != shared.Name).Select(c => ColumnNamed(d, c)).ToList();
                var among = key.Among.Select(a => (column: ColumnNamed(d, a.column.Names[0]), a.value, a.holds)).ToList();
                // (read of the objects: a column that is a field of theirs)
                if (columns.Any(c => c?.Property == null || !IsField(c.Property) || !c.Scalar) ||
                    among.Any(a => a.column?.Property == null || !IsField(a.column.Property) || !a.column.NotNull || IsNullableValue(a.column.Type)))
                {
                    continue;
                }
                KExpr InIndex(KExpr row)
                {
                    KExpr all = KLit.True;
                    foreach (var (column, value, holds) in among)
                    {
                        // (no value is stored as it: every row isn't it; null: no row is equal to it, or unequal)
                        var met = value.Kind == EfRuntimeModel.StoredValue.Kinds.None ? (holds ? null : KLit.True)
                            : Same(() => Column(column.Property, row), column.Type, value) is KExpr same ? (holds ? same : Not(same)) : null;
                        if (met == null)
                        {
                            return null;
                        }
                        all = AndAlso(all, met);
                    }
                    return all;
                }
                if (InIndex(KLit.Null) == null)
                {
                    continue;
                }
                foreach (var c in columns)
                {
                    _p.AddField(c.Property.OriginalDefinition);
                }
                foreach (var a in among)
                {
                    _p.AddField(a.column.Property.OriginalDefinition);
                }
                yield return (a, b) => columns.Aggregate(AndAlso(InIndex(a), InIndex(b)), (alike, c) =>
                {
                    var (va, vb) = (Column(c.Property, a), Column(c.Property, b));
                    var same = IsString(c.Type) ? new KOp("streq", va, vb) : Eq(va, vb);
                    return AndAlso(alike, c.NotNull ? same : AndAlso(AndAlso(NotNull(va), NotNull(vb)), same));
                });
            }
        }

        /// <summary>A projection: the rows, one to one, in their order; its members read back to the columns they are.</summary>
        private Rel Projected(Rel r, IOperation selector, System.Func<IOperation, IParameterSymbol, ColumnPath> read = null)
        {
            read ??= (e, p) => PathOf(e, p, r);
            // (its members' columns, of the rows it maps)
            var projection = new Dictionary<string, ColumnPath>();
            ColumnPath value = null;
            // (which columns its members are doesn't depend on what else it does: a selector that makes an object too)
            if (LambdaBody(selector) is var (body, p) && p != null)
            {
                var b = Unconverted(body);
                // (an anonymous type's members, an object's set in its initializer, a positional record's by its parameters)
                var inits = b is IAnonymousObjectCreationOperation anon ? anon.Initializers
                          : b is IObjectCreationOperation { Initializer: { } oi } ? oi.Initializers : System.Collections.Immutable.ImmutableArray<IOperation>.Empty;
                if (b is IAnonymousObjectCreationOperation or IObjectCreationOperation)
                {
                    foreach (var init in inits.OfType<ISimpleAssignmentOperation>())
                    {
                        if (init.Target is IPropertyReferenceOperation member && read(init.Value, p) is ColumnPath path)
                        {
                            projection[member.Property.Name] = path;
                        }
                    }
                    if (b is IObjectCreationOperation { Constructor: { } ctor } made && PositionalRecord(ctor))
                    {
                        foreach (var a in made.Arguments)
                        {
                            if (read(a.Value, p) is ColumnPath path)
                            {
                                projection[a.Parameter.Name] = path;
                            }
                        }
                    }
                }
                else
                {
                    value = read(b, p);
                }
            }
            r.Projected = true;
            r.OfColumns = value != null || LambdaBody(selector) is var (made1, _) && Unconverted(made1) is IAnonymousObjectCreationOperation all && all.Initializers.Length == projection.Count;
            r.Projection = projection;
            r.ProjectedValue = value;
            return r;
        }

        /// <summary>The lambda written as an argument, a delegate or an expression tree; else null.</summary>
        private IAnonymousFunctionOperation LambdaGiven(IOperation arg) => Unconverted(arg) switch
        {
            IDelegateCreationOperation dc => dc.Target as IAnonymousFunctionOperation ?? LambdaOf(dc.Target) ?? LambdaBySymbol(dc.Target),
            IAnonymousFunctionOperation quoted => quoted,
            IFlowAnonymousFunctionOperation fq => LambdaBySymbol(fq),
            _ => null,
        };

        /// <summary>A lambda's one expression and its first parameter, whatever the expression does; else null.</summary>
        private (IOperation body, IParameterSymbol p)? LambdaBody(IOperation arg)
        {
            var fn = LambdaGiven(arg);
            return fn != null && fn.Body.Operations.Length == 1 && fn.Body.Operations[0] is IReturnOperation { ReturnedValue: { } body }
                ? (body, fn.Symbol.Parameters.ElementAtOrDefault(0)) : null;
        }

        /// <summary>
        /// A column's value of a query's element, where the element has it: the row's, or a projection's member that is
        /// the column or a navigation on the way to it. With what must not be null on the way (guards). Else null.
        /// </summary>
        private KExpr ColumnOfElement(Rel r, ColumnPath path, KExpr elem, ITypeSymbol elemType, List<KExpr> guards, out int navigations)
        {
            // (navigations: how many of an entity's the value is read through, which a context that tracks it may hold otherwise)
            navigations = 0;
            var cur = elem;
            var type = elemType;
            var names = path.Names;
            if (r.Projected)
            {
                if (r.Projection.Count == 0 && r.ProjectedValue is ColumnPath whole && whole.RestOf(path) is { } after)
                {
                    names = after;
                }
                else if (r.Projection.FirstOrDefault(m => m.Value.RestOf(path) != null) is { Key: { } member } via &&
                         elemType.GetMembers(member).OfType<IPropertySymbol>().FirstOrDefault() is IPropertySymbol mp && IsField(mp))
                {
                    _p.AddField(mp.OriginalDefinition);
                    cur = Column(mp, cur);
                    type = mp.Type;
                    names = via.Value.RestOf(path);
                    if (names.Count > 0)
                    {
                        guards.Add(NotNull(cur));
                    }
                }
                else
                {
                    return null;
                }
            }
            for (int k = 0; k < names.Count; k++)
            {
                if (type is not INamedTypeSymbol named || EfModel.PropertiesOf(named).FirstOrDefault(x => x.Name == names[k]) is not IPropertySymbol step || !IsField(step))
                {
                    return null;
                }
                _p.AddField(step.OriginalDefinition);
                cur = Column(step, cur);
                type = step.Type;
                if (k < names.Count - 1)
                {
                    guards.Add(NotNull(cur));
                    navigations++;
                }
            }
            return cur;
        }

        /// <summary>
        /// The rows a database query gives differ in each key of one column NOT NULL that its elements have: the table's
        /// rows are distinct by each key, and a key through one-to-one navigations is one of the rows it leads to,
        /// where they aren't null. As the database has them: of a tracked query, where the context tracked none before.
        /// </summary>
        private void DistinctKeys(IOperation source, LSeq s, SyntaxNode at)
        {
            if (KernelTypes.Ef == null || s.Type == null || RelOf(source) is not Rel r)
            {
                return;
            }
            foreach (var key in r.Keys.Where(k => k.Columns.Count == 1 && k.Among.Count == 0))
            {
                var path = key.Columns.First();
                // (a column the elements have: a property of a class, not null, a value or a string)
                if (ColumnAt(r.Table, path) is not { Property: { } col, NotNull: true, Owner: var owner } || !(col.Type.IsValueType || IsString(col.Type)))
                {
                    continue;
                }
                var i = Atom();
                var j = Atom();
                var gi = new List<KExpr>();
                var gj = new List<KExpr>();
                if (ColumnOfElement(r, path, s.Elem.At(i), s.Type, gi, out int navigations) is not KExpr vi || ColumnOfElement(r, path, s.Elem.At(j), s.Type, gj, out _) is not KExpr vj)
                {
                    continue;
                }
                KExpr differ = Ne(vi, vj);
                foreach (var g in gi.Concat(gj).Reverse())
                {
                    differ = Implies(g, differ);
                }
                // (of each two elements the solver has: by the elements, not by the columns' reads, which it may not have yet)
                var fact = Over(KLit.Zero, s.Length, i, Over(KLit.Zero, s.Length, j, OrElse(Eq(i, j), differ), trigger: new[] { s.Elem.At(j) }), trigger: new[] { s.Elem.At(i) });
                // (a key column of an entity the element holds is its row's, tracked or not: EF throws where one changes;
                // read through an entity's navigations, as the database has them)
                if (navigations == 0 && owner.IsKeyProperty(col))
                {
                    ShapeFact(fact, at);
                }
                else
                {
                    LinqFact(fact, at);
                }
            }
        }

        private static IEnumerable<IOperation> Conjuncts(IOperation op) =>
            op is IBinaryOperation { OperatorKind: BinaryOperatorKind.ConditionalAnd } and
                ? Conjuncts(Unconverted(and.LeftOperand)).Concat(Conjuncts(Unconverted(and.RightOperand)))
                : new[] { op };

        /// <summary>
        /// The table's column a member path from the lambda's parameter names (or the row itself), through the
        /// projection the parameter is a row of; else null.
        /// </summary>
        private static ColumnPath PathOf(IOperation e, IParameterSymbol p, Rel r)
        {
            var names = new List<string>();
            var at = Unconverted(e);
            // (a property of the row, or a column by its name, EF.Property(row, "Name"): a shadow column's)
            while (true)
            {
                if (at is IPropertyReferenceOperation { Property.IsStatic: false } pr)
                {
                    names.Insert(0, pr.Property.Name);
                    at = Unconverted(pr.Instance);
                }
                else if (at is IInvocationOperation named && EfProperty(named) is string column)
                {
                    names.Insert(0, column);
                    at = Unconverted(named.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value);
                }
                else
                {
                    break;
                }
            }
            if (at is not IParameterReferenceOperation pp || !SymbolEqualityComparer.Default.Equals(pp.Parameter, p))
            {
                return null;
            }
            ColumnPath root;
            if (!r.Projected)
            {
                root = ColumnPath.Row;
            }
            else if (r.Projection.Count > 0 && names.Count > 0 && r.Projection.TryGetValue(names[0], out var member))
            {
                root = member;
                names.RemoveAt(0);
            }
            else if (r.ProjectedValue != null && r.Projection.Count == 0)
            {
                root = r.ProjectedValue;
            }
            else
            {
                return null;
            }
            return root.Then(names);
        }

        /// <summary>The column a path names, of the table's entity or one its navigations lead to; else null.</summary>
        private static RelColumn ColumnAt(EfModel.Entity table, ColumnPath path)
        {
            if (path.IsRow)
            {
                return null;
            }
            var owner = table;
            var names = path.Names;
            for (int k = 0; k < names.Count - 1; k++)
            {
                var nav = owner.References.FirstOrDefault(x => x.Name == names[k]);
                owner = nav == null ? null : KernelTypes.Ef.EntityOf(nav.Type);
                if (owner == null)
                {
                    return null;
                }
            }
            return ColumnNamed(owner, names[names.Count - 1]);
        }

        /// <summary>A column a key lambda orders by: one of the row, a scalar, a string or a converted one.</summary>
        private static ColumnPath ColumnOf(IOperation body, IParameterSymbol p, Rel r) =>
            PathOf(body, p, r) is { IsRow: false } path && ColumnAt(r.Table, path) is { Scalar: true } ? path : null;

        /// <summary>
        /// The column a value not of the row is compared to, where that fixes it: a scalar column (RelColumn.Scalar), NOT NULL or
        /// compared to a value not null (a null matches each row whose column is null). How .NET compares them doesn't
        /// matter: the database finds the row as it keeps the index unique, by the column's collation or its stored value.
        /// </summary>
        private ColumnPath FixedColumn(IOperation column, IOperation value, IParameterSymbol p, Rel r)
        {
            if (value.DescendantsAndSelf().OfType<IParameterReferenceOperation>().Any(x => SymbolEqualityComparer.Default.Equals(x.Parameter, p)) ||
                PathOf(column, p, r) is not { IsRow: false } path || ColumnAt(r.Table, path) is not { Scalar: true } col)
            {
                return null;
            }
            var v = Unconverted(value);
            bool notNull = v.Type is { IsValueType: true } vt && vt.OriginalDefinition.SpecialType != SpecialType.System_Nullable_T ||
                           v.Type is { IsReferenceType: true } && v.Syntax != null && v.Syntax.SyntaxTree == _model.SyntaxTree &&
                           TypeAt(v.Syntax).Nullability.FlowState == NullableFlowState.NotNull;
            // (through a navigation, a column is null where the navigation is: only a value not null fixes it there)
            return path.Names.Count == 1 && col.NotNull || notNull ? path : null;
        }
    }
}
