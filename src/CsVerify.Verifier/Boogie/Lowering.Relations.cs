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
        private sealed class RelKey
        {
            public HashSet<string> Columns;
            /// <summary>Every column NOT NULL, of the row itself: no two rows tie in an order by them.</summary>
            public bool Total;
            /// <summary>
            /// Of a unique index with a filter: a key only among the rows that don't hold these values in these columns
            /// (EfModel.Entity.KeysUnless). Empty: a key of all the rows.
            /// </summary>
            public List<(string column, string value)> Unless = new List<(string, string)>();
        }

        private sealed class Rel
        {
            public EfModel.Entity Table;
            public List<RelKey> Keys;
            public HashSet<string> Constant = new HashSet<string>();
            /// <summary>What each constant column is fixed to, and what a predicate says a column is not (C != v).</summary>
            public Dictionary<string, IOperation> Fixed = new Dictionary<string, IOperation>();
            public List<(string column, IOperation value)> Not = new List<(string, IOperation)>();
            /// <summary>The columns the rows are sorted by, outermost first (null: an order the database doesn't fix).</summary>
            public List<string> Order;
            /// <summary>Of a projection: each member's column ("" the row itself); null: the rows are the table's.</summary>
            public Dictionary<string, string> Projection;
            /// <summary>Of a projection whose value is a column or the row ("" ): that; else null.</summary>
            public string ProjectedValue;
            public bool Projected;

            public bool AtMostOne => Keys.Any(k => k.Unless.Count == 0 && k.Columns.IsSubsetOf(Constant));
            public bool Ordered => Order != null && Keys.Any(k => k.Unless.Count == 0 && k.Total && k.Columns.IsSubsetOf(Order));

            public Rel Copy() => new Rel
            {
                Table = Table,
                Keys = Keys,
                Constant = new HashSet<string>(Constant),
                Fixed = new Dictionary<string, IOperation>(Fixed),
                Not = Not.ToList(),
                Order = Order?.ToList(),
                Projection = Projection,
                ProjectedValue = ProjectedValue,
                Projected = Projected,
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
                    case ILocalReferenceOperation l when Initializer(l) is IOperation init:
                        op = init;
                        continue;
                    case IFlowCaptureReferenceOperation c when _captured.TryGetValue(c.Id, out var cv):
                        op = cv;
                        continue;
                    case IInvocationOperation sh when SourceHelper(sh) is IOperation shv:
                        op = shv;
                        continue;
                    case IInvocationOperation c when (IsQueryableMethod(c.TargetMethod) || IsEfMethod(c.TargetMethod)) && c.Arguments.Length > 0:
                        return Step(c);
                    default:
                        return null;
                }
            }
            return null;
        }

        private static Rel Scan(EfModel.Entity e) => new Rel { Table = e, Keys = KeysOf(e, "", 0, true, filtered: true).ToList() };

        /// <summary>
        /// An entity's keys, as paths from its row. Its own: its key, alternate keys and unique indexes, by their columns,
        /// shadow ones too. A key that holds a reference navigation's foreign key is also one with that foreign key
        /// replaced by any key of the row it leads to (the foreign key names that row, and each of its keys names it).
        /// And of each one-to-one navigation, the keys of the entity it leads to (a row of either end has one row of the
        /// other at most). Those through a navigation, and a nullable column's, identify a row only where they aren't
        /// null.
        /// </summary>
        private static IEnumerable<RelKey> KeysOf(EfModel.Entity e, string prefix, int depth, bool total, bool filtered)
        {
            // (filtered: of the rows the query filters keep, where a unique index is one only among those)
            var own = e.KeyColumns != null
                ? e.KeyColumns.Where(k => filtered || !k.whereFiltered).Select(k => k.columns).ToList()
                : e.Identifying.Concat(filtered ? e.UniqueWhereFiltered : Enumerable.Empty<List<IPropertySymbol>>()).Where(s => s.Count > 0).Select(s => s.Select(p => p.Name).ToList()).ToList();
            foreach (var key in own)
            {
                yield return new RelKey { Columns = key.Select(c => prefix + c).ToHashSet(), Total = total && key.All(c => ColumnNamed(e, c) is { NotNull: true }) };
            }
            // (and its unique indexes that are keys among the rows their filters keep)
            foreach (var (columns, unless, whereFiltered) in e.KeysUnless.Where(k => filtered || !k.whereFiltered))
            {
                yield return new RelKey { Columns = columns.Select(c => prefix + c).ToHashSet(), Total = false, Unless = unless.Select(u => (prefix + u.column, u.value)).ToList() };
            }
            if (depth >= 3)
            {
                yield break;
            }
            var references = e.KeyColumns != null
                ? e.ReferenceColumns.Select(x => (nav: x.Key, columns: x.Value)).ToList()
                : e.ForeignKeys.Select(x => (nav: x.Key, columns: new List<string> { x.Value.Name })).ToList();
            foreach (var (nav, columns) in references)
            {
                if (KernelTypes.Ef.EntityOf(nav.Type) is not EfModel.Entity to || ReferenceEquals(to, e))
                {
                    continue;
                }
                foreach (var key in own.Where(k => columns.All(k.Contains)))
                {
                    var rest = key.Where(c => !columns.Contains(c)).Select(c => prefix + c).ToList();
                    foreach (var k in KeysOf(to, prefix + nav.Name + ".", depth + 1, false, filtered))
                    {
                        yield return new RelKey { Columns = rest.Concat(k.Columns).ToHashSet(), Total = false, Unless = k.Unless };
                    }
                }
            }
            foreach (var nav in e.References.Where(n => KernelTypes.Ef.OneToOne(n, filtered)))
            {
                if (KernelTypes.Ef.EntityOf(nav.Type) is EfModel.Entity t && !ReferenceEquals(t, e))
                {
                    foreach (var k in KeysOf(t, prefix + nav.Name + ".", depth + 1, false, filtered))
                    {
                        yield return k;
                    }
                }
            }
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
                return new Rel { Table = held.Entity, Keys = KeysOf(held.Entity, "", 0, true, filtered: !held.IgnoreFilters).ToList() };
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
                    var sorted = c.TargetMethod.Name.StartsWith("Then") ? r.Order?.ToList() ?? new List<string>() : new List<string>();
                    if (col != null)
                    {
                        sorted.Add(col);
                    }
                    r.Order = sorted;
                    return r;
                }
                case "Select" when args.Count == 2:
                    return Projected(r, args[1].Value);
                case "Distinct" when args.Count == 1:
                    r.Order = null;
                    return r;
                // (every row, the ones the query filters drop too: the keys that hold of them all)
                case "IgnoreQueryFilters":
                    r.Keys = KeysOf(r.Table, "", 0, true, filtered: false).ToList();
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
                    (FixedColumn(eq.LeftOperand, eq.RightOperand, p, r) ?? FixedColumn(eq.RightOperand, eq.LeftOperand, p, r)) is string col)
                {
                    r.Constant.Add(col);
                    r.Fixed[col] = PathOf(eq.LeftOperand, p, r) == col ? eq.RightOperand : eq.LeftOperand;
                }
                // (a column that isn't a value: the rows left are among those an index's filter [C] <> v keeps)
                else if (c is IBinaryOperation { OperatorKind: BinaryOperatorKind.NotEquals } ne)
                {
                    foreach (var (column, value) in new[] { (ne.LeftOperand, ne.RightOperand), (ne.RightOperand, ne.LeftOperand) })
                    {
                        if (!value.DescendantsAndSelf().OfType<IParameterReferenceOperation>().Any(x => SymbolEqualityComparer.Default.Equals(x.Parameter, p)) &&
                            PathOf(column, p, r) is { Length: > 0 } path && ColumnAt(r.Table, path) is { Scalar: true })
                        {
                            r.Not.Add((path, value));
                        }
                    }
                }
            }
            return r;
        }

        /// <summary>
        /// Where a filter's rows are one at most by a key that is one only among the rows an index's filter keeps
        /// (RelKey.Unless): what makes each row the predicate keeps one of those. The predicate fixes the key's columns;
        /// and for each value v a column C must not hold, it fixes C to a value that isn't v (rows equal to a value
        /// aren't null there) or says C != v itself. Null: no such key.
        /// </summary>
        private KExpr AtMostOneWhen(Rel r)
        {
            foreach (var key in r.Keys.Where(k => k.Unless.Count > 0 && k.Columns.IsSubsetOf(r.Constant)))
            {
                var when = new List<KExpr>();
                foreach (var (column, value) in key.Unless)
                {
                    KExpr met = null;
                    try
                    {
                        met = r.Fixed.TryGetValue(column, out var to) ? IsValue(to, value, false)
                            : r.Not.Where(n => n.column == column).Select(n => IsValue(n.value, value, true)).FirstOrDefault(x => x != null);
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
        private KExpr IsValue(IOperation operand, string value, bool equal)
        {
            var v = Unconverted(operand);
            bool isNull = v.ConstantValue is { HasValue: true, Value: null };
            switch (value)
            {
                // (no value is stored as it: a row equal to a value isn't one of it; nor is one that isn't it, null or not)
                case "none":
                    return equal ? null : KLit.True;
                case "null":
                    return equal ? (isNull ? KLit.True : null) : KLit.True;
            }
            if (isNull || v.Type == null || v.Type is INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Nullable_T })
            {
                return null;
            }
            KExpr same;
            if (value == "default" && v.Type.IsValueType)
            {
                same = Eq(Expr(v), KernelTypes.Default(v.Type));
            }
            else if (value.StartsWith("number:") && (IsIntegral(v.Type) || v.Type.TypeKind == TypeKind.Enum))
            {
                var n = System.Numerics.BigInteger.Parse(value.Substring("number:".Length), System.Globalization.CultureInfo.InvariantCulture);
                same = Eq(Expr(v), new KLit(n.Sign < 0 ? "(" + n + ")" : n.ToString()));
            }
            else if (value == "string:" && IsString(v.Type))
            {
                same = Eq(new KOp("slen", Expr(v)), KLit.Zero);
            }
            else
            {
                return null;
            }
            return equal ? same : Not(same);
        }

        /// <summary>A projection: the rows, one to one, in their order; its members read back to the columns they are.</summary>
        private Rel Projected(Rel r, IOperation selector)
        {
            // (its members' columns, of the rows it maps)
            var projection = new Dictionary<string, string>();
            string value = null;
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
                        if (init.Target is IPropertyReferenceOperation member && PathOf(init.Value, p, r) is string path)
                        {
                            projection[member.Property.Name] = path;
                        }
                    }
                    if (b is IObjectCreationOperation { Constructor: { } ctor } made && PositionalRecord(ctor))
                    {
                        foreach (var a in made.Arguments)
                        {
                            if (PathOf(a.Value, p, r) is string path)
                            {
                                projection[a.Parameter.Name] = path;
                            }
                        }
                    }
                }
                else
                {
                    value = PathOf(b, p, r);
                }
            }
            r.Projected = true;
            r.Projection = projection;
            r.ProjectedValue = value;
            return r;
        }

        /// <summary>A lambda's one expression and its first parameter, whatever the expression does; else null.</summary>
        private (IOperation body, IParameterSymbol p)? LambdaBody(IOperation arg)
        {
            var fn = Unconverted(arg) is IDelegateCreationOperation dc ? dc.Target as IAnonymousFunctionOperation ?? LambdaOf(dc.Target) ?? LambdaBySymbol(dc.Target)
                   : Unconverted(arg) is IAnonymousFunctionOperation quoted ? quoted
                   : Unconverted(arg) is IFlowAnonymousFunctionOperation fq ? LambdaBySymbol(fq) : null;
            return fn != null && fn.Body.Operations.Length == 1 && fn.Body.Operations[0] is IReturnOperation { ReturnedValue: { } body }
                ? (body, fn.Symbol.Parameters.ElementAtOrDefault(0)) : null;
        }

        /// <summary>
        /// A column's value of a query's element, where the element has it: the row's, or a projection's member that is
        /// the column or a navigation on the way to it. With what must not be null on the way (guards). Else null.
        /// </summary>
        private KExpr ColumnOfElement(Rel r, string path, KExpr elem, ITypeSymbol elemType, List<KExpr> guards, out int navigations)
        {
            // (navigations: how many of an entity's the value is read through, which a context that tracks it may hold otherwise)
            navigations = 0;
            var cur = elem;
            var type = elemType;
            var rest = path;
            if (r.Projected)
            {
                if (r.Projection.Count == 0 && r.ProjectedValue is string whole && (path == whole || whole.Length == 0 || path.StartsWith(whole + ".")))
                {
                    rest = path == whole ? "" : whole.Length == 0 ? path : path.Substring(whole.Length + 1);
                }
                else if (r.Projection.FirstOrDefault(m => path == m.Value || m.Value.Length == 0 || path.StartsWith(m.Value + ".")) is { Key: { } member } via &&
                         elemType.GetMembers(member).OfType<IPropertySymbol>().FirstOrDefault() is IPropertySymbol mp && IsField(mp))
                {
                    _p.AddField(mp.OriginalDefinition);
                    cur = Column(mp, cur);
                    type = mp.Type;
                    rest = path == via.Value ? "" : via.Value.Length == 0 ? path : path.Substring(via.Value.Length + 1);
                    if (rest.Length > 0)
                    {
                        guards.Add(NotNull(cur));
                    }
                }
                else
                {
                    return null;
                }
            }
            if (rest.Length == 0)
            {
                return cur;
            }
            var names = rest.Split('.');
            for (int k = 0; k < names.Length; k++)
            {
                if (type is not INamedTypeSymbol named || EfModel.PropertiesOf(named).FirstOrDefault(x => x.Name == names[k]) is not IPropertySymbol step || !IsField(step))
                {
                    return null;
                }
                _p.AddField(step.OriginalDefinition);
                cur = Column(step, cur);
                type = step.Type;
                if (k < names.Length - 1)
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
            foreach (var key in r.Keys.Where(k => k.Columns.Count == 1 && k.Unless.Count == 0))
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
        /// The table's column a member path from the lambda's parameter names ("" the row itself), through the
        /// projection the parameter is a row of; else null.
        /// </summary>
        private static string PathOf(IOperation e, IParameterSymbol p, Rel r)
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
            string root;
            if (!r.Projected)
            {
                root = "";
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
            return string.Join(".", new[] { root }.Concat(names).Where(x => x.Length > 0));
        }

        /// <summary>The column a path names, of the table's entity or one its navigations lead to; else null.</summary>
        private static RelColumn ColumnAt(EfModel.Entity table, string path)
        {
            var owner = table;
            var names = path.Split('.');
            for (int k = 0; k < names.Length - 1; k++)
            {
                var nav = owner.References.FirstOrDefault(x => x.Name == names[k]);
                owner = nav == null ? null : KernelTypes.Ef.EntityOf(nav.Type);
                if (owner == null)
                {
                    return null;
                }
            }
            return ColumnNamed(owner, names[^1]);
        }

        /// <summary>A column a key lambda orders by: one of the row, a scalar, a string or a converted one.</summary>
        private static string ColumnOf(IOperation body, IParameterSymbol p, Rel r) =>
            PathOf(body, p, r) is string path && path.Length > 0 && ColumnAt(r.Table, path) is { Scalar: true } ? path : null;

        /// <summary>
        /// The column a value not of the row is compared to, where that fixes it: a scalar column (RelColumn.Scalar), NOT NULL or
        /// compared to a value not null (a null matches each row whose column is null). How .NET compares them doesn't
        /// matter: the database finds the row as it keeps the index unique, by the column's collation or its stored value.
        /// </summary>
        private string FixedColumn(IOperation column, IOperation value, IParameterSymbol p, Rel r)
        {
            if (value.DescendantsAndSelf().OfType<IParameterReferenceOperation>().Any(x => SymbolEqualityComparer.Default.Equals(x.Parameter, p)) ||
                PathOf(column, p, r) is not string path || path.Length == 0 || ColumnAt(r.Table, path) is not { Scalar: true } col)
            {
                return null;
            }
            var v = Unconverted(value);
            bool notNull = v.Type is { IsValueType: true } vt && vt.OriginalDefinition.SpecialType != SpecialType.System_Nullable_T ||
                           v.Type is { IsReferenceType: true } && v.Syntax != null && v.Syntax.SyntaxTree == _model.SyntaxTree &&
                           _model.GetTypeInfo(v.Syntax).Nullability.FlowState == NullableFlowState.NotNull;
            // (through a navigation, a column is null where the navigation is: only a value not null fixes it there)
            return !path.Contains('.') && col.NotNull || notNull ? path : null;
        }
    }
}
