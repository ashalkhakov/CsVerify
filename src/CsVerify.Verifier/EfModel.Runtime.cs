using System;
using System.Collections.Generic;
using System.Linq;
using System.Text.RegularExpressions;
using Microsoft.CodeAnalysis;

namespace CsVerify.Verifier
{
    /// <summary>
    /// The model as EF itself builds it (EfRuntimeModel), in place of what was read from the configuration's source: of
    /// each entity EF's model has, its keys, unique indexes, columns, tokens and relationships are EF's. Query filters'
    /// bodies stay the source's (they are lambdas the verifier lowers).
    /// </summary>
    internal sealed partial class EfModel
    {
        /// <summary>Why EF's own model of a context wasn't read (the configuration's source was, instead).</summary>
        public readonly List<(string context, string why)> RuntimeFailures = new List<(string, string)>();

        /// <summary>A service a context asked its host for where EF's model was built, which a stand-in answered.</summary>
        public readonly List<(string context, string service)> RuntimeStoodIn = new List<(string, string)>();

        /// <summary>Was EF's own model read, of every context?</summary>
        public bool FromRuntime { get; private set; }

        internal static string MetadataName(INamedTypeSymbol t) =>
            t.ContainingType != null ? MetadataName(t.ContainingType) + "+" + t.MetadataName
            : t.ContainingNamespace is { IsGlobalNamespace: false } ns ? ns.ToDisplayString() + "." + t.MetadataName : t.MetadataName;

        private void ApplyRuntime(Compilation compilation, EfRuntimeModel runtime)
        {
            RuntimeFailures.AddRange(runtime.Failures);
            RuntimeStoodIn.AddRange(runtime.StoodIn);
            if (runtime.Contexts.Count == 0)
            {
                return;
            }
            if (Environment.GetEnvironmentVariable("CSVERIFY_EF_MODEL_TRACE") != null)
            {
                foreach (var r in runtime.Entities.Values)
                {
                    Console.Error.WriteLine($"[ef-model] {r.Type}: key {string.Join(",", r.Key ?? new List<string>())}; filtered-false {string.Join(",", r.FilteredFalse)}; " +
                        $"unique {string.Join(" | ", r.UniqueIndexes.Select(ix => string.Join(",", ix.Properties) + (ix.Filter == null ? "" : " where " + ix.Filter) + " => " + FilterKind(ix, r, out var unless) + (unless.Count == 0 ? "" : " unless " + string.Join(",", unless.Select(u => u.column + "=" + u.value)))))}; " +
                        $"columns {string.Join(",", r.Properties.Select(p => p.Name + (p.Column != p.Name ? "=" + p.Column : "") + (p.Shadow ? "(shadow)" : "")))}");
                }
                foreach (var fk in runtime.ForeignKeys)
                {
                    Console.Error.WriteLine($"[ef-model] fk {fk.Dependent}({string.Join(",", fk.Properties)}) -> {fk.Principal}; unique {fk.Unique}; navs {fk.ToPrincipal ?? "-"}/{fk.ToDependent ?? "-"}");
                }
            }
            var known = new HashSet<Entity>(_entities.Values);
            var read = new Dictionary<Entity, EfRuntimeModel.Entity>();
            foreach (var r in runtime.Entities.Values)
            {
                if (EntityType(compilation, r.Type) is not INamedTypeSymbol type)
                {
                    continue;
                }
                // (a library's own class: an entity because EF's model has it)
                if (!type.Locations.Any(l => l.IsInSource) && !MetadataEntities.IsUserClass(type))
                {
                    LibraryEntities.Add(type.OriginalDefinition);
                }
                Add(type);
                // (of a generic class, the instantiation the model has; another of the same class isn't followed)
                if (EntityOf(type) is Entity e && SymbolEqualityComparer.Default.Equals(e.Type, type) && !read.ContainsKey(e))
                {
                    read[e] = r;
                }
            }
            // (where EF's model was read of every context, the entity types are its: a class the sources' reading took
            // for one and EF's model doesn't have, a value object a column converts to, isn't one; one EF's model owns
            // is an owned one)
            if (runtime.Failures.Count == 0)
            {
                var entities = runtime.Entities.Values.Select(r => EntityType(compilation, r.Type)?.OriginalDefinition).Where(t => t != null).ToHashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
                foreach (var owned in runtime.Owned.Select(name => EntityType(compilation, name)?.OriginalDefinition).Where(t => t != null && !entities.Contains(t)))
                {
                    _owned.Add(owned);
                }
                foreach (var t in _entities.Keys.Where(t => !entities.Contains(t)).ToList())
                {
                    _entities.Remove(t);
                }
            }
            // (an entity only EF's model has, the other side of a HasOne<T>() say: its attributes, and every entity's
            // navigations again, those to it among them)
            foreach (var e in read.Keys.Where(e => !known.Contains(e)))
            {
                ReadAttributes(e);
            }
            foreach (var e in _entities.Values)
            {
                e.References.Clear();
                e.Collections.Clear();
                foreach (var p in PropertiesOf(e.Type))
                {
                    if (NavigationTarget(p.Type, out bool many) is INamedTypeSymbol target && _entities.ContainsKey(target))
                    {
                        (many ? e.Collections : e.References).Add(p);
                    }
                }
            }
            foreach (var (e, r) in read)
            {
                var props = PropertiesOf(e.Type).GroupBy(p => p.Name).ToDictionary(g => g.Key, g => g.First());
                List<IPropertySymbol> Mapped(List<string> names) =>
                    names != null && names.Count > 0 && names.All(props.ContainsKey) ? names.Select(n => props[n]).ToList() : null;
                e.Unread = false;
                e.Key = Mapped(r.Key) ?? new List<IPropertySymbol>();
                e.Dependents.Clear();
                e.Unique.Clear();
                e.Alternate.Clear();
                e.UniqueWhereFiltered.Clear();
                e.Tokens.Clear();
                e.RowVersions.Clear();
                e.Converted.Clear();
                e.Shadow.Clear();
                e.Required.Clear();
                e.ModelNullable.Clear();
                e.ForeignKeys.Clear();
                e.CollectionKeys.Clear();
                e.ShadowNotNull.Clear();
                e.AutoIncluded = new HashSet<string>(r.AutoIncluded);
                e.ShadowPlain.Clear();
                e.ReferenceColumns.Clear();
                e.KeyColumns = new List<(List<string>, bool)>();
                e.KeysAmong.Clear();
                e.Columns.Clear();
                e.Generated = new HashSet<IPropertySymbol>(SymbolEqualityComparer.Default);
                if (r.Key is { Count: > 0 })
                {
                    e.KeyColumns.Add((r.Key, false));
                }
                e.KeyColumns.AddRange(r.AlternateKeys.Select(k => (k, false)));
                foreach (var ix in r.UniqueIndexes)
                {
                    var kind = FilterKind(ix, r, out var among);
                    if (kind != IndexFilter.Other && among.Count > 0)
                    {
                        e.KeysAmong.Add((ix.Properties, among, kind == IndexFilter.QueryFilter));
                    }
                    else if (kind != IndexFilter.Other)
                    {
                        e.KeyColumns.Add((ix.Properties, kind == IndexFilter.QueryFilter));
                    }
                }
                foreach (var k in r.AlternateKeys)
                {
                    if (Mapped(k) is List<IPropertySymbol> alt)
                    {
                        e.AddUnique(alt);
                        e.Alternate.Add(alt);
                    }
                }
                foreach (var ix in r.UniqueIndexes)
                {
                    if (Mapped(ix.Properties) is List<IPropertySymbol> index)
                    {
                        switch (FilterKind(ix, r, out var among))
                        {
                            case IndexFilter.None when among.Count == 0: e.AddUnique(index); break;
                            case IndexFilter.QueryFilter when among.Count == 0: e.UniqueWhereFiltered.Add(index); break;
                        }
                    }
                }
                foreach (var p in r.Properties)
                {
                    if (p.Shadow || !props.TryGetValue(p.Name, out var symbol))
                    {
                        if (p.Shadow && TypeOf(compilation, p.ClrType) is ITypeSymbol shadow)
                        {
                            e.Shadow[p.Name] = shadow;
                            if (!p.Nullable)
                            {
                                e.ShadowNotNull.Add(p.Name);
                            }
                            if (p.Plain && p.Column != null && !r.UniqueIndexes.Any(ix => ix.Filter?.Contains(p.Column, System.StringComparison.OrdinalIgnoreCase) == true))
                            {
                                e.ShadowPlain.Add(p.Name);
                            }
                        }
                        continue;
                    }
                    var def = symbol.OriginalDefinition;
                    e.Configured.Add(def);
                    e.Columns.Add(def);
                    e.ModelNullable[def] = p.Nullable;
                    if (p.Converted)
                    {
                        e.Converted.Add(def);
                    }
                    if (p.Generated)
                    {
                        e.Generated.Add(def);
                    }
                    if (p.Token)
                    {
                        e.AddToken(symbol);
                    }
                    if (p.RowVersion)
                    {
                        e.AddRowVersion(symbol);
                    }
                }
                foreach (var nav in e.References.Concat(e.Collections))
                {
                    _inverses.Remove(nav.OriginalDefinition);
                    _oneToOne.Remove(nav.OriginalDefinition);
                    _unreadNavigations.Remove(nav);
                }
                _unreadEntities.Remove(e.Type.OriginalDefinition);
            }
            foreach (var fk in runtime.ForeignKeys)
            {
                if (fk.Dependent == null || fk.Principal == null || EntityType(compilation, fk.Dependent) is not INamedTypeSymbol dt || EntityOf(dt) is not Entity d ||
                    EntityType(compilation, fk.Principal) is not INamedTypeSymbol pt || EntityOf(pt) is not Entity p || !read.ContainsKey(d) || !read.ContainsKey(p))
                {
                    continue;
                }
                p.Dependents.Add(d);
                var toPrincipal = fk.ToPrincipal == null ? null : PropertiesOf(d.Type).FirstOrDefault(x => x.Name == fk.ToPrincipal);
                var toDependent = fk.ToDependent == null ? null : PropertiesOf(p.Type).FirstOrDefault(x => x.Name == fk.ToDependent);
                Pair(toPrincipal, toDependent);
                foreach (var part in fk.Properties.Select(n => PropertiesOf(d.Type).FirstOrDefault(x => x.Name == n)).Where(x => x != null))
                {
                    _keyLinks.Add((part, p, toPrincipal, toDependent));
                }
                if (toPrincipal != null)
                {
                    d.ReferenceColumns[toPrincipal] = fk.Properties;
                }
                if (toDependent != null && !fk.Unique && NavigationTarget(toDependent.Type, out bool held) != null && held)
                {
                    p.OneToMany.Add(toDependent.OriginalDefinition);
                }
                if (fk.Unique)
                {
                    // (its unique index: of all rows, or of those the dependent's query filter keeps)
                    var index = read[d].UniqueIndexes.FirstOrDefault(ix => ix.Properties.SequenceEqual(fk.Properties));
                    var kind = index == null ? IndexFilter.None : FilterKind(index, read[d], out var unless) is var k && unless.Count == 0 ? k : IndexFilter.Other;
                    foreach (var end in new[] { toPrincipal, toDependent }.Where(x => x != null))
                    {
                        if (kind == IndexFilter.None)
                        {
                            _oneToOne.Add(end.OriginalDefinition);
                        }
                        else if (kind == IndexFilter.QueryFilter)
                        {
                            _oneToOneWhereFiltered.Add(end.OriginalDefinition);
                        }
                    }
                }
                // (a foreign key of one property of the class, to the principal's key)
                if (fk.Properties.Count == 1 && p.Key.Count == 1 && fk.PrincipalKey.Count == 1 && fk.PrincipalKey[0] == p.Key[0].Name &&
                    PropertiesOf(d.Type).FirstOrDefault(x => x.Name == fk.Properties[0]) is IPropertySymbol column)
                {
                    if (toPrincipal != null)
                    {
                        d.ForeignKeys[toPrincipal] = column;
                    }
                    if (toDependent != null && NavigationTarget(toDependent.Type, out bool many) != null && many)
                    {
                        p.CollectionKeys[toDependent] = column;
                    }
                }
            }
            FromRuntime = runtime.Failures.Count == 0;
            _runtimeAsyncGenerators = runtime.AsyncGenerators;
            if (FromRuntime)
            {
                Unread.Clear();
            }
        }

        private enum IndexFilter { None, QueryFilter, Other }

        /// <summary>
        /// What a unique index's filter leaves of its uniqueness. Each conjunct that a column of the index IS NOT NULL
        /// leaves it whole (a row a value not null fixes meets it). Each that a bool column is false, where the entity's
        /// query filter says so of every row, leaves it among the rows the query filter keeps. Each that a column is a
        /// value the model knows, or isn't one (Index.Held, Index.Excluded), leaves it among the rows that hold that
        /// value there, or don't (among). Any other: nothing.
        /// </summary>
        private static IndexFilter FilterKind(EfRuntimeModel.Index ix, EfRuntimeModel.Entity e, out List<(string column, EfRuntimeModel.StoredValue value, bool holds)> among)
        {
            among = new List<(string, EfRuntimeModel.StoredValue, bool)>();
            if (string.IsNullOrWhiteSpace(ix.Filter))
            {
                return IndexFilter.None;
            }
            var kind = IndexFilter.None;
            foreach (var conjunct in Regex.Split(ix.Filter, @"\s+AND\s+", RegexOptions.IgnoreCase))
            {
                var c = conjunct.Trim().Trim('(', ')').Trim();
                if (Regex.Match(c, @"^[\[""`]?(\w+)[\]""`]?\s+IS\s+NOT\s+NULL$", RegexOptions.IgnoreCase) is { Success: true } notNull &&
                    e.Properties.Any(p => p.Column == notNull.Groups[1].Value && ix.Properties.Contains(p.Name)))
                {
                    continue;
                }
                if ((Regex.Match(c, @"^[\[""`]?(\w+)[\]""`]?\s*=\s*(?:0|FALSE|CAST\(0 AS bit\))$", RegexOptions.IgnoreCase) is { Success: true } isFalse ||
                     (isFalse = Regex.Match(c, @"^NOT\s+[\[""`]?(\w+)[\]""`]?$", RegexOptions.IgnoreCase)).Success) &&
                    e.Properties.FirstOrDefault(p => p.Column == isFalse.Groups[1].Value) is { ClrType: "System.Boolean" } flag && e.FilteredFalse.Contains(flag.Name))
                {
                    kind = IndexFilter.QueryFilter;
                    continue;
                }
                if (Regex.Match(c, EfRuntimeModel.Unequal, RegexOptions.IgnoreCase) is { Success: true } unequal && e.Properties.FirstOrDefault(p => p.Column == unequal.Groups[1].Value) is { } left &&
                    ix.Excluded.FirstOrDefault(x => x.Property == left.Name) is { Value: { } value })
                {
                    among.Add((left.Name, value, false));
                    continue;
                }
                if (Regex.Match(c, EfRuntimeModel.Equal, RegexOptions.IgnoreCase) is { Success: true } equal && e.Properties.FirstOrDefault(p => p.Column == equal.Groups[1].Value) is { } only &&
                    ix.Held.FirstOrDefault(x => x.Property == only.Name) is { Value: { } held })
                {
                    among.Add((only.Name, held, true));
                    continue;
                }
                return IndexFilter.Other;
            }
            return kind;
        }

        /// <summary>
        /// An entity's class by its reflection name: a class of the compilation, or a generic one of such arguments (a
        /// library's, IdentityUser`1[[System.Int64, ...]]).
        /// </summary>
        private static INamedTypeSymbol EntityType(Compilation compilation, string name)
        {
            int open = name.IndexOf("[[", StringComparison.Ordinal);
            if (open < 0)
            {
                return compilation.GetTypeByMetadataName(name) is INamedTypeSymbol { IsGenericType: false, TypeKind: TypeKind.Class } plain ? plain : null;
            }
            if (compilation.GetTypeByMetadataName(name.Substring(0, open)) is not INamedTypeSymbol { TypeKind: TypeKind.Class } definition)
            {
                return null;
            }
            // (each argument [Name, Assembly...]: a class or a struct that isn't generic itself)
            var arguments = Regex.Matches(name.Substring(open + 1), @"\[([^,\[\]]+),[^\[\]]*\]").Select(m => compilation.GetTypeByMetadataName(m.Groups[1].Value)).ToList();
            return arguments.Count == definition.Arity && arguments.All(a => a != null) ? definition.Construct(arguments.ToArray<ITypeSymbol>()) : null;
        }

        /// <summary>A CLR type by its reflection name: a type of the compilation, or Nullable of one.</summary>
        private static ITypeSymbol TypeOf(Compilation compilation, string name)
        {
            if (name == null)
            {
                return null;
            }
            var nullable = Regex.Match(name, @"^System\.Nullable`1\[\[([^,\]]+)");
            if (nullable.Success)
            {
                return compilation.GetTypeByMetadataName(nullable.Groups[1].Value) is INamedTypeSymbol inner
                    ? compilation.GetSpecialType(SpecialType.System_Nullable_T).Construct(inner) : null;
            }
            return name.Contains('[') ? null : compilation.GetTypeByMetadataName(name);
        }
    }
}
