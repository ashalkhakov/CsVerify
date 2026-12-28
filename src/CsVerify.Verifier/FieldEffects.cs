using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.Operations;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace CsVerify.Verifier
{
    /// <summary>
    /// Mutable object state. An instance field (or auto-property) of a class declared in the sources is a "heap
    /// field": a map from object to value, which assignments update. A call may change only the heap fields its
    /// callee (or anything it reaches) writes, an inferred frame condition per field, as for arrays.
    /// </summary>
    internal sealed class FieldEffects
    {
        /// <summary>What one method does to heap fields, directly (callees are listed, not included).</summary>
        private sealed class Direct
        {
            public readonly HashSet<ISymbol> Reads = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            public readonly HashSet<ISymbol> Writes = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            /// <summary>A constructor's writes to fields of the object it builds (<c>this.F = ...</c>).</summary>
            public readonly HashSet<ISymbol> SelfWrites = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            public readonly HashSet<IMethodSymbol> Callees = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            /// <summary>A constructor's: the one it runs on the same object first (this(...), or base(...), written or not).</summary>
            public IMethodSymbol Chained;
            /// <summary>The static constructors that may run first, of the types whose static members or constructors it uses.</summary>
            public readonly HashSet<IMethodSymbol> Starts = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            /// <summary>The type whose code this is: running, it is initialized, or being so.</summary>
            public INamedTypeSymbol Of;
            /// <summary>May write any heap field (a virtual call, a library call handed a callback or an object).</summary>
            public bool All;
            /// <summary>And not only because a library runs code it is handed: a virtual call of the program's, a constructor not known.</summary>
            public bool AllItself;

            public bool AddCallee(IMethodSymbol callee) => Callees.Add(callee);

            public bool AddRead(ISymbol read) => Reads.Add(read);

            /// <summary>It uses a member: the member's type is initialized first.</summary>
            public void AddUse(ISymbol used)
            {
                Starts.UnionWith(StaticInitialization.AllBefore(used, Of));
            }

            public bool AddSelfWrite(ISymbol selfWrite) => SelfWrites.Add(selfWrite);

            public bool AddWrite(ISymbol write) => Writes.Add(write);

            public void AddWrites(IEnumerable<ISymbol> other) => Writes.UnionWith(other);
        }

        private readonly Engine _engine;
        private readonly Dictionary<IMethodSymbol, Direct> _direct = new Dictionary<IMethodSymbol, Direct>(SymbolEqualityComparer.Default);

        public FieldEffects(Engine engine)
        {
            _engine = engine;
        }

        /// <summary>
        /// A member stored as mutable object state: an instance field or auto-property of a source class, or a mutable
        /// static field of one (the field of a single object, <see cref="IsStaticField"/>).
        /// </summary>
        public static bool IsHeapField(ISymbol s)
        {
            if (s == null || !(s.ContainingType is INamedTypeSymbol t) || t.TypeKind != TypeKind.Class)
            {
                return false;
            }
            // (an auto-property of an entity class of a referenced assembly)
            if (s is IPropertySymbol mp && MetadataEntities.Current?.Fields.Contains(mp.OriginalDefinition) == true)
            {
                return true;
            }
            if (t.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace || s.DeclaringSyntaxReferences.Length == 0)
            {
                return false;
            }
            if (s.IsStatic)
            {
                // (a static auto-property is the static field the compiler keeps it in: mutable where it has a setter)
                return s is IFieldSymbol sf ? !sf.IsConst && !sf.IsReadOnly && !sf.IsImplicitlyDeclared : s is IPropertySymbol { SetMethod: not null } sp && IsAutoProperty(sp);
            }
            switch (s)
            {
                case IFieldSymbol f:
                    return !f.IsConst && !f.IsImplicitlyDeclared;
                case IPropertySymbol p:
                    if (p.IsIndexer || p.IsAbstract || p.IsVirtual && !EntityVirtual(p) || p.IsOverride)
                    {
                        return false;
                    }
                    return IsAutoProperty(p);
                default:
                    return false;
            }
        }

        /// <summary>
        /// An auto-property: accessors without bodies, declared as a property. A positional one is a data record's value;
        /// of a record that others may derive from, or that derives from such a one, it is an object's, as any other.
        /// </summary>
        public static bool IsAutoProperty(IPropertySymbol p) =>
            !p.IsIndexer && p.DeclaringSyntaxReferences.Length > 0 && (DataTypes.IsPositional(p) && IsOpenRecord(p.ContainingType) ||
            p.DeclaringSyntaxReferences.All(r => r.GetSyntax() is PropertyDeclarationSyntax pd && pd.AccessorList != null &&
                                                 pd.AccessorList.Accessors.All(a => a.Body == null && a.ExpressionBody == null)));

        /// <summary>A record class with one neither sealed nor abstract among it and its bases: never data, as its values may have more to them.</summary>
        private static bool IsOpenRecord(INamedTypeSymbol t)
        {
            for (; t is { IsRecord: true, TypeKind: TypeKind.Class }; t = t.BaseType)
            {
                if (!t.IsSealed && !t.IsAbstract)
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>
        /// A static member set once, where its class is initialized, and read ever after: a static readonly field, or a
        /// static auto-property without a setter (the readonly field the compiler keeps it in).
        /// </summary>
        public static bool IsStaticFixed(ISymbol s) =>
            s is IFieldSymbol { IsStatic: true, IsReadOnly: true } || s is IPropertySymbol { IsStatic: true, SetMethod: null } p && IsAutoProperty(p);

        /// <summary>
        /// A virtual property of an entity class nothing overrides: a source class, and EF's proxies, where the program
        /// references them (UseLazyLoadingProxies' would load it where it's read). As a property not virtual (#129).
        /// </summary>
        private static bool EntityVirtual(IPropertySymbol p)
        {
            var c = Boogie.KernelTypes.Compilation;
            if (Boogie.KernelTypes.Ef?.EntityOf(p.ContainingType) == null || c == null ||
                c.ReferencedAssemblyNames.Any(a => a.Name == "Microsoft.EntityFrameworkCore.Proxies"))
            {
                return false;
            }
            if (_entityVirtualOf != c)
            {
                _entityVirtualOf = c;
                _entityVirtual = new Dictionary<ISymbol, bool>(SymbolEqualityComparer.Default);
            }
            if (!_entityVirtual.TryGetValue(p.OriginalDefinition, out var known))
            {
                _entityVirtual[p.OriginalDefinition] = known = NotOverridden(c, p);
            }
            return known;
        }

        [System.ThreadStatic] private static Compilation _entityVirtualOf;
        [System.ThreadStatic] private static Dictionary<ISymbol, bool> _entityVirtual;

        private static bool NotOverridden(Compilation c, IPropertySymbol p)
        {
            return !c.SyntaxTrees.SelectMany(t => t.GetRoot().DescendantNodes().OfType<PropertyDeclarationSyntax>())
                .Any(d => d.Identifier.Text == p.Name && d.Modifiers.Any(m => m.Text == "override") &&
                          c.ModelOf(d.SyntaxTree).GetDeclaredSymbol(d) is IPropertySymbol o && SymbolEqualityComparer.Default.Equals(o.OverriddenProperty?.OriginalDefinition, p.OriginalDefinition));
        }

        /// <summary>
        /// A mutable static field: a heap field of the statics object, the null reference (no object is null, so it
        /// aliases none). It needs no permission; a call changes it if the callee (or anything it reaches) writes it.
        /// </summary>
        public static bool IsStaticField(ISymbol s) => s.IsStatic && IsHeapField(s);

        public static ISymbol Key(ISymbol s) => s.OriginalDefinition;

        private List<ISymbol> _allFields;

        /// <summary>Every heap field in the sources, and the [Model] functions (ghost fields of external objects).</summary>
        public IReadOnlyList<ISymbol> AllFields() => _allFields ??= _engine.SourceTypes
            .SelectMany(t => t.GetMembers()).Where(IsHeapField).Select(Key).Concat(_engine.Models)
            .Concat(MetadataEntities.Current?.Fields ?? Enumerable.Empty<ISymbol>()).Distinct(SymbolEqualityComparer.Default).ToList();

        /// <summary>
        /// The [Model] functions a call of a library member may change: all of them (within its Spec.Modifies, if its
        /// stub has one), except those over strings and structs, whose values never change. A stub without Spec.Modifies changes none,
        /// except a constructor, which sets up the new object's.
        /// </summary>
        private IEnumerable<ISymbol> MutableModels() =>
            _engine.Models.Where(m => m.Parameters[0].Type.SpecialType != SpecialType.System_String && !m.Parameters[0].Type.IsValueType);

        /// <summary>The model functions of a stub's own type (a list's, for List's stub; none for Array's).</summary>
        private IEnumerable<ISymbol> ModelsOf(INamedTypeSymbol type) =>
            MutableModels().Cast<IMethodSymbol>().Where(x => x.Parameters[0].Type is INamedTypeSymbol o &&
                (DataTypes.Derives(o.OriginalDefinition, type.OriginalDefinition) || DataTypes.Derives(type.OriginalDefinition, o.OriginalDefinition)));

        /// <summary>
        /// May a library method without a stub change model state: is it handed (as its receiver, an argument or a
        /// type argument) something that may be, or lead to, an object with [Model] functions?
        /// </summary>
        private bool MayTouchModels(IMethodSymbol m) =>
            _engine.Models.Count > 0 &&
            (m.Parameters.Any(p => ReachesModels(p.Type)) || !m.IsStatic && m.MethodKind != MethodKind.Constructor && ReachesModels(m.ContainingType) ||
             m.ContainingType.TypeArguments.Concat(m.TypeArguments).Any(ReachesModels));

        /// <summary>Could a value of this type be, or hold where a library can reach it, an object with [Model] functions?</summary>
        private bool ReachesModels(ITypeSymbol t)
        {
            if (_engine.Models.Count == 0)
            {
                return false;
            }
            switch (t)
            {
                case null: return false;
                case IArrayTypeSymbol a: return ReachesModels(a.ElementType);
                case ITypeParameterSymbol p: return !Boogie.KernelTypes.IsQuiet(p);
            }
            if (t.SpecialType == SpecialType.System_String || t.SpecialType == SpecialType.System_Object || t.TypeKind == TypeKind.Interface || t.TypeKind == TypeKind.Delegate)
            {
                return t.SpecialType != SpecialType.System_String;
            }
            // (a model of any object, Tracker.Unshared(object): of no type in particular, #129)
            var modeled = _engine.Models.Select(x => (x.Parameters[0].Type as INamedTypeSymbol)?.OriginalDefinition).Where(x => x != null && x.SpecialType != SpecialType.System_Object);
            if (modeled.Any(x => DataTypes.Derives(t, x) || DataTypes.Derives(x, t)))
            {
                return true;
            }
            return t is INamedTypeSymbol n && n.TypeArguments.Any(ReachesModels);
        }

        private List<INamedTypeSymbol> _ownable;

        /// <summary>
        /// Can an object of this type sit inside an ownership tree (some [Owns] field holds it)? If not, every such
        /// object is the root of its own tree, and a call changes only the ones whose views it gets.
        /// </summary>
        public bool CanBeOwned(ITypeSymbol type)
        {
            _ownable ??= _engine.SourceTypes.SelectMany(t => t.GetMembers().OfType<IFieldSymbol>())
                .Where(SpecSymbols.IsOwnsField).Select(f => (f.Type as INamedTypeSymbol)?.OriginalDefinition).Where(t => t != null).ToList();
            return _ownable.Any(o => DataTypes.Derives(type, o) || DataTypes.Derives(o, type));
        }

        private List<ISymbol> _owned;

        /// <summary>Every heap field of an [Owned] class in the sources.</summary>
        public IReadOnlyList<ISymbol> OwnedFields() => _owned ??= _engine.SourceTypes
            .Where(SpecSymbols.IsOwned).SelectMany(t => t.GetMembers()).Where(m => !m.IsStatic && IsHeapField(m)).Select(Key)
            .Distinct(SymbolEqualityComparer.Default).ToList();

        /// <summary>The heap fields of a class and its source base classes.</summary>
        public static IEnumerable<ISymbol> FieldsOf(ITypeSymbol type)
        {
            for (var t = (type as INamedTypeSymbol)?.OriginalDefinition; t != null; t = t.BaseType?.OriginalDefinition)
            {
                foreach (var m in t.GetMembers())
                {
                    if (!m.IsStatic && IsHeapField(m))
                    {
                        yield return Key(m);
                    }
                }
            }
        }

        /// <summary>
        /// A method as effects are keyed: a source method by its definition, a library method as called (what a
        /// generic one may do depends on its type arguments).
        /// </summary>
        private IMethodSymbol Normal(IMethodSymbol m)
        {
            m = m.ReducedFrom ?? m;
            return m.DeclaringSyntaxReferences.Length > 0 || m.OriginalDefinition.DeclaringSyntaxReferences.Length > 0 ? m.OriginalDefinition : m;
        }

        private Direct DirectOf(IMethodSymbol m)
        {
            m = Normal(m);
            if (_direct.TryGetValue(m, out var d))
            {
                return d;
            }
            _direct[m] = d = new Direct { Of = m.ContainingType };
            // (a type's initialization: its static initializers, and its static constructor's body)
            if (m.MethodKind == MethodKind.StaticConstructor && m.ContainingType.DeclaringSyntaxReferences.Length > 0)
            {
                Walk(d, m, StaticInitialization.CodeOf(m.ContainingType).ToList());
                return d;
            }
            // which body a virtual or interface call runs is not known statically: anything may be written
            if (Engine.IsOverridable(m))
            {
                d.All = d.AllItself = true;
            }
            // a data value's constructor builds a value: it changes no state (its header's computed base arguments are pure)
            // (but one that chains to another computes what it hands on: its arguments are read as any code is)
            if (m.MethodKind == MethodKind.Constructor && _engine.Data.IsData(m.ContainingType) && !DataTypes.Delegates(m))
            {
                return d;
            }
            // a constructor nobody wrote a body for (an implicit one, a primary one): its class's initializers, then its
            // base's constructor
            if (IsInstanceConstructor(m) && m.ContainingType.DeclaringSyntaxReferences.Length > 0 &&
                (m.IsImplicitlyDeclared || m.DeclaringSyntaxReferences.Any(r => r.GetSyntax() is TypeDeclarationSyntax)))
            {
                Walk(d, m, Construction(d, m, null));
                // (a record's primary one: the properties its parameters declare)
                foreach (var p in m.Parameters.Where(_ => m.ContainingType.IsRecord))
                {
                    foreach (var property in m.ContainingType.GetMembers(p.Name).OfType<IPropertySymbol>().Where(x => DataTypes.IsPositional(x) && IsHeapField(x)))
                    {
                        d.AddSelfWrite(Key(property));
                    }
                }
                return d;
            }
            // a virtual member may run any override: they are all reachable from it
            if (Engine.IsOverridable(m))
            {
                foreach (var o in Overrides(m))
                {
                    d.AddCallee(o);
                }
            }
            // (a record's positional property: the compiler writes its accessors, which read its field and set it)
            if (m.AssociatedSymbol is IPropertySymbol positional && DataTypes.IsPositional(positional))
            {
                if (m.MethodKind == MethodKind.PropertySet && IsHeapField(positional))
                {
                    d.AddWrite(Key(positional));
                }
                return d;
            }
            var c = _engine.ContractOf(m.OriginalDefinition);
            if (c.Header != null)
            {
                ByHeader(d, m, c);
                d.AllItself = d.All;
                return d;
            }
            if (!c.HasSource || c.IsStub)
            {
                // a library method cannot name user fields; it can reach them only by running user code it is handed
                // (its receiver included: a delegate's Invoke)
                d.All = (RunsUserCode(m) || Boogie.Lowering.IsStaticInterfaceMember(m)) && !c.IsPure; // (a [Pure] stub says it has no effects: trusted, like all it says)
                LibraryModels(d, m, c);
                return d;
            }
            var bodies = new List<SyntaxNode> { c.Declaration };
            if (IsInstanceConstructor(m))
            {
                bodies.AddRange(Construction(d, m, c.Declaration as ConstructorDeclarationSyntax));
            }
            Walk(d, m, bodies);
            // (a trusted method that says it changes nothing: its contract is taken for its body, its frame too)
            if (c.IsTrusted && c.ModifiesNothing)
            {
                var trusted = new Direct { Of = d.Of };
                trusted.Reads.UnionWith(d.Reads);
                trusted.Starts.UnionWith(d.Starts);
                return _direct[m] = trusted;
            }
            return d;
        }

        /// <summary>
        /// A library member whose library says what it writes: that, and what the program's own code does where the
        /// library runs it (which it couldn't know).
        /// </summary>
        private void ByHeader(Direct d, IMethodSymbol m, Contract c)
        {
            d.All |= c.Header.WritesAnything || RunsOwnCode(m) && !c.IsPure;
            foreach (var name in c.Header.Writes)
            {
                // (a model function of a library not referenced here: any)
                if (ModelNamed(name) is ISymbol model)
                {
                    d.AddWrite(model);
                }
                else
                {
                    d.All = true;
                }
            }
            if (m.MethodKind == MethodKind.Constructor)
            {
                foreach (var model in ModelsOf(m.ContainingType))
                {
                    d.AddSelfWrite(model);
                }
            }
            if (c.IsStub)
            {
                AddModelReads(d, c);
            }
        }

        /// <summary>A model function's name in a spec assembly's headers.</summary>
        internal static string ModelName(IMethodSymbol model) => model.ContainingType.ToDisplayString() + "." + model.Name;

        private Dictionary<string, ISymbol> _modelsByName;

        private ISymbol ModelNamed(string name)
        {
            _modelsByName ??= _engine.Models.GroupBy(ModelName).ToDictionary(g => g.Key, g => (ISymbol)g.First());
            return _modelsByName.TryGetValue(name, out var model) ? model : null;
        }

        /// <summary>
        /// May a verified library's member run the program's code where its library didn't count on it? What it does
        /// with a delegate, an object of any class, a type parameter's value or its own interface's, the library's
        /// header says; that a class or a collection interface has a class of the program's below it, it can't.
        /// </summary>
        private bool RunsOwnCode(IMethodSymbol m)
        {
            bool Counted(ITypeSymbol t) => t is ITypeParameterSymbol || t.TypeKind == TypeKind.Delegate || t.SpecialType == SpecialType.System_Object ||
                t.TypeKind == TypeKind.Interface && SymbolEqualityComparer.Default.Equals(t.ContainingAssembly, m.ContainingAssembly);
            var definition = m.OriginalDefinition;
            return definition.Parameters.Any(p => !Counted(p.Type) && HandsOver(p.Type, false)) || !m.IsStatic && !Counted(definition.ContainingType) && HandsOver(definition.ContainingType, false);
        }

        private static bool IsInstanceConstructor(IMethodSymbol m) => m.MethodKind == MethodKind.Constructor && !m.IsStatic;

        /// <summary>The instance members of a class (or its static ones) that have an initializer, each with it.</summary>
        internal static IEnumerable<(ISymbol member, EqualsValueClauseSyntax init)> Initializers(INamedTypeSymbol type, bool ofStatic = false)
        {
            foreach (var member in type.GetMembers().Where(x => x.IsStatic == ofStatic && (x is IFieldSymbol || x is IPropertySymbol)))
            {
                foreach (var syntax in member.DeclaringSyntaxReferences.Select(r => r.GetSyntax()))
                {
                    if (((syntax as VariableDeclaratorSyntax)?.Initializer ?? (syntax as PropertyDeclarationSyntax)?.Initializer) is EqualsValueClauseSyntax init)
                    {
                        yield return (member, init);
                    }
                }
            }
        }

        /// <summary>The constructor an implicit base() runs: the base class's that takes no argument (none: object's, or none found).</summary>
        internal static IMethodSymbol ImplicitBase(INamedTypeSymbol type)
        {
            var b = type.BaseType;
            if (type.TypeKind != TypeKind.Class || b == null || b.SpecialType == SpecialType.System_Object)
            {
                return null;
            }
            return b.InstanceConstructors.FirstOrDefault(x => x.Parameters.Length == 0) ??
                   b.InstanceConstructors.FirstOrDefault(x => x.Parameters.All(p => p.IsOptional || p.IsParams));
        }

        /// <summary>
        /// What a constructor runs before its body, as C# has it: its class's initializers (which set the new object's
        /// members), then its base's constructor on the same object (base(...), written or not); one that chains to
        /// this(...) runs that one instead. Gives the code of it there is to read: the initializers' values, and a
        /// primary constructor's base arguments.
        /// </summary>
        private List<SyntaxNode> Construction(Direct d, IMethodSymbol ctor, ConstructorDeclarationSyntax declared)
        {
            var code = new List<SyntaxNode>();
            var type = ctor.ContainingType.OriginalDefinition;
            IMethodSymbol chained = null;
            bool toThis = false;
            if (declared?.Initializer is ConstructorInitializerSyntax ci)
            {
                chained = _engine.ModelOf(ci.SyntaxTree).GetSymbolInfo(ci).Symbol as IMethodSymbol;
                toThis = ci.ThisOrBaseKeyword.IsKind(SyntaxKind.ThisKeyword);
            }
            else
            {
                foreach (var based in ctor.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).OfType<TypeDeclarationSyntax>()
                             .SelectMany(td => td.BaseList?.Types.OfType<PrimaryConstructorBaseTypeSyntax>() ?? Enumerable.Empty<PrimaryConstructorBaseTypeSyntax>()))
                {
                    chained = _engine.ModelOf(based.SyntaxTree).GetSymbolInfo(based).Symbol as IMethodSymbol;
                    code.Add(based.ArgumentList);
                }
                chained ??= ImplicitBase(type);
            }
            if (!toThis)
            {
                foreach (var (member, init) in Initializers(type))
                {
                    if (IsHeapField(member))
                    {
                        d.AddSelfWrite(Key(member));
                    }
                    code.Add(init.Value);
                }
            }
            if (chained != null)
            {
                d.Chained = Normal(chained);
                AddCallee(d, chained);
            }
            return code;
        }

        /// <summary>
        /// What code does, read off it: the fields it reads and writes, and everything it calls, written as a call or
        /// not (an accessor, an operator, a conversion, Deconstruct, an enumerator's members, Dispose, ToString).
        /// </summary>
        private void Walk(Direct d, IMethodSymbol m, List<SyntaxNode> bodies)
        {
            bool ctor = m != null && IsInstanceConstructor(m), starting = m?.MethodKind == MethodKind.StaticConstructor;
            SemanticModel Model(SyntaxNode n) => _engine.ModelOf(n.SyntaxTree);
            // (its body, and the lambdas and methods it hands a library member: the member runs them, so what they
            // do, it does; the member itself is judged by what each call hands it)
            var handed = new Dictionary<InvocationExpressionSyntax, IInvocationOperation>();
            // (nameof(x.P): a constant, which reads and runs nothing)
            var named = new List<SyntaxNode>();
            for (int k = 0; k < bodies.Count; k++)
            {
                foreach (var inv in Within(bodies[k]).Prepend(bodies[k]).OfType<InvocationExpressionSyntax>())
                {
                    if (inv.Expression is IdentifierNameSyntax { Identifier.Text: "nameof" } && Model(inv).GetOperation(inv) is INameOfOperation)
                    {
                        named.Add(inv);
                        continue;
                    }
                    if (Model(inv).GetOperation(inv) is IInvocationOperation op && DelegatesHanded(op) is List<IOperation> delegates)
                    {
                        handed[inv] = op;
                        foreach (var made in delegates)
                        {
                            if (MethodHanded(made) is IMethodSymbol method)
                            {
                                AddCallee(d, method);
                            }
                            else
                            {
                                bodies.Add(made.Syntax);
                            }
                        }
                    }
                }
            }
            foreach (var node in bodies.SelectMany(b => Within(b).Prepend(b)).Where(n => !named.Any(x => x.SyntaxTree == n.SyntaxTree && x.Span.Contains(n.Span))))
            {
                var model = Model(node);
                if (node is SimpleNameSyntax used)
                {
                    d.AddUse(model.GetSymbolInfo(used).Symbol);
                }
                switch (node)
                {
                    case SimpleNameSyntax name when model.GetSymbolInfo(name).Symbol is ISymbol s && IsHeapField(s):
                    {
                        // the whole access (o.F or F) and whether it is assigned
                        ExpressionSyntax access = name.Parent is MemberAccessExpressionSyntax ma && ma.Name == name ? ma : (ExpressionSyntax)name;
                        var (read, write) = Usage(access, model);
                        var key = Key(s);
                        if (read)
                        {
                            d.AddRead(key);
                        }
                        // (reading an atomic field moves what the reader knows of it on, past the others' steps)
                        if (write || read && Atomics.IsAtomic(s))
                        {
                            bool onThis = !s.IsStatic && (access is SimpleNameSyntax || access is MemberAccessExpressionSyntax mt && mt.Expression is ThisExpressionSyntax);
                            // (a type's initialization: of its own static members, which nothing has used yet; of an object it makes)
                            bool unused = starting && (s.IsStatic ? SymbolEqualityComparer.Default.Equals(s.ContainingType, m.ContainingType)
                                : access.Parent is AssignmentExpressionSyntax { Parent: InitializerExpressionSyntax made } set && set.Left == access && made.IsKind(SyntaxKind.ObjectInitializerExpression));
                            if (ctor && onThis || unused)
                            {
                                d.AddSelfWrite(key);
                            } else
                            {
                                d.AddWrite(key);
                            }
                        }
                        break;
                    }
                    // a property or an indexer with accessors of its own (list.Count, list[i], a computed one): they run
                    case ExpressionSyntax pe when (pe is SimpleNameSyntax || pe is ElementAccessExpressionSyntax) &&
                                                  model.GetSymbolInfo(pe).Symbol is IPropertySymbol sp:
                    {
                        ExpressionSyntax access = pe.Parent is MemberAccessExpressionSyntax pm && pm.Name == pe ? pm : pe;
                        var (read, write) = Usage(access, model);
                        bool library = sp.OriginalDefinition.DeclaringSyntaxReferences.Length == 0;
                        // (one that gives a reference is read to be written)
                        if ((read || sp.RefKind != RefKind.None) && sp.GetMethod != null && (library ? _engine.HasStub(sp.GetMethod) || _engine.HasHeader(sp.GetMethod) : true))
                        {
                            AddCallee(d, sp.GetMethod);
                        }
                        if (write && sp.SetMethod != null)
                        {
                            AddCallee(d, sp.SetMethod);
                        }
                        break;
                    }
                    case InvocationExpressionSyntax inv when model.GetSymbolInfo(inv).Symbol is IMethodSymbol callee:
                        if (SpecSymbols.IsModel(callee.ReducedFrom ?? callee.OriginalDefinition))
                        {
                            d.AddRead((callee.ReducedFrom ?? callee).OriginalDefinition);
                        }
                        else if (handed.TryGetValue(inv, out var op))
                        {
                            // (and what else the member is handed may run, as at any library call)
                            var lc = _engine.ContractOf(callee.OriginalDefinition);
                            d.All |= RunsOtherCodeAt(op, v => true) && !lc.IsPure;
                            LibraryModels(d, Normal(callee), lc);
                        }
                        else if (!SpecSymbols.IsSpecClass(callee.ContainingType))
                        {
                            AddCallee(d, callee);
                        }
                        break;
                    case BaseObjectCreationExpressionSyntax oc when model.GetSymbolInfo(oc).Symbol is IMethodSymbol ctorCallee:
                        // (a library's: what it may run is judged by what it is handed here, as at its calls)
                        if (ctorCallee.OriginalDefinition.DeclaringSyntaxReferences.Length == 0 && ctorCallee.ContainingType.DeclaringSyntaxReferences.Length == 0 && !_engine.HasHeader(ctorCallee) &&
                            model.GetOperation(oc) is IObjectCreationOperation making && !RunsOtherCodeAt(ctorCallee, null, making.Arguments, v => false))
                        {
                            d.AddUse(ctorCallee);
                            LibraryModels(d, Normal(ctorCallee), _engine.ContractOf(ctorCallee.OriginalDefinition));
                            break;
                        }
                        AddCallee(d, ctorCallee);
                        break;
                    // (new T(): a constructor not known)
                    case BaseObjectCreationExpressionSyntax any when model.GetTypeInfo(any).Type is ITypeParameterSymbol:
                        d.All = d.AllItself = true;
                        break;
                    // (the calls nobody wrote as calls)
                    case CommonForEachStatementSyntax fe:
                    {
                        var info = model.GetForEachStatementInfo(fe);
                        foreach (var run in new[] { info.GetEnumeratorMethod, info.MoveNextMethod, info.CurrentProperty?.GetMethod, info.DisposeMethod })
                        {
                            AddOwn(d, run);
                        }
                        if (fe is ForEachVariableStatementSyntax fv)
                        {
                            AddDeconstruct(d, model.GetDeconstructionInfo(fv));
                        }
                        break;
                    }
                    case AssignmentExpressionSyntax da when da.Left is TupleExpressionSyntax || da.Left is DeclarationExpressionSyntax:
                        AddDeconstruct(d, model.GetDeconstructionInfo(da));
                        break;
                    case UsingStatementSyntax us:
                        AddDispose(d, us.Expression != null ? model.GetTypeInfo(us.Expression).Type : us.Declaration != null ? model.GetTypeInfo(us.Declaration.Type).Type : null);
                        break;
                    case LocalDeclarationStatementSyntax ud when !ud.UsingKeyword.IsKind(SyntaxKind.None):
                        AddDispose(d, model.GetTypeInfo(ud.Declaration.Type).Type);
                        break;
                    case PositionalPatternClauseSyntax pp:
                        AddOwn(d, model.GetSymbolInfo(pp).Symbol as IMethodSymbol);
                        break;
                    case InterpolationSyntax hole:
                        AddToString(d, model.GetOperation(hole.Expression));
                        break;
                }
                if (node is ExpressionSyntax e && model.GetOperation(e) is IOperation eo)
                {
                    Implied(d, eo);
                    // (the conversions around it, and the calls an initializer's element stands for: operations without syntax of their own)
                    for (var up = eo.Parent; up != null && up.IsImplicit && up.Syntax == e; up = up.Parent)
                    {
                        Implied(d, up);
                    }
                }
            }
        }

        /// <summary>The calls a binary operator applied stands for: the operator's own, and of a string made of an object, its ToString.</summary>
        private void ImpliedByOperator(Direct d, BinaryOperatorKind kind, IMethodSymbol op, ITypeSymbol type, IOperation left, IOperation right)
        {
            AddOwn(d, op);
            if (kind == BinaryOperatorKind.Add && type?.SpecialType == SpecialType.System_String && (op == null || op.ContainingType.SpecialType == SpecialType.System_String))
            {
                AddToString(d, left);
                AddToString(d, right);
            }
        }

        /// <summary>The call an operation stands for, where it is one nobody wrote as a call.</summary>
        private void Implied(Direct d, IOperation op)
        {
            // (found as the program runs: any)
            if (Boogie.Lowering.IsDynamicOperation(op))
            {
                d.All = d.AllItself = true;
                return;
            }
            switch (op)
            {
                case IBinaryOperation b:
                    ImpliedByOperator(d, b.OperatorKind, b.OperatorMethod, b.Type, b.LeftOperand, b.RightOperand);
                    break;
                case IUnaryOperation u:
                    AddOwn(d, u.OperatorMethod);
                    break;
                // (x op= y: what x op y stands for)
                case ICompoundAssignmentOperation ca:
                    ImpliedByOperator(d, ca.OperatorKind, ca.OperatorMethod, ca.Type, ca.Target, ca.Value);
                    break;
                case IIncrementOrDecrementOperation id:
                    AddOwn(d, id.OperatorMethod);
                    break;
                case IConversionOperation cv:
                    AddOwn(d, cv.OperatorMethod);
                    break;
                case IEventAssignmentOperation ea when ea.EventReference is IEventReferenceOperation er:
                    AddOwn(d, ea.Adds ? er.Event.AddMethod : er.Event.RemoveMethod);
                    break;
                // (an element of a collection's initializer: its Add)
                case IInvocationOperation { IsImplicit: true } inv:
                    if (inv.Parent is IObjectOrCollectionInitializerOperation)
                    {
                        AddCallee(d, inv.TargetMethod);
                    }
                    else
                    {
                        AddOwn(d, inv.TargetMethod);
                    }
                    break;
                case IObjectCreationOperation { IsImplicit: true, Constructor: { } made }:
                    AddCallee(d, made);
                    break;
            }
        }

        /// <summary>A member that code runs without naming it: one of the program's, or of a library that says what it writes (another's changes nothing of the program's by itself).</summary>
        private void AddOwn(Direct d, IMethodSymbol run)
        {
            if (run != null && !run.IsImplicitlyDeclared && Known(run))
            {
                AddCallee(d, run);
            }
        }

        /// <summary>Is what a member writes known: from its source, or its library's header of it?</summary>
        private bool Known(IMethodSymbol m) => (m.ReducedFrom ?? m).OriginalDefinition.DeclaringSyntaxReferences.Length > 0 || _engine.HasHeader(m);

        private void AddDeconstruct(Direct d, DeconstructionInfo info)
        {
            AddOwn(d, info.Method);
            foreach (var nested in info.Nested)
            {
                AddDeconstruct(d, nested);
            }
        }

        /// <summary>Leaving a using: the Dispose of what it holds (an object that may be of any class: any).</summary>
        private void AddDispose(Direct d, ITypeSymbol held)
        {
            if (held == null)
            {
                return;
            }
            for (var b = held; b != null; b = b.BaseType)
            {
                if (b.GetMembers("Dispose").Concat(b.GetMembers("DisposeAsync")).OfType<IMethodSymbol>()
                        .FirstOrDefault(x => x.Parameters.Length == 0 && Known(x)) is IMethodSymbol own)
                {
                    AddCallee(d, own);
                    return;
                }
            }
            d.All |= HandsOver(held);
        }

        /// <summary>May making a string of a value of this type (its ToString) change something of the program's?</summary>
        public bool StringOfWrites(ITypeSymbol t) => t != null && t.SpecialType != SpecialType.System_String && HandsOver(t);

        /// <summary>A value made a string: its ToString, the program's where its class has one, else whatever its object's class has.</summary>
        private void AddToString(Direct d, IOperation value)
        {
            if (value == null)
            {
                return;
            }
            while (value is IConversionOperation { IsImplicit: true } boxed)
            {
                value = boxed.Operand;
            }
            var t = value.Type;
            if (t == null || t.SpecialType == SpecialType.System_String)
            {
                return;
            }
            for (var b = t; b != null; b = b.BaseType)
            {
                if (b.GetMembers("ToString").OfType<IMethodSymbol>().FirstOrDefault(x => x.Parameters.Length == 0 && !x.IsImplicitlyDeclared && Known(x)) is IMethodSymbol own)
                {
                    AddCallee(d, own);
                    return;
                }
            }
            d.All |= HandsOver(t);
        }

        /// <summary>A body's nodes, but a lambda's or an anonymous method's inside it.</summary>
        private static IEnumerable<SyntaxNode> Within(SyntaxNode body) => 
            // (a program's top-level statements: not the types its file declares)
            body.DescendantNodes(n => n == body || !(n is AnonymousFunctionExpressionSyntax || n is BaseTypeDeclarationSyntax && body is CompilationUnitSyntax));

        /// <summary>
        /// The delegates a call hands a library member that is judged by what this call hands it: one no class
        /// overrides, every delegate it is handed a lambda or a method's (else null).
        /// </summary>
        private List<IOperation> DelegatesHanded(IInvocationOperation call)
        {
            var m = call.TargetMethod;
            // (a specification's call is no code)
            if (m.OriginalDefinition.DeclaringSyntaxReferences.Length > 0 || m.MethodKind == MethodKind.DelegateInvoke || Engine.IsOverridable(m) || KeepsQueries(m) ||
                SpecSymbols.IsSpecClass(m.ContainingType) || SpecSymbols.IsModel(m.ReducedFrom ?? m.OriginalDefinition))
            {
                return null;
            }
            var delegates = call.Arguments.Where(a => a.Parameter?.Type.TypeKind == TypeKind.Delegate).Select(a => a.Value).ToList();
            return delegates.All(x => x.Syntax is AnonymousFunctionExpressionSyntax || MethodHanded(x) != null) ? delegates : null;
        }

        /// <summary>The method a delegate is made of, where it is one's (xs.Select(Parse)).</summary>
        private static IMethodSymbol MethodHanded(IOperation value)
        {
            while (value is IConversionOperation c && c.IsImplicit)
            {
                value = c.Operand;
            }
            return value is IDelegateCreationOperation { Target: IMethodReferenceOperation reference } ? reference.Method : null;
        }

        /// <summary>
        /// A LINQ query made where it is handed over (xs.Where(f) in xs.Where(f).ToList()): enumerating it runs what
        /// its own call was handed, which is judged there.
        /// </summary>
        private static bool MadeHere(IOperation value)
        {
            while (value is IConversionOperation c && c.IsImplicit)
            {
                value = c.Operand;
            }
            return value is IInvocationOperation q && q.TargetMethod.ContainingType?.ToDisplayString() == "System.Linq.Enumerable";
        }

        /// <summary>Model state a library member changes or reads: what its stub says (Spec.Modifies, or nothing); without one, anything it reaches.</summary>
        private void LibraryModels(Direct d, IMethodSymbol m, Contract c)
        {
            if (!c.IsStub && !Guards.BuiltIn(m) && !Boogie.Lowering.IsValueOrDefault(m) && MayTouchModels(m))
            {
                d.AddWrites(MutableModels());
            }
            // (a constructor's new object's; and those of the objects its frame names)
            if (c.IsStub && m.MethodKind == MethodKind.Constructor)
            {
                d.AddWrites(ModelsOf(m.ContainingType));
            }
            if (c.IsStub && c.Modifies != null)
            {
                d.AddWrites(FramedModels(c.Modifies));
            }
            if (c.IsStub)
            {
                AddModelReads(d, c);
            }
        }

        /// <summary>
        /// The [Model] functions of the objects a stub's Spec.Modifies names, by their types (a List it is handed and
        /// may fill); any, of one whose type doesn't say what it is.
        /// </summary>
        private IEnumerable<ISymbol> FramedModels(IOperation frame)
        {
            var named = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            foreach (var o in frame == null ? Enumerable.Empty<IOperation>() : frame.DescendantsAndSelf().Where(o => !(o is IConversionOperation { IsImplicit: true })))
            {
                var ofType = o.Type;
                // (a set of objects a function gives, @this.Parts(): of any type; one ObjSet's own members make is of the
                // objects given them, which are here too)
                if (SpecSymbols.IsObjSet(o.Type))
                {
                    var member = o is IInvocationOperation i ? i.TargetMethod : o is IMemberReferenceOperation r ? r.Member : null;
                    if (member != null && !SpecSymbols.IsObjSet(member.ContainingType))
                    {
                        return MutableModels();
                    }
                    // (every object of a type, ObjSet.Any<T>(): the type names them)
                    if (!(member is IMethodSymbol { Name: "Any", TypeArguments: [var every] }))
                    {
                        continue;
                    }
                    ofType = every;
                }
                // (a value names no object; an array's cells are MayWriteHeap's)
                if (ofType == null || ofType.IsValueType || ofType.SpecialType == SpecialType.System_String || ofType is IArrayTypeSymbol)
                {
                    continue;
                }
                if (ofType.SpecialType == SpecialType.System_Object || ofType.TypeKind == TypeKind.Interface || !(ofType is INamedTypeSymbol type))
                {
                    return MutableModels();
                }
                named.UnionWith(ModelsOf(type));
                // (and the models of an interface it has, or of any object)
                named.UnionWith(MutableModels().Cast<IMethodSymbol>().Where(x => x.Parameters[0].Type is { } of && x.ContainingNamespace?.ToDisplayString().StartsWith("CsVerify") != true &&
                    (of.SpecialType == SpecialType.System_Object || of is ITypeParameterSymbol ||
                     of.TypeKind == TypeKind.Interface && (!type.IsSealed || type.AllInterfaces.Any(i => SymbolEqualityComparer.Default.Equals(i.OriginalDefinition, of.OriginalDefinition))))));
            }
            return named;
        }

        /// <summary>The [Model] functions a stub's contract reads: a [Pure] stubbed member's value depends on them.</summary>
        private void AddModelReads(Direct d, Contract stub)
        {
            foreach (var inv in stub.Declaration.DescendantNodes().OfType<InvocationExpressionSyntax>())
            {
                if (stub.Model.GetSymbolInfo(inv).Symbol is IMethodSymbol callee)
                {
                    var key = (callee.ReducedFrom ?? callee).OriginalDefinition;
                    if (SpecSymbols.IsModel(key))
                    {
                        d.AddRead(key);
                    }
                    else if (!SpecSymbols.IsSpecClass(callee.ContainingType) && !SpecSymbols.IsSeqType(callee.ContainingType))
                    {
                        AddCallee(d, callee);
                    }
                }
            }
            // (and the stubbed members its contract names: list.Count)
            foreach (var name in stub.Declaration.DescendantNodes().OfType<SimpleNameSyntax>())
            {
                if (stub.Model.GetSymbolInfo(name).Symbol is IPropertySymbol p && p.GetMethod != null && _engine.HasStub(p.GetMethod))
                {
                    AddCallee(d, p.GetMethod);
                }
            }
        }

        // (each member of a base or an interface, with the source methods that override or implement it, one level)
        private ILookup<IMethodSymbol, IMethodSymbol> _overriding;

        /// <summary>The source methods that override or implement <paramref name="m"/>.</summary>
        internal IEnumerable<IMethodSymbol> Overrides(IMethodSymbol m)
        {
            // all levels: the overrides of the overrides too
            var found = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            var work = new Stack<IMethodSymbol>();
            work.Push(m.OriginalDefinition);
            _overriding ??= _engine.SourceTypes.SelectMany(t => t.GetMembers().OfType<IMethodSymbol>())
                .SelectMany(o => _engine.BaseMembers(o).Distinct<IMethodSymbol>(SymbolEqualityComparer.Default).Select(b => (b, o)))
                .ToLookup(x => x.b, x => x.o, (IEqualityComparer<IMethodSymbol>)SymbolEqualityComparer.Default);
            while (work.Count > 0)
            {
                var b = work.Pop();
                foreach (var o in _overriding[b].Where(o => !SymbolEqualityComparer.Default.Equals(o, b) && found.Add(o.OriginalDefinition)))
                {
                    work.Push(o.OriginalDefinition);
                }
            }
            return found;
        }

        /// <summary>
        /// May a call of this library method run user code: is it handed (as an argument, its receiver, or a type
        /// argument) a value through which it can (a delegate's Invoke, a key's Equals)?
        /// </summary>
        public bool RunsUserCode(IMethodSymbol m) => _engine.HasHeader(m) ? DirectOf(m).All : !Guards.BuiltIn(m) && !KeepsQueries(m) && !MakesDoneTask(m) && (
            m.Parameters.Any(p => HandsOver(p.Type)) ||
            (!m.IsStatic && HandsOver(m.ContainingType) && !(m.MethodKind == MethodKind.Constructor && (m.ContainingType.SpecialType == SpecialType.System_Object || m.ContainingType.IsGenericType && m.ContainingType.DeclaringSyntaxReferences.Length == 0))) ||
            // (making an empty collection of records calls none of their methods; what it's given to fill it, above, may)
            (m.MethodKind != MethodKind.Constructor || m.Parameters.Length > 0 && !m.Parameters.All(p => p.Type.SpecialType != SpecialType.None)) && m.ContainingType.TypeArguments.Concat(m.TypeArguments.Where(t => t.TypeKind != TypeKind.Delegate)).Any(HandsOver));

        /// <summary>
        /// A static member of EF that is given only expression trees (EF.CompileQuery): it has no object to run code of, and
        /// to EF a tree is data, a query to translate when it is first executed. (Another library may compile one and run it.)
        /// So is an operator of Queryable's that gives a query, which runs where it is read; its provider is a library's.
        /// </summary>
        private bool KeepsQueries(IMethodSymbol m) =>
            m.ContainingType?.ToDisplayString() == "System.Linq.Queryable" && m.ReturnType.Name is "IQueryable" or "IOrderedQueryable" && m.Name != "AsQueryable" &&
            !_engine.SourceTypes.Any(s => s.AllInterfaces.Any(i => i.Name is "IQueryable" or "IQueryProvider" && i.ContainingNamespace?.ToDisplayString() == "System.Linq")) ||
            m is { IsStatic: true, Parameters.Length: > 0 } && StaticChecks.IsEfMethod(m) &&
            m.Parameters.All(p => p.Type is INamedTypeSymbol { Name: "Expression", Arity: 1 } t && t.ContainingNamespace?.ToDisplayString() == "System.Linq.Expressions");

        /// <summary>Task.FromResult, ValueTask.FromResult: a task that is done, of a value it only keeps.</summary>
        private static bool MakesDoneTask(IMethodSymbol m) => m is { Name: "FromResult", IsStatic: true, Parameters.Length: 1 } && Boogie.KernelTypes.IsTaskLike(m.ReturnType);

        /// <summary>May a library member run code of its elements' or keys' types (their Equals, their CompareTo) that changes something?</summary>
        public bool ElementsRun(IMethodSymbol m) => m.ContainingType.TypeArguments.Concat(m.TypeArguments).Any(HandsOver);

        /// <summary>
        /// At this call, may the library method change the program's fields or model state? As
        /// <see cref="WritesOf"/> says for the method, but by what is actually handed to it: an <c>object</c> parameter
        /// given a program object whose class (and its subclasses) overrides nothing and implements no interface leaves
        /// the library nothing of the program's to run, no way to write its fields (reflection is not covered), and no
        /// list or dictionary to reach.
        /// </summary>
        public bool WritesFieldsAt(IInvocationOperation inv)
        {
            var m = inv.TargetMethod;
            if (_engine.ContractOf(m.OriginalDefinition).Header is MemberHeader header)
            {
                return header.WritesHidden || WritesOf(m) is not ({ Count: 0 }, false);
            }
            // (GetType runs nothing of the object's)
            if (MakesDoneTask(m) || KeepsQueries(m) || m is { Name: "GetType", IsStatic: false, IsVirtual: false, IsOverride: false, Parameters.Length: 0 } && m.ReturnType is { Name: "Type", ContainingNamespace: { Name: "System", ContainingNamespace.IsGlobalNamespace: true } } && m.DeclaringSyntaxReferences.Length == 0)
            {
                return false;
            }
            if ((m.MethodKind != MethodKind.Constructor || m.Parameters.Length > 0 && !m.Parameters.All(p => p.Type.SpecialType != SpecialType.None)) &&
                m.ContainingType.TypeArguments.Concat(m.TypeArguments.Where(t => t.TypeKind != TypeKind.Delegate)).Any(t => HandsOver(t) || ReachesModels(t)))
            {
                // (a method's type argument that is a delegate type is no delegate: one it runs is one it is given, below)
                return true;
            }
            if (!m.IsStatic && m.MethodKind != MethodKind.Constructor && May(m.ContainingType, inv.Instance))
            {
                return true;
            }
            // (params: each value the call lists)
            return inv.Arguments.Any(a => a.Parameter != null && (Listed(a) is { } listed ? listed.Any(e => May(e.Type, e))
                : May(a.Parameter.Type, a.ArgumentKind == ArgumentKind.Explicit ? a.Value : null)));
        }

        /// <summary>The values a call lists for its params parameter (an array, a span), where that is what the argument is; else null.</summary>
        private static IEnumerable<IOperation> Listed(IArgumentOperation a) => a.ArgumentKind is not (ArgumentKind.ParamArray or ArgumentKind.ParamCollection) ? null : a.Value switch
        {
            IArrayCreationOperation { Initializer: { } i } => i.ElementValues,
            ICollectionExpressionOperation c when !c.Elements.Any(e => e is ISpreadOperation) => c.Elements,
            _ => null,
        };

        private bool May(ITypeSymbol declared, IOperation value) =>
            (HandsOver(declared) || ReachesModels(declared)) && !(value?.ConstantValue.HasValue == true && value.ConstantValue.Value == null) &&
            (value == null || HandsOver(Handed(value)) || ReachesModels(Handed(value)));

        /// <summary>
        /// At this call of a library member that changes nothing it is given itself, might it run program code other
        /// than its delegate arguments that <paramref name="delegateOk"/> clears? Through its type arguments, its
        /// receiver, or an argument (an object whose class overrides Equals or implements IComparable), as above.
        /// </summary>
        public bool RunsOtherCodeAt(IInvocationOperation inv, System.Func<IOperation, bool> delegateOk) => RunsOtherCodeAt(inv.TargetMethod, inv.Instance, inv.Arguments, delegateOk);

        private bool RunsOtherCodeAt(IMethodSymbol m, IOperation instance, IEnumerable<IArgumentOperation> arguments, System.Func<IOperation, bool> delegateOk)
        {
            if (m.ContainingType.TypeArguments.Concat(m.TypeArguments).Any(HandsOver))
            {
                return true;
            }
            if (!m.IsStatic && instance != null && HandsOver(Handed(instance)))
            {
                return true;
            }
            foreach (var a in arguments)
            {
                if (a.Parameter == null)
                {
                    return true;
                }
                if (a.Parameter.Type.TypeKind == TypeKind.Delegate)
                {
                    if (!delegateOk(a.Value))
                    {
                        return true;
                    }
                    continue;
                }
                if (MadeHere(a.Value))
                {
                    continue;
                }
                if (a.ArgumentKind != ArgumentKind.Explicit ? HandsOver(a.Parameter.Type) : HandsOver(Handed(a.Value)))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>The type of what is handed over: under implicit reference conversions (to object, to a base class).</summary>
        private static ITypeSymbol Handed(IOperation op)
        {
            // (a value boxed: that value)
            while (op is IConversionOperation c && c.IsImplicit && c.Operand.Type != null && (c.Conversion.IsReference || c.Operand.Type.IsValueType && !c.Conversion.IsUserDefined && !c.Type.IsValueType))
            {
                op = c.Operand;
            }
            // a program class's object: only its class and subclasses can be there; a library type or interface: anything
            return op.Type is INamedTypeSymbol t && t.TypeKind == TypeKind.Class && t.DeclaringSyntaxReferences.Length > 0 ? t : op.Type;
        }

        /// <summary>
        /// Can a library method run user code through a value of this type: a delegate, an object of unknown class, or
        /// an object of a source class that overrides something (Equals, GetHashCode, ToString) or implements an
        /// interface (IComparable), or of a library class that a source class derives from?
        /// </summary>
        internal bool HandsOver(ITypeSymbol t) => HandsOver(t, true);

        /// <summary>May the objects of a type of this compilation, or of a class below it, run code of theirs that changes something, where a library is handed one?</summary>
        internal bool RunsBelow(INamedTypeSymbol t) => t.TypeKind == TypeKind.Struct ? !ChangesNothing(t) :
            _engine.SourceTypes.Any(s => DataTypes.Derives(s, t) && RunsUserCode(s));

        private List<INamedTypeSymbol> _libraryRuns;

        /// <summary>The verified libraries' types of which the same is so, as their headers say (null: one that isn't seen from here).</summary>
        private List<INamedTypeSymbol> LibraryRuns => _libraryRuns ??= _engine.Stubs.TypesThatRun
            .Select(x => DocumentationCommentId.GetSymbolsForDeclarationId(x.type, _engine.Compilation).OfType<INamedTypeSymbol>().FirstOrDefault(s => s.ContainingAssembly?.Name == x.library)).ToList();

        /// <summary>Is a type a verified library's, whose objects' own overrides or interface members may change something?</summary>
        internal bool LibraryObjectRuns(ITypeSymbol t) => LibraryRuns.Any(r => SymbolEqualityComparer.Default.Equals(r, t?.OriginalDefinition));

        /// <param name="t">The type a library is handed a value of.</param>
        /// <param name="libraries">Of the verified libraries' own classes too (which each of them has counted on).</param>
        private bool HandsOver(ITypeSymbol t, bool libraries)
        {
            bool Implemented(INamedTypeSymbol by) => _engine.SourceTypes.Any(s => Implements(s, by) && RunsUserCode(s)) || libraries && LibraryRuns.Any(r => r == null || Implements(r, by));
            static bool Implements(INamedTypeSymbol s, INamedTypeSymbol by) => s.AllInterfaces.Any(i => SymbolEqualityComparer.Default.Equals(i.OriginalDefinition, by.OriginalDefinition));
            switch (t)
            {
                case null: return false;
                case IDynamicTypeSymbol or { SpecialType: SpecialType.System_Array }: return true;
                case IArrayTypeSymbol a: return HandsOver(a.ElementType, libraries);
                case ITypeParameterSymbol p: return !Boogie.KernelTypes.IsQuiet(p);
            }
            // (a list interface: a library's collection, trusted to run nothing of the program's but its elements'
            // code; or an object of a class of the program's that implements it)
            if (t is INamedTypeSymbol { TypeKind: TypeKind.Interface, Arity: 1 } list && list.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic" &&
                list.Name is "IList" or "IReadOnlyList" or "ICollection" or "IReadOnlyCollection" or "IReadOnlySet" or "ISet")
            {
                return HandsOver(list.TypeArguments[0], libraries) || Implemented(list);
            }
            // (a sequence handed on: enumerating it changes nothing, which is checked where it is handed on, CSV1037; but
            // its elements' own code may run, or an enumerator of the program's)
            if (Boogie.KernelTypes.IsSequence(t))
            {
                var sequence = (INamedTypeSymbol)t;
                return HandsOver(sequence.TypeArguments[0], libraries) || Implemented(sequence);
            }
            // (a dictionary read through its interface: a library's, trusted likewise; or the program's own)
            if (Boogie.KernelTypes.IsReadOnlyDictionary(t))
            {
                var map = (INamedTypeSymbol)t;
                return map.TypeArguments.Any(a => HandsOver(a, libraries)) || Implemented(map);
            }
            // (an interface the program declares: an object of one of its own types that implement it)
            if (t.TypeKind == TypeKind.Interface && t.DeclaringSyntaxReferences.Length > 0)
            {
                return Implemented((INamedTypeSymbol)t) || ((INamedTypeSymbol)t).TypeArguments.Any(a => HandsOver(a, libraries));
            }
            if (t.TypeKind == TypeKind.Delegate || t.TypeKind == TypeKind.Interface || t.SpecialType == SpecialType.System_Object)
            {
                return true;
            }
            // (a struct of the program's: its Equals, its interfaces' members, or its fields' Equals)
            if (t is INamedTypeSymbol { TypeKind: TypeKind.Struct } own && own.DeclaringSyntaxReferences.Length > 0 && !ChangesNothing(own))
            {
                return true;
            }
            if (libraries && LibraryObjectRuns(t))
            {
                return true;
            }
            if (t.TypeKind != TypeKind.Class)
            {
                return t is INamedTypeSymbol v && v.TypeArguments.Any(a => HandsOver(a, libraries)); // a struct holding them
            } // a struct holding them
            return _engine.SourceTypes.Any(s => DataTypes.Derives(s, t) && RunsUserCode(s)) || ((INamedTypeSymbol)t).TypeArguments.Any(a => HandsOver(a, libraries));
        }

        /// <summary>
        /// Code a library could run on an object of this source class, that may change something: an override, or an
        /// interface it implements.
        /// </summary>
        private bool RunsUserCode(INamedTypeSymbol s) =>
            (s.AllInterfaces.Length > 0 || s.GetMembers().Any(m => m.IsOverride) || s.IsRecord ||
             s.BaseType != null && s.BaseType.SpecialType != SpecialType.System_Object && s.BaseType.DeclaringSyntaxReferences.Length == 0) && !ChangesNothing(s);

        private readonly Dictionary<INamedTypeSymbol, bool> _changesNothing = new Dictionary<INamedTypeSymbol, bool>(SymbolEqualityComparer.Default);

        /// <summary>
        /// Does the code a library could run on an object of this source class change nothing? Its overrides and its
        /// interfaces' implementations write no field, model or array cell and read no cell, by these analyses; a
        /// record's own members compare, hash and print its fields, so those hand nothing over either.
        /// </summary>
        private bool ChangesNothing(INamedTypeSymbol s)
        {
            if (_changesNothing.TryGetValue(s, out var known))
            {
                return known;
            }
            // (while it is judged, a class that reaches itself isn't known to)
            _changesNothing[s] = false;
            return _changesNothing[s] = Judge();

            bool Judge()
            {
                var run = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
                for (var b = s; b != null && b.SpecialType is not (SpecialType.System_Object or SpecialType.System_ValueType); b = b.BaseType)
                {
                    // (a library's class: its own code calls what the program overrides; a struct's Equals, where it has none
                    // of its own, calls its fields')
                    if (b.DeclaringSyntaxReferences.Length == 0 ||
                        (b.IsRecord || b.TypeKind == TypeKind.Struct) && b.GetMembers().OfType<IFieldSymbol>().Any(f => !f.IsStatic && HandsOver(f.Type)))
                    {
                        return false;
                    }
                    run.UnionWith(b.GetMembers().Where(m => m.IsOverride));
                }
                run.UnionWith(s.AllInterfaces.SelectMany(i => i.GetMembers()).Select(s.FindImplementationForInterfaceMember));
                foreach (var member in run)
                {
                    foreach (var m in member switch
                    {
                        IMethodSymbol method => new[] { method },
                        IPropertySymbol { SetMethod: null } p => new[] { p.GetMethod },
                        // (a setter writes; an event's accessors, or an implementation not found: not known)
                        _ => new IMethodSymbol[] { null },
                    })
                    {
                        if (m == null || m.MethodKind == MethodKind.PropertySet)
                        {
                            return false;
                        }
                        // (a record's own: its fields', above)
                        if (m.IsImplicitlyDeclared)
                        {
                            continue;
                        }
                        var (fields, all) = WritesOf(m);
                        if (all || fields.Count > 0 || _engine.MayWriteHeap(m) || _engine.MayTouchArrays(m))
                        {
                            return false;
                        }
                    }
                }
                return true;
            }
        }

        private void AddCallee(Direct d, IMethodSymbol callee)
        {
            d.AddUse(callee);
            d.AddCallee(Normal(callee));
        }

        /// <summary>Is the access read, written, or both (<c>o.F += 1</c>, <c>o.F++</c>, <c>ref o.F</c>)?</summary>
        internal static (bool read, bool write) Usage(ExpressionSyntax access, SemanticModel model)
        {
            var e = access;
            while (e.Parent is ParenthesizedExpressionSyntax p)
            {
                e = p;
            }
            // (a part of a tuple that is assigned: (a, o.F) = ...)
            for (SyntaxNode part = e; part.Parent is ArgumentSyntax { Parent: TupleExpressionSyntax tuple }; part = tuple)
            {
                if (tuple.Parent is AssignmentExpressionSyntax ta && ta.Left == tuple || tuple.Parent is ForEachVariableStatementSyntax fv && fv.Variable == tuple)
                {
                    return (false, true);
                }
            }
            bool write = Writes.At(access, model);
            return (!(write && e.Parent is AssignmentExpressionSyntax a && a.Left == e && a.IsKind(SyntaxKind.SimpleAssignmentExpression)), write);
        }

        /// <summary>The methods a call to <paramref name="m"/> may run (itself included).</summary>
        /// <param name="m">The method called.</param>
        /// <param name="starts">And the static constructors that may run on the way.</param>
        /// <param name="stop">And nothing that these run.</param>
        private List<IMethodSymbol> Reachable(IMethodSymbol m, bool starts = false, System.Func<IMethodSymbol, bool> stop = null)
        {
            var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            var work = new Stack<IMethodSymbol>();
            work.Push(Normal(m));
            while (work.Count > 0)
            {
                var next = work.Pop();
                if (!seen.Add(next))
                {
                    continue;
                }
                if (stop?.Invoke(next) == true)
                {
                    continue;
                }
                foreach (var callee in starts ? DirectOf(next).Callees.Concat(DirectOf(next).Starts.Where(_engine.Statics.ReachesOthers)) : DirectOf(next).Callees)
                {
                    work.Push(callee);
                }
            }
            return seen.ToList();
        }

        /// <summary>Does a lambda write no field, array's element or variable it captures, itself or by what it calls (written as a call or not)?</summary>
        public bool ChangesNothing(IAnonymousFunctionOperation lambda)
        {
            var d = new Direct { Of = lambda.Symbol.ContainingType };
            Walk(d, lambda.Symbol, new List<SyntaxNode> { lambda.Syntax });
            var model = _engine.ModelOf(lambda.Syntax.SyntaxTree);
            return !d.All && d.Writes.Count == 0 && !Verifier.Writes.Outside(lambda.Syntax, model).Any() &&
                   // (a library's member may write an array it is handed; the program's own are the callees below)
                   !lambda.Syntax.DescendantNodes().OfType<ExpressionSyntax>().Any(e => model.GetSymbolInfo(e).Symbol is IMethodSymbol { MethodKind: not MethodKind.BuiltinOperator } called &&
                       called.ContainingType?.DeclaringSyntaxReferences.Length == 0 && _engine.MayWriteHeap(called)) &&
                   !lambda.Syntax.DescendantNodes().OfType<ExpressionSyntax>().Any(e => e is ElementAccessExpressionSyntax or ElementBindingExpressionSyntax && Verifier.Writes.At(e, model)) &&
                   d.Callees.Concat(d.Starts.Where(_engine.Statics.ReachesOthers)).All(c => WritesOf(c) is ({ Count: 0 }, false) && !_engine.MayWriteHeap(c) || KeepsByItsFrame(c));
        }

        /// <summary>
        /// Does a method's frame, Spec.Modifies(ObjSet.Empty), say that what was there is as it was? What a frame isn't of
        /// is asked of its code: static fields (a model is of its object), and what a context tracks. (Code that may write anything is reported
        /// against the frame where the method is verified.)
        /// </summary>
        private bool KeepsByItsFrame(IMethodSymbol m) =>
            m.DeclaringSyntaxReferences.Length > 0 && !m.IsVirtual && !m.IsAbstract && !m.IsOverride && !m.IsExtern && m.MethodKind == MethodKind.Ordinary &&
            _engine.ContractOf(m) is { ModifiesNothing: true } && !WritesOf(m).fields.Any(f => f is IMethodSymbol model ? model.Parameters.Length == 0 : f.IsStatic) && (Boogie.KernelTypes.Ef == null || Boogie.Lowering.OnlyWritesColumns(m));

        /// <summary>What a member's code calls, written as a call or not; and whether it runs code that isn't known.</summary>
        public (IReadOnlyCollection<IMethodSymbol> callees, bool unknown) CallsOf(IMethodSymbol m) => (DirectOf(m).Callees, DirectOf(m).All);

        /// <summary>The static constructors a member's code may run, by the types whose static members or constructors it uses.</summary>
        public IReadOnlyCollection<IMethodSymbol> StartsOf(IMethodSymbol m) => DirectOf(m).Starts;

        /// <summary>What some code of a type calls (the static constructors it may run too), and whether it runs code that isn't known.</summary>
        public (IReadOnlyCollection<IMethodSymbol> callees, bool unknown) CallsIn(SyntaxNode code, INamedTypeSymbol of)
        {
            var d = new Direct { Of = of };
            Walk(d, null, new List<SyntaxNode> { code });
            return (d.Callees.Concat(d.Starts).ToList(), d.All);
        }

        /// <summary>The fields some code of a type reads and writes, itself or by what it calls; and whether it may write others.</summary>
        public (HashSet<ISymbol> reads, HashSet<ISymbol> writes, bool all) EffectsOf(IEnumerable<SyntaxNode> code, INamedTypeSymbol of)
        {
            var d = new Direct { Of = of };
            Walk(d, null, code.ToList());
            var reads = new HashSet<ISymbol>(d.Reads, SymbolEqualityComparer.Default);
            var writes = new HashSet<ISymbol>(d.Writes, SymbolEqualityComparer.Default);
            bool all = d.All;
            foreach (var callee in d.Callees.Concat(d.Starts))
            {
                reads.UnionWith(ReadsOf(callee));
                var (fields, any) = WritesOf(callee);
                writes.UnionWith(fields);
                all |= any;
            }
            return (reads, writes, all);
        }

        /// <summary>
        /// The heap fields a call may change, other than the fields of the object a constructor call builds:
        /// everything reachable writes (a reachable constructor's own self-writes are to an object built then).
        /// Without the members the kernel has a model of, where it asks so: what those write, their models say
        /// (<paramref name="through"/>: but with what they may run).
        /// </summary>
        public (HashSet<ISymbol> fields, bool all) WritesOf(IMethodSymbol m, System.Func<IMethodSymbol, bool> modelled = null, bool through = true)
        {
            var fields = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            bool all = false;
            foreach (var r in Reachable(m, starts: true, through ? null : modelled))
            {
                if (modelled != null && modelled(r))
                {
                    continue;
                }
                var d = DirectOf(r);
                fields.UnionWith(d.Writes);
                all |= through ? d.All : d.AllItself;
            }
            return (fields, all);
        }

        /// <summary>The fields a constructor sets on the object it builds: its own, and those of the constructors it runs on it first.</summary>
        public HashSet<ISymbol> SelfWritesOf(IMethodSymbol ctor)
        {
            var fields = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            for (var c = Normal(ctor); c != null && seen.Add(c); c = DirectOf(c).Chained)
            {
                fields.UnionWith(DirectOf(c).SelfWrites);
            }
            return fields;
        }

        /// <summary>
        /// An invariant is assumed of objects nobody re-checks, so it may depend only on state that cannot change
        /// behind its back: for a data record, nothing mutable at all (its positional fields never change); for an
        /// [Owned] class, only owned fields of <c>this</c>, which no one can write without this object's view.
        /// Returns why the invariant might depend on other state, or null.
        /// </summary>
        public string InvariantDependence(IMethodSymbol invariant, bool owned)
        {
            foreach (var m in Reachable(invariant))
            {
                var c = _engine.ContractOf(m);
                if (!c.HasSource)
                {
                    continue;
                }
                // array contents can be written by anyone holding the array (lengths never change)
                if (owned && c.Declaration.DescendantNodes().OfType<ElementAccessExpressionSyntax>()
                        .FirstOrDefault(e => c.Model.GetTypeInfo(e.Expression).Type is IArrayTypeSymbol) is ElementAccessExpressionSyntax element)
                {
                    return $"it reads '{element}', an array element, which anyone holding the array can change";
                }
                foreach (var name in c.Declaration.DescendantNodes().OfType<SimpleNameSyntax>())
                {
                    var s = c.Model.GetSymbolInfo(name).Symbol;
                    var access = name.Parent is MemberAccessExpressionSyntax ma && ma.Name == name ? ma : null;
                    bool onOther = m.IsStatic || access != null && !(access.Expression is ThisExpressionSyntax);
                    if (s != null && IsHeapField(s))
                    {
                        if (!owned)
                        {
                            return $"it reads '{access ?? (SyntaxNode)name}', a mutable field";
                        }
                        bool fixedField = s is IFieldSymbol rf && rf.IsReadOnly || s is IPropertySymbol rp && (rp.SetMethod == null || rp.SetMethod.IsInitOnly);
                        if (!SpecSymbols.IsOwned(s.ContainingType) && !fixedField)
                        {
                            return $"it reads '{access ?? (SyntaxNode)name}', which code without this object's view can change";
                        }
                        if (m.IsStatic)
                        {
                            return $"'{m.Name}' reads '{access ?? (SyntaxNode)name}' of whatever object it is given; read owned fields through this";
                        }
                        if (onOther && !OwnedChild(access.Expression, c.Model))
                        {
                            return $"it reads '{access ?? (SyntaxNode)name}' of another object, whose view someone else may hold";
                        }
                    }
                    else if (s is IMethodSymbol callee && !callee.IsStatic && access != null && !(access.Expression is ThisExpressionSyntax) &&
                             ReadsOf(callee).Count > 0)
                    {
                        return $"it calls '{access}', which reads the mutable state of another object";
                    }
                }
            }
            return null;
        }

        /// <summary>
        /// An entity's invariant is a row's: assumed of a row the database gives and proved of one a save writes, so
        /// it may read only the entity's own columns. Returns why it reads more, or null.
        /// </summary>
        public string RowInvariantDependence(IMethodSymbol invariant, System.Func<ISymbol, bool> column)
        {
            foreach (var m in Reachable(invariant))
            {
                var c = _engine.ContractOf(m);
                if (!c.HasSource)
                {
                    continue;
                }
                foreach (var name in c.Declaration.DescendantNodes().OfType<SimpleNameSyntax>())
                {
                    var s = c.Model.GetSymbolInfo(name).Symbol;
                    if (s == null || !IsHeapField(s))
                    {
                        continue;
                    }
                    var access = name.Parent is MemberAccessExpressionSyntax ma && ma.Name == name ? ma : null;
                    if (m.IsStatic || name.Parent is MemberBindingExpressionSyntax || access != null && !(access.Expression is ThisExpressionSyntax))
                    {
                        return $"it reads '{access ?? (SyntaxNode)name}' of another object, which is another row's";
                    }
                    if (!column(s))
                    {
                        return $"it reads '{name}', which is no column of the row (a navigation, or a member EF doesn't map)";
                    }
                }
            }
            return null;
        }

        /// <summary>
        /// <c>F</c> or <c>this.F</c> for an [Owns] field F: an object this one owns. Its fields change only through
        /// Own.Take from this object, so this object's invariant may read them (one level down).
        /// </summary>
        private static bool OwnedChild(ExpressionSyntax e, SemanticModel model)
        {
            if (!(e is IdentifierNameSyntax || e is MemberAccessExpressionSyntax m && m.Expression is ThisExpressionSyntax))
            {
                return false;
            }
            return model.GetSymbolInfo(e).Symbol is ISymbol s && SpecSymbols.IsOwnsField(s);
        }

        /// <summary>
        /// Does a [Pure] function's value depend on array contents: does it (or anything it calls) read an element of
        /// an array, however it got the array (a parameter, a field)?
        /// </summary>
        /// <summary>
        /// Does every array element a [Pure] function (or anything it calls) reads come from its own array
        /// parameters? Then its value depends on those arrays' contents only, not on the whole array heap.
        /// </summary>
        public bool ReadsOnlyParameterArrays(IMethodSymbol m) =>
            Reachable(m).All(r => !(_engine.ContractOf(r) is Contract c && c.HasSource) ||
                c.Declaration.DescendantNodes().OfType<ElementAccessExpressionSyntax>()
                    .Where(e => StaticChecks.IsSequence(c.Model.GetTypeInfo(e.Expression).Type))
                    .All(e => c.Model.GetSymbolInfo(e.Expression).Symbol is IParameterSymbol p && SymbolEqualityComparer.Default.Equals(p.ContainingSymbol, r)));

        /// <summary>
        /// Can a call reach only objects it makes: it is handed plain values (numbers, strings), and neither it nor what
        /// it runs names static state, through which it would find others?
        /// </summary>
        public bool ReachesNoObject(IMethodSymbol m) =>
            (m.IsStatic || m.MethodKind == MethodKind.Constructor) && m.Parameters.All(p => IsPlain(p.Type)) &&
            Reachable(m).All(r => (r.DeclaringSyntaxReferences.Length > 0 || r.MethodKind == MethodKind.Constructor || r.ContainingType.DeclaringSyntaxReferences.Length == 0) &&
                // (a constructor's: and its class's initializers)
                !r.DeclaringSyntaxReferences.Concat(r.MethodKind != MethodKind.Constructor ? Enumerable.Empty<SyntaxReference>()
                        : r.ContainingType.GetMembers().Where(f => !f.IsStatic && f is IFieldSymbol or IPropertySymbol).SelectMany(f => f.DeclaringSyntaxReferences))
                    .SelectMany(d => d.GetSyntax().DescendantNodes()).OfType<SimpleNameSyntax>().Select(n => _engine.ModelOf(n.SyntaxTree).GetSymbolInfo(n).Symbol)
                    .Any(s => s is IFieldSymbol { IsStatic: true, IsConst: false } f && !(f.IsReadOnly && IsPlain(f.Type)) ||
                              s is IPropertySymbol { IsStatic: true } p && !IsPlain(p.Type) || s is IEventSymbol { IsStatic: true }));

        /// <summary>A value with no state behind it: a number, a truth value, a character, an enum's, a string.</summary>
        internal static bool IsPlain(ITypeSymbol t) =>
            t.TypeKind == TypeKind.Enum || t.SpecialType is SpecialType.System_String or SpecialType.System_DateTime or >= SpecialType.System_Boolean and <= SpecialType.System_Double ||
            t is INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Nullable_T } n && IsPlain(n.TypeArguments[0]);

        /// <summary>The members a body runs itself, by name or not.</summary>
        public IEnumerable<IMethodSymbol> Calls(IMethodSymbol m) => DirectOf(Normal(m)) is var d && d.Chained != null ? d.Callees.Append(d.Chained) : d.Callees;

        /// <summary>All that a call runs of the program's, itself first.</summary>
        public IReadOnlyList<IMethodSymbol> Runs(IMethodSymbol m) => Reachable(m);


        /// <summary>What a value depends on that is in no object of the program's: no frame is of it, and any call may write it.</summary>
        [System.Flags]
        private enum Outside
        {
            None = 0,
            /// <summary>What a library keeps in its own objects (a stream's position, a collection the kernel has no model of).</summary>
            Library = 1,
            /// <summary>A static field that changes.</summary>
            Static = 2,
            /// <summary>A readonly one, which its type's initialization sets.</summary>
            Readonly = 4,
        }

        private readonly Dictionary<IMethodSymbol, (Outside reads, IReadOnlyList<IMethodSymbol> runs)> _outsideItself = new Dictionary<IMethodSymbol, (Outside, IReadOnlyList<IMethodSymbol>)>(SymbolEqualityComparer.Default);
        private readonly Dictionary<IMethodSymbol, Outside> _outside = new Dictionary<IMethodSymbol, Outside>(SymbolEqualityComparer.Default);

        /// <summary>
        /// May the value of a [Pure] member depend on state that is in no object of the program's: by its code, its
        /// contract, an override, or what they run? Where it can't be told, it may (HiddenMap, UnmodeledMap).
        /// </summary>
        public bool ReadsOutsideObjects(IMethodSymbol m) => (OutsideReadBy(m) & (Outside.Library | Outside.Static)) != 0;

        /// <summary>May it depend on a static field, a readonly one's too?</summary>
        public bool ReadsStatics(IMethodSymbol m) => (OutsideReadBy(m) & (Outside.Static | Outside.Readonly)) != 0;

        private Outside OutsideReadBy(IMethodSymbol m)
        {
            m = Normal(m);
            if (_outside.TryGetValue(m, out var reads))
            {
                return reads;
            }
            if (m.DeclaringSyntaxReferences.Length == 0)
            {
                return _outside[m] = OfLibraryState(m, m.ContainingType, m.Parameters.Select(p => p.Type)) ? Outside.Library : Outside.None;
            }
            var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default) { m };
            for (var work = new Stack<IMethodSymbol>(seen); work.Count > 0;)
            {
                // (a library's member that one calls: asked at the call, of what it is given there)
                var (itself, runs) = OutsideReadItself(work.Pop());
                reads |= itself;
                foreach (var r in runs.Where(r => r.DeclaringSyntaxReferences.Length > 0 && seen.Add(r)))
                {
                    work.Push(r);
                }
            }
            return _outside[m] = reads;
        }

        /// <summary>What a member reads so itself, in its body or its contract, and what they run.</summary>
        private (Outside reads, IReadOnlyList<IMethodSymbol> runs) OutsideReadItself(IMethodSymbol m)
        {
            if (_outsideItself.TryGetValue(m, out var found))
            {
                return found;
            }
            var reads = Outside.None;
            var runs = Reachable(m).ToList();
            foreach (var f in ReadsOf(m).Where(f => f.IsStatic))
            {
                reads |= OfStatic(f);
            }
            if (_engine.ContractOf(m) is not Contract c)
            {
                reads |= Outside.Library;
            }
            else
            {
                var said = c.Requires.Concat(c.Ensures.Select(e => e.Expr)).Append(c.PureBody).Where(e => e != null);
                var code = c.HasSource && c.Declaration != null ? Operations(c.Declaration, c.Model) : Enumerable.Empty<IOperation>();
                foreach (var op in said.Concat(code).SelectMany(e => e.DescendantsAndSelf()))
                {
                    if (ReadsLibraryState(op))
                    {
                        reads |= Outside.Library;
                    }
                    if (op is IMemberReferenceOperation { Member: { IsStatic: true } member and (IFieldSymbol or IPropertySymbol) })
                    {
                        reads |= OfStatic(member);
                    }
                    var called = op switch
                    {
                        IInvocationOperation i => i.TargetMethod,
                        IPropertyReferenceOperation p => p.Property.GetMethod,
                        IObjectCreationOperation n => n.Constructor,
                        IBinaryOperation b => b.OperatorMethod,
                        IUnaryOperation u => u.OperatorMethod,
                        IConversionOperation v => v.OperatorMethod,
                        IMethodReferenceOperation r => r.Method,
                        _ => null,
                    };
                    if (called != null)
                    {
                        runs.Add(Normal(called));
                    }
                }
            }
            return _outsideItself[m] = (reads, runs);
        }

        /// <summary>A static field's (a property's with code: what its getter reads, as any member's).</summary>
        private static Outside OfStatic(ISymbol s) => s switch
        {
            IFieldSymbol { IsConst: true } => Outside.None,
            IFieldSymbol f when f.DeclaringSyntaxReferences.Length == 0 => Outside.None,
            IFieldSymbol f => f.IsReadOnly ? Outside.Readonly : Outside.Static,
            IPropertySymbol p when p.DeclaringSyntaxReferences.Length > 0 && IsAutoProperty(p) => p.SetMethod == null ? Outside.Readonly : Outside.Static,
            _ => Outside.None,
        };

        /// <summary>The operations of a declaration, the outermost of each part that has one.</summary>
        private static IEnumerable<IOperation> Operations(SyntaxNode at, SemanticModel model) =>
            model.GetOperation(at) is IOperation op ? new[] { op } : at.ChildNodes().SelectMany(n => Operations(n, model));

        private bool ReadsLibraryState(IOperation op)
        {
            static ITypeSymbol Given(IOperation v)
            {
                while (v is IConversionOperation { OperatorMethod: null } c && c.Operand.Type != null)
                {
                    v = c.Operand;
                }
                return v?.Type;
            }
            bool Operator(IMethodSymbol o, params IOperation[] of) => o != null && o.DeclaringSyntaxReferences.Length == 0 && !o.IsImplicitlyDeclared && OfLibraryState(o, null, of.Select(Given));
            return op switch
            {
                IInvocationOperation { TargetMethod.MethodKind: MethodKind.DelegateInvoke } => true,
                IInvocationOperation i => i.TargetMethod.OriginalDefinition.DeclaringSyntaxReferences.Length == 0 && !i.TargetMethod.IsImplicitlyDeclared &&
                    OfLibraryState(i.TargetMethod, Given(i.Instance), i.Arguments.Select(a => Given(a.Value))),
                IPropertyReferenceOperation p => p.Property.OriginalDefinition.DeclaringSyntaxReferences.Length == 0 && !p.Property.IsImplicitlyDeclared && p.Property.ContainingType?.IsAnonymousType != true &&
                    OfLibraryState(p.Property.GetMethod, p.Instance is IInstanceReferenceOperation { ReferenceKind: InstanceReferenceKind.PatternInput } ? p.Property.ContainingType : Given(p.Instance), p.Arguments.Select(a => Given(a.Value))),
                IFieldReferenceOperation f => f.Field.DeclaringSyntaxReferences.Length == 0 && !f.Field.IsImplicitlyDeclared && !f.Field.IsConst && !(f.Field.IsStatic && f.Field.IsReadOnly) && !f.Field.ContainingType.IsTupleType && HasLibraryState(f.Field.ContainingType),
                IForEachLoopOperation l => HasLibraryState(Given(l.Collection)),
                IListPatternOperation l => HasLibraryState(l.InputType),
                IImplicitIndexerReferenceOperation x => HasLibraryState(Given(x.Instance)),
                IInterpolationOperation s => HasLibraryState(Given(s.Expression)),
                IBinaryOperation b => Operator(b.OperatorMethod, b.LeftOperand, b.RightOperand),
                IUnaryOperation u => Operator(u.OperatorMethod, u.Operand),
                IConversionOperation c => Operator(c.OperatorMethod, c.Operand),
                IDynamicInvocationOperation or IDynamicMemberReferenceOperation or IDynamicIndexerAccessOperation or IFunctionPointerInvocationOperation or IInvalidOperation => true,
                _ => false,
            };
        }

        /// <summary>A library's member, of a receiver and arguments of these types: may its value depend on such state?</summary>
        private bool OfLibraryState(IMethodSymbol m, ITypeSymbol receiver, IEnumerable<ITypeSymbol> arguments)
        {
            if (m == null)
            {
                return true;
            }
            if (SpecSymbols.IsSpecClass(m.ContainingType) || m.ContainingNamespace?.ToDisplayString().StartsWith(SpecSymbols.Namespace) == true || m.ContainingType.IsTupleType ||
                m.ContainingType.SpecialType == SpecialType.System_Object && m.Name is "ReferenceEquals" or "GetType" or ".ctor")
            {
                return false;
            }
            var contract = _engine.ContractOf(m.OriginalDefinition);
            // (a verified library's member: as its library's proof found, of every implementation it knew)
            if (contract?.Header is MemberHeader header)
            {
                return !header.ReadsOnlyOwnState;
            }
            return !m.IsStatic && HasLibraryState(receiver ?? m.ContainingType) || arguments.Any(HasLibraryState) ||
                m.IsStatic && !(IsPlain(m.ContainingType) || m.ContainingType.TypeKind == TypeKind.Struct && OfSystem(m.ContainingType) && m.MethodKind != MethodKind.PropertyGet ||
                    m.ContainingType is { Name: "Math" or "MathF" } && OfSystem(m.ContainingType) || contract is { IsPure: true });
        }

        private static bool OfSystem(ITypeSymbol t) => t.ContainingNamespace?.ToDisplayString() == "System";

        /// <summary>A value through which library code may read such state: not a number or a string, an array or a modeled collection of them.</summary>
        private static bool HasLibraryState(ITypeSymbol t) => t switch
        {
            null => false,
            IArrayTypeSymbol a => HasLibraryState(a.ElementType),
            INamedTypeSymbol n when IsPlain(n) || n.SpecialType is SpecialType.System_Array or SpecialType.System_Decimal => false,
            INamedTypeSymbol n when n.IsTupleType || n.OriginalDefinition.SpecialType == SpecialType.System_Nullable_T || Boogie.KernelTypes.IsCollection(n) =>
                (n.IsTupleType ? n.TupleElements.Select(e => e.Type) : n.TypeArguments).Any(HasLibraryState),
            INamedTypeSymbol { TypeKind: TypeKind.Struct, Arity: 0 } n when n.DeclaringSyntaxReferences.Length == 0 => !OfSystem(n),
            _ => true,
        };

        /// <summary>Does an expression, or a method it runs (these), read an array's or a span's element?</summary>
        public bool ReadsArraysIn(ExpressionSyntax e, IEnumerable<IMethodSymbol> runs) =>
            runs.Any(ReadsArrays) || e.DescendantNodesAndSelf().Any(n => n is ElementAccessExpressionSyntax or ElementBindingExpressionSyntax);

        public bool ReadsArrays(IMethodSymbol m) =>
            Reachable(m).Any(r => _engine.ContractOf(r) is Contract c && c.HasSource &&
                (r.Parameters.Any(p => StaticChecks.IsSequence(p.Type)) ||
                 c.Declaration.DescendantNodes().OfType<ElementAccessExpressionSyntax>()
                     .Any(e => StaticChecks.IsSequence(c.Model.GetTypeInfo(e.Expression).Type))));

        /// <summary>The heap fields a [Pure] function's value may depend on (all it, or its callees, read), in a fixed order.</summary>
        public IReadOnlyList<ISymbol> ReadsOf(IMethodSymbol m) =>
            Reachable(m).SelectMany(r => DirectOf(r).Reads).Distinct(SymbolEqualityComparer.Default)
                .OrderBy(s => s.ToDisplayString()).ToList();
    }
}
