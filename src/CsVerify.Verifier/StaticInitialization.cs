using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using CsVerify.Verifier.Boogie;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;

namespace CsVerify.Verifier
{
    /// <summary>
    /// When a type is initialized, and by what code: its static initializers, in the order they are written, then its
    /// static constructor. A static member read while that code runs may still have its default value, so what is known
    /// of the member once its type is initialized (not null, one value for the whole run) is assumed in all other code,
    /// and is an obligation there: before each step of a type's initialization, every static member of the type that
    /// the step may read, itself or by what it calls, has been set (Hubert and Pichardie 2009; Pereira et al. 2025).
    /// </summary>
    internal sealed class StaticInitialization
    {
        private readonly Engine _engine;
        private readonly Dictionary<IMethodSymbol, Uses> _uses = new Dictionary<IMethodSymbol, Uses>(SymbolEqualityComparer.Default);
        private Uses _unknown;

        public StaticInitialization(Engine engine)
        {
            _engine = engine;
        }

        /// <summary>What some code reads of the static members set at initialization, and what it calls.</summary>
        private sealed class Uses
        {
            public readonly HashSet<ISymbol> Reads = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            /// <summary>The static members whose objects it may reach, or that it writes.</summary>
            public readonly HashSet<ISymbol> Shared = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            public readonly HashSet<IMethodSymbol> Callees = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            /// <summary>It runs code that isn't known: any delegate's, any override's.</summary>
            public bool Unknown;
        }

        /// <summary>
        /// A static member something is known of once its type is initialized: a readonly one keeps its value; a mutable
        /// one whose initializer gives it an object is never null.
        /// </summary>
        public static bool IsSetAtStart(ISymbol s) =>
            s is { IsStatic: true, ContainingType: not null } and (IFieldSymbol { IsConst: false } or IPropertySymbol) && s.DeclaringSyntaxReferences.Length > 0 &&
            (FieldEffects.IsStaticFixed(s) || FieldEffects.IsHeapField(s) && KernelTypes.StaticStartsWithObject(s));

        /// <summary>The static constructor (written or not) that runs before a member is used from a type's code; null if none does.</summary>
        public static IMethodSymbol RunBefore(ISymbol used, INamedTypeSymbol from)
        {
            if (used is null or IFieldSymbol { IsConst: true } || !(used.IsStatic || used is IMethodSymbol { MethodKind: MethodKind.Constructor }) ||
                used is IMethodSymbol { MethodKind: MethodKind.StaticConstructor or MethodKind.LocalFunction or MethodKind.AnonymousFunction })
            {
                return null;
            }
            var type = used.ContainingType;
            // (its own code runs once it is, or is being, initialized; but another instantiation's is another type)
            if (type == null || type.DeclaringSyntaxReferences.Length == 0 ||
                SymbolEqualityComparer.Default.Equals(type.OriginalDefinition, from?.OriginalDefinition) && (!type.IsGenericType || SymbolEqualityComparer.Default.Equals(type, type.OriginalDefinition)))
            {
                return null;
            }
            return type.OriginalDefinition.StaticConstructors.FirstOrDefault();
        }

        /// <summary>All the static constructors that run before a member is used: an object made is one of its class's bases too, each initialized.</summary>
        public static IEnumerable<IMethodSymbol> AllBefore(ISymbol used, INamedTypeSymbol from)
        {
            if (RunBefore(used, from) is IMethodSymbol own)
            {
                yield return own;
            }
            for (var b = used is IMethodSymbol { MethodKind: MethodKind.Constructor } ? used.ContainingType?.BaseType : null; b != null; b = b.BaseType)
            {
                if (b.InstanceConstructors.Select(c => RunBefore(c, from)).FirstOrDefault(c => c != null) is IMethodSymbol based)
                {
                    yield return based;
                }
            }
        }

        /// <summary>
        /// Its type has static initializers and no static constructor: .NET may run them at any time before a static field of
        /// the type is first used (C# 15.5.6.2), so what they change elsewhere would change at no known time.
        /// </summary>
        public static bool RunsAnyTime(IMethodSymbol initializer) => initializer.IsImplicitlyDeclared;

        /// <summary>A lambda an initializer keeps is made there, and runs where it is called.</summary>
        private static bool Runs(SyntaxNode value) => value is not AnonymousFunctionExpressionSyntax;

        /// <summary>The code of a type's initialization there is to read: its static initializers' values, then its static constructor.</summary>
        public static IEnumerable<SyntaxNode> CodeOf(INamedTypeSymbol type) =>
            FieldEffects.Initializers(type.OriginalDefinition, ofStatic: true).Where(x => x.member is not IFieldSymbol { IsConst: true }).Select(x => (SyntaxNode)x.init.Value).Where(Runs)
                .Concat(type.OriginalDefinition.StaticConstructors.SelectMany(c => c.DeclaringSyntaxReferences).Select(r => r.GetSyntax()).OfType<ConstructorDeclarationSyntax>());

        /// <summary>The static members of a type, of those set at its initialization, that running some code of it may read.</summary>
        public IReadOnlyList<ISymbol> ReadBy(SyntaxNode code, INamedTypeSymbol type) =>
            Reached(new[] { code }, type).Reads.Where(r => Same(r.ContainingType, type)).OrderBy(s => s.ToDisplayString()).ToList();

        private static bool Same(ITypeSymbol a, ITypeSymbol b) => SymbolEqualityComparer.Default.Equals(a.OriginalDefinition, b.OriginalDefinition);

        /// <summary>
        /// May initializing a type reach an object that is there already, or another type's static members? It is given no
        /// arguments, so it comes to them only through static members, or by code that isn't known. One that doesn't
        /// changes only its own type's static members and the objects it makes.
        /// </summary>
        public bool ReachesOthers(IMethodSymbol initializer)
        {
            if (!_reaches.TryGetValue(initializer, out bool reaches))
            {
                var type = initializer.ContainingType;
                var all = Reached(CodeOf(type), type);
                _reaches[initializer] = reaches = all.Unknown || all.Shared.Any(s => !Same(s.ContainingType, type));
            }
            return reaches;
        }

        private readonly Dictionary<IMethodSymbol, bool> _reaches = new Dictionary<IMethodSymbol, bool>(SymbolEqualityComparer.Default);

        /// <summary>What running some code of a type uses, itself and by what it calls.</summary>
        private Uses Reached(IEnumerable<SyntaxNode> code, INamedTypeSymbol type)
        {
            var all = new Uses();
            var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            var work = new Stack<IMethodSymbol>();
            void Add(Uses u)
            {
                all.Reads.UnionWith(u.Reads);
                all.Shared.UnionWith(u.Shared);
                foreach (var callee in u.Callees.Where(seen.Add))
                {
                    work.Push(callee);
                }
                if (u.Unknown && !all.Unknown)
                {
                    all.Unknown = true;
                    Add(_unknown ??= UnknownCode());
                }
            }
            var own = new Uses();
            foreach (var part in code)
            {
                Read(own, type, new[] { part });
                var (called, runs) = _engine.Fields.CallsIn(part, type);
                own.Callees.UnionWith(called);
                own.Unknown |= runs;
            }
            Add(own);
            while (work.Count > 0)
            {
                Add(UsesOf(work.Pop()));
            }
            return all;
        }

        /// <summary>
        /// Is there something to prove of a type's static members, or of the order they are set in? One not null is given
        /// nothing, or null; or an initializer reads one that a later one sets.
        /// </summary>
        public bool IsToProve(INamedTypeSymbol type)
        {
            var initializers = FieldEffects.Initializers(type, ofStatic: true).Where(x => x.member is not IFieldSymbol { IsConst: true }).ToList();
            var toSet = new HashSet<ISymbol>(type.GetMembers().Where(IsSetAtStart), SymbolEqualityComparer.Default);
            if (toSet.Any(s => IsKnownNotNull(s) && (TypeOf(s).IsValueType || !initializers.Any(i => SymbolEqualityComparer.Default.Equals(i.member, s) && !IsNull(i.init.Value)))))
            {
                return true;
            }
            foreach (var (member, init) in initializers)
            {
                if (Runs(init.Value) && ReadBy(init.Value, type).Any(toSet.Contains))
                {
                    return true;
                }
                toSet.Remove(member);
            }
            return false;
        }

        /// <summary>A static member that code assumes is not null, once its type is initialized.</summary>
        public static bool IsKnownNotNull(ISymbol s) =>
            IsSetAtStart(s) && s.ContainingType.OriginalDefinition.StaticConstructors.Length > 0 && TypeOf(s) is { } t && MathTypes.SaysNotNull(t);

        private static ITypeSymbol TypeOf(ISymbol s) => s is IFieldSymbol f ? f.Type : ((IPropertySymbol)s).Type;

        private static bool IsNull(ExpressionSyntax value)
        {
            while (value is PostfixUnaryExpressionSyntax or ParenthesizedExpressionSyntax)
            {
                value = value is PostfixUnaryExpressionSyntax p ? p.Operand : ((ParenthesizedExpressionSyntax)value).Expression;
            }
            return value.IsKind(SyntaxKind.NullLiteralExpression) || value.IsKind(SyntaxKind.DefaultLiteralExpression) || value is DefaultExpressionSyntax;
        }

        /// <summary>The static constructors that what some code of a type uses may run, but for what its specifications name.</summary>
        public IEnumerable<IMethodSymbol> StartsIn(SyntaxNode code, INamedTypeSymbol from)
        {
            var model = _engine.ModelOf(code.SyntaxTree);
            return code.DescendantNodesAndSelf(n => n == code || n is not (AnonymousFunctionExpressionSyntax or StatementSyntax))
                .SelectMany(n => n switch
                {
                    SimpleNameSyntax name => new[] { model.GetSymbolInfo(name).Symbol },
                    BaseObjectCreationExpressionSyntax made => new[] { model.GetSymbolInfo(made).Symbol },
                    ExpressionSyntax e => new[] { model.GetSymbolInfo(e).Symbol as IMethodSymbol, model.GetConversion(e).MethodSymbol },
                    _ => new ISymbol[0],
                }, (n, used) => (n, used)).SelectMany(x => AllBefore(x.used, from), (x, starts) => (x.n, starts))
                .Where(x => SpecSymbols.EnclosingSpecCall(x.n, model) == null).Select(x => x.starts).Distinct<IMethodSymbol>(SymbolEqualityComparer.Default);
        }

        private Uses UsesOf(IMethodSymbol m)
        {
            if (_uses.TryGetValue(m, out var u))
            {
                return u;
            }
            _uses[m] = u = new Uses();
            var type = m.ContainingType;
            if (m.MethodKind == MethodKind.StaticConstructor)
            {
                Read(u, type, CodeOf(type));
            }
            else
            {
                Read(u, type, m.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).Where(n => n is not TypeDeclarationSyntax));
                if (m.MethodKind == MethodKind.Constructor && type.DeclaringSyntaxReferences.Length > 0)
                {
                    Read(u, type, FieldEffects.Initializers(type.OriginalDefinition).Select(x => x.init.Value));
                }
            }
            var (callees, unknown) = _engine.Fields.CallsOf(m);
            u.Callees.UnionWith(callees);
            u.Callees.UnionWith(_engine.Fields.StartsOf(m));
            u.Unknown |= unknown && !Engine.IsOverridable(m);
            return u;
        }

        /// <summary>The members read in some code, the clauses of its specifications too; not in a lambda, which runs where it is called.</summary>
        private void Read(Uses u, INamedTypeSymbol from, IEnumerable<SyntaxNode> code)
        {
            foreach (var root in code)
            {
                var model = _engine.ModelOf(root.SyntaxTree);
                foreach (var node in root.DescendantNodesAndSelf(n => n == root || n is not AnonymousFunctionExpressionSyntax || SpecSymbols.EnclosingSpecCall(n, model) != null))
                {
                    if (node is not SimpleNameSyntax name || model.GetSymbolInfo(name).Symbol is not ISymbol s)
                    {
                        continue;
                    }
                    if (s is { IsStatic: true, ContainingType: not null } and (IFieldSymbol { IsConst: false } or IPropertySymbol or IEventSymbol) && s.DeclaringSyntaxReferences.Length > 0 &&
                        !(((s as IFieldSymbol)?.Type ?? (s as IPropertySymbol)?.Type) is { } held && (held.IsUnmanagedType || held.SpecialType == SpecialType.System_String) && !IsWritten(name, model)))
                    {
                        u.Shared.Add(s.OriginalDefinition);
                    }
                    if (IsSetAtStart(s))
                    {
                        ExpressionSyntax access = name.Parent is MemberAccessExpressionSyntax ma && ma.Name == name ? ma : name;
                        if (FieldEffects.Usage(access, model).read && !(access.Parent is ArgumentSyntax { Parent.Parent: InvocationExpressionSyntax call } && model.GetOperation(call) is INameOfOperation))
                        {
                            u.Reads.Add(s.OriginalDefinition);
                        }
                    }
                    // (a specification's functions: they read what the clause is of)
                    var called = s as IMethodSymbol ?? (s as IPropertySymbol)?.GetMethod;
                    if (called?.DeclaringSyntaxReferences.Length > 0 && SpecSymbols.EnclosingSpecCall(name, model) != null)
                    {
                        u.Callees.Add((called.ReducedFrom ?? called).OriginalDefinition);
                    }
                    u.Callees.UnionWith(AllBefore(s, from));
                }
            }
        }

        private static bool IsWritten(SimpleNameSyntax name, SemanticModel model) =>
            Writes.At(name.Parent is MemberAccessExpressionSyntax access && access.Name == name ? access : name, model);

        /// <summary>The program's code that code not known may run: what is made a delegate, overrides, and implements an interface's members.</summary>
        private Uses UnknownCode()
        {
            var u = new Uses();
            foreach (var tree in _engine.UserTrees)
            {
                var model = _engine.ModelOf(tree);
                foreach (var node in tree.GetRoot().DescendantNodes().OfType<ExpressionSyntax>())
                {
                    if (node is AnonymousFunctionExpressionSyntax lambda && SpecSymbols.EnclosingSpecCall(lambda, model) == null)
                    {
                        var type = model.GetEnclosingSymbol(lambda.SpanStart)?.ContainingType;
                        Read(u, type, new[] { lambda });
                        u.Callees.UnionWith(_engine.Fields.CallsIn(lambda, type).callees);
                    }
                    else if (node is SimpleNameSyntax or MemberAccessExpressionSyntax && model.GetOperation(node) is IMethodReferenceOperation { Method: var made } && made.OriginalDefinition.DeclaringSyntaxReferences.Length > 0)
                    {
                        u.Callees.Add((made.ReducedFrom ?? made).OriginalDefinition);
                    }
                }
            }
            foreach (var type in _engine.SourceTypes)
            {
                u.Callees.UnionWith(type.GetMembers().OfType<IMethodSymbol>().Where(m => m.IsOverride));
                u.Callees.UnionWith(type.AllInterfaces.SelectMany(i => i.GetMembers()).Select(type.FindImplementationForInterfaceMember).OfType<IMethodSymbol>()
                    .Select(m => m.OriginalDefinition).Where(m => m.DeclaringSyntaxReferences.Length > 0));
            }
            return u;
        }

        /// <summary>What initializing a type changes that code elsewhere may know of: anything but the type's own static members, which nothing has used yet.</summary>
        public (IReadOnlyList<ISymbol> fields, bool all, bool arrays) Changes(IMethodSymbol initializer)
        {
            if (_changes.TryGetValue(initializer, out var known))
            {
                return known;
            }
            var (fields, all) = _engine.Fields.WritesOf(initializer);
            var outside = fields.Where(f => !(f.IsStatic && f is not IMethodSymbol && SymbolEqualityComparer.Default.Equals(f.ContainingType, initializer.ContainingType))).ToList();
            return _changes[initializer] = (outside, all, _engine.MayWriteHeap(initializer));
        }

        private readonly Dictionary<IMethodSymbol, (IReadOnlyList<ISymbol>, bool, bool)> _changes = new Dictionary<IMethodSymbol, (IReadOnlyList<ISymbol>, bool, bool)>(SymbolEqualityComparer.Default);

        /// <summary>Does initializing a type change anything code elsewhere may know of?</summary>
        public bool ChangesOutside(IMethodSymbol initializer) => ReachesOthers(initializer) && Changes(initializer) is var (fields, all, arrays) && (all || arrays || fields.Count > 0);
    }
}
