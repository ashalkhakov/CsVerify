using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace CsVerify.Verifier
{
    /// <summary>
    /// Writes a library's public contracts as [ContractsFor] stubs (a spec assembly's source).
    ///
    /// A stub is trusted, and its reader has nothing else, so it says only what the library's code is held to: each
    /// clause as written, over what the library's users can name. What they can't name is said another way, where there
    /// is one that means the same:
    /// <list type="bullet">
    /// <item>a field or an auto-property of a class is a [Model] function: a field is a map from object to value, and so
    /// is a model function, changed by the same frames (Spec.Modifies);</item>
    /// <item>a [Pure] function that isn't public, or that a stub can't be, is its definition, written out.</item>
    /// </list>
    /// A member of which a precondition or the frame can't be said gets no stub (a call of it is then a library call,
    /// of which nothing is known and which may change what it is handed), and a postcondition that can't is left out.
    /// </summary>
    internal sealed partial class SpecWriter
    {
        private readonly Engine _engine;
        private readonly string _library;
        private readonly string _namespace;

        /// <summary>Members given no stub, and why: found when a stub didn't compile. They are left out of the next round.</summary>
        private readonly Dictionary<IMethodSymbol, string> _refused = new Dictionary<IMethodSymbol, string>(SymbolEqualityComparer.Default);
        /// <summary>Fields a member may change without its stub, or lack of one, saying so: nothing is said of them.</summary>
        private readonly HashSet<ISymbol> _leaky = new HashSet<ISymbol>(SymbolEqualityComparer.Default);

        // one round's
        private readonly Dictionary<ISymbol, string> _models = new Dictionary<ISymbol, string>(SymbolEqualityComparer.Default);
        private readonly Dictionary<IMethodSymbol, string> _stubs = new Dictionary<IMethodSymbol, string>(SymbolEqualityComparer.Default);
        private readonly HashSet<IMethodSymbol> _visited = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
        private readonly Dictionary<IMethodSymbol, bool> _functions = new Dictionary<IMethodSymbol, bool>(SymbolEqualityComparer.Default);
        /// <summary>A function that clauses may already name turned out to have no stub: they are written again without it.</summary>
        private bool _again;
        private readonly List<(IMethodSymbol member, SyntaxNode at, string message)> _notes = new List<(IMethodSymbol, SyntaxNode, string)>();

        public SpecWriter(Engine engine, string library)
        {
            _engine = engine;
            _library = library;
            _namespace = Identifier(library) + "_Contracts";
        }

        /// <summary>A contract, or a part of one, that can't be said in the library's public terms.</summary>
        private sealed class Unsayable : Exception
        {
            public Unsayable(string why) : base(why) { }
        }

        /// <summary>
        /// The stubs' source, which compiles (what doesn't is left out and said to be). Rounds, as what is left out
        /// changes what may be said of the rest; each leaves out more, so they end.
        /// </summary>
        public SpecAssemblyResult Write(Func<string, CSharpCompilation> compile)
        {
            while (true)
            {
                Round();
                if (_again || Leaks())
                {
                    continue;
                }
                var (source, lines) = Render();
                var compilation = compile(source);
                bool again = false;
                var failed = compilation.GetDiagnostics().Where(d => d.Severity == DiagnosticSeverity.Error)
                    .Select(d => (line: d.Location.GetLineSpan().StartLinePosition.Line, message: d.GetMessage()))
                    .Concat(ContractStubs.For(compilation).Errors.Where(e => e.method != null && SpecAssembly.IsSource(e.method.Locations[0].SourceTree))
                        .Select(e => (line: e.method.Locations[0].GetLineSpan().StartLinePosition.Line, e.message))).ToList();
                foreach (var (line, message) in failed)
                {
                    var owner = lines.LastOrDefault(l => l.line <= line).member;
                    switch (owner)
                    {
                        case IMethodSymbol m:
                            again |= _refused.TryAdd(m, "its stub doesn't compile: " + message);
                            break;
                        case ISymbol field:
                            again |= _leaky.Add(field);
                            break;
                    }
                }
                if (again)
                {
                    continue;
                }
                if (failed.Count > 0)
                {
                    throw new ArgumentException("the spec assembly doesn't compile: " + failed[0].message);
                }
                var result = new SpecAssemblyResult { Source = source };
                result.Members.AddRange(_stubs.Keys.Select(m => m.ToDisplayString()).OrderBy(x => x, StringComparer.Ordinal));
                foreach (var (_, at, message) in _notes)
                {
                    result.LeftOut.Add(new VerificationDiagnostic("CSV1038", false, message, at.GetLocation().GetLineSpan()));
                }
                return result;
            }
        }

        private void Round()
        {
            _models.Clear();
            _stubs.Clear();
            _visited.Clear();
            _functions.Clear();
            _notes.Clear();
            _again = false;
            _suffix = 0;
            foreach (var m in Members())
            {
                Stub(m);
            }
        }

        // ================================================================================= the library's surface

        /// <summary>Can the library's users name it (or, protected, derive and call it)?</summary>
        private static bool Visible(ISymbol s)
        {
            for (; s != null && s is not INamespaceSymbol; s = s.ContainingSymbol)
            {
                if (s.DeclaredAccessibility is not (Accessibility.Public or Accessibility.Protected or Accessibility.ProtectedOrInternal))
                {
                    return false;
                }
            }
            return true;
        }

        /// <summary>Can any code name it? (A stub is no derived class.)</summary>
        private static bool Public(ISymbol s)
        {
            for (; s != null && s is not INamespaceSymbol; s = s.ContainingSymbol)
            {
                if (s.DeclaredAccessibility is not (Accessibility.Public or Accessibility.NotApplicable))
                {
                    return false;
                }
            }
            return true;
        }

        private static bool Public(ITypeSymbol t) => t switch
        {
            IArrayTypeSymbol a => Public(a.ElementType),
            ITypeParameterSymbol => true,
            IDynamicTypeSymbol => true,
            INamedTypeSymbol n => Public((ISymbol)n) && n.TypeArguments.All(Public) && (n.ContainingType == null || Public(n.ContainingType)),
            _ => false, // (a pointer)
        };

        private bool Own(ISymbol s) => s?.OriginalDefinition.DeclaringSyntaxReferences.Length > 0 && s.ContainingAssembly?.Name == _engine.Compilation.AssemblyName;

        /// <summary>The visible members of the library's visible types, in a fixed order: methods, constructors and accessors.</summary>
        private IEnumerable<IMethodSymbol> Members() => _engine.SourceTypes.Distinct<INamedTypeSymbol>(SymbolEqualityComparer.Default)
            .Where(t => Own(t) && t.TypeKind is TypeKind.Class or TypeKind.Struct or TypeKind.Interface && Public((ISymbol)t) && !SpecSymbols.IsContractsClass(t))
            .OrderBy(t => t.ToDisplayString(), StringComparer.Ordinal)
            .SelectMany(t => t.GetMembers().OfType<IMethodSymbol>())
            .Where(m => Visible(m) && m.MethodKind is MethodKind.Ordinary or MethodKind.Constructor or MethodKind.PropertyGet or MethodKind.PropertySet or MethodKind.UserDefinedOperator or MethodKind.Conversion);

        private static SyntaxNode At(IMethodSymbol m) =>
            new[] { m, m.AssociatedSymbol, m.ContainingType }.Where(s => s != null).SelectMany(s => s.DeclaringSyntaxReferences).First().GetSyntax() switch
            {
                ArrowExpressionClauseSyntax a => a.Parent,
                var n => n,
            };

        // ================================================================================= what may be said of state

        /// <summary>
        /// Is a field of an object (or auto-property) one whose value a [Model] function may be? Every change of it by
        /// the library is then within the frame of a stub, or is a call that forgets all model state; and the library's
        /// users can't write it themselves but through a setter, which has a stub.
        /// </summary>
        private bool Modelled(ISymbol field)
        {
            field = field.OriginalDefinition;
            var type = (field as IFieldSymbol)?.Type ?? (field as IPropertySymbol)?.Type;
            return !field.IsStatic && (FieldEffects.IsHeapField(field) || IsStructState(field)) && Own(field) && !_leaky.Contains(field) && Public((ISymbol)field.ContainingType) &&
                   // (a generic type's: a model gives a type parameter's value, or one of a type without any, IsGenericModel)
                   !IsGeneric(field.ContainingType.ContainingType) && (type is ITypeParameterSymbol || !Boogie.KernelTypes.HasTypeParameter(type)) && !SpecSymbols.IsOwned(field.ContainingType) &&
                   type != null && Public(type) && !type.IsRefLikeType && !IsProof(type) &&
                   !(field is IFieldSymbol { IsReadOnly: false } && Visible(field)) &&
                   !field.GetAttributes().Any(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace) &&
                   field is not IFieldSymbol { IsVolatile: true };
        }

        /// <summary>A struct's field or auto-property: a part of its value, which nothing changes but where the value is.</summary>
        private static bool IsStructState(ISymbol s) => s is { IsStatic: false, ContainingType: { IsValueType: true, TypeKind: TypeKind.Struct } } &&
            (s is IFieldSymbol { IsImplicitlyDeclared: false } || s is IPropertySymbol p && (FieldEffects.IsAutoProperty(p) || DataTypes.IsPositional(p)));

        /// <summary>A struct's public field, which its users read and write as it is: no model function's.</summary>
        private static bool IsOpenField(ISymbol s) => s is IFieldSymbol && IsStructState(s) && Public(s);

        private static bool IsGeneric(INamedTypeSymbol t) => t != null && (t.IsGenericType || IsGeneric(t.ContainingType));

        /// <summary>A type of CsVerify's own: a ghost value, a view, a set of objects.</summary>
        private static bool IsProof(ITypeSymbol t) => t switch
        {
            IArrayTypeSymbol a => IsProof(a.ElementType),
            INamedTypeSymbol n => n.ContainingNamespace?.ToDisplayString().StartsWith(SpecSymbols.Namespace + ".") == true || n.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace || n.TypeArguments.Any(IsProof),
            _ => false,
        };

        /// <summary>The model function that is a field's value.</summary>
        private string Model(ISymbol field)
        {
            field = field.OriginalDefinition;
            if (!_models.TryGetValue(field, out var name))
            {
                // (named for its class: a program's model functions have a name each)
                _models[field] = name = Identifier(field.ContainingType.ToDisplayString()) + "_" + field.Name;
            }
            return $"StateOf.{name}";
        }

        /// <summary>
        /// Leaves out the fields that a member without a stub may change where a call of it, to its caller, doesn't. A
        /// library method without a contract is taken to change the model state of any object, where it is called on, or
        /// handed, one that has some; and what the kernel has no model of, where on or with an object of that kind. One
        /// handed nothing (Registry.Reset()), or what may be a number or null at the call (a T, an object), changes
        /// neither; nor does reading a property, or making an object. Did this find any?
        /// </summary>
        private bool Leaks()
        {
            var modelled = _models.Keys.Select(f => f.ContainingType).Distinct<INamedTypeSymbol>(SymbolEqualityComparer.Default).ToList();
            // (a struct's are of its value, which only what has the variable changes: Boogie has it so)
            modelled.RemoveAll(t => t.IsValueType);
            bool HasModels(ITypeSymbol t) => t is INamedTypeSymbol && modelled.Any(x => DataTypes.Derives(t, x));
            // (an object of the library's, of a class with no model function above it or below)
            bool HasHidden(ITypeSymbol t) => t is INamedTypeSymbol { TypeKind: TypeKind.Class } && Own(t) && !modelled.Any(x => DataTypes.Derives(t, x) || DataTypes.Derives(x, t));
            bool Handed(IMethodSymbol m, Func<ITypeSymbol, bool> such) => m.MethodKind == MethodKind.Ordinary &&
                (!m.IsStatic && such(m.ContainingType) ||
                 m.Parameters.Any(p => p.RefKind == RefKind.None && p.NullableAnnotation == NullableAnnotation.NotAnnotated && such(p.Type)));
            int before = _leaky.Count;
            foreach (var m in Members().Where(m => !_stubs.ContainsKey(m)))
            {
                if (_engine.Fields.ReachesNoObject(m) || m.IsImplicitlyDeclared && m.MethodKind == MethodKind.Ordinary && AsksOnlyParts(m.ContainingType, new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default)))
                {
                    continue;
                }
                bool models = Handed(m, HasModels), hidden = Handed(m, HasHidden);
                bool Unseen(ISymbol f) => !(HasModels(f.ContainingType) ? models : hidden);
                var (fields, all) = WritesOf(m);
                _leaky.UnionWith(fields.Where(f => !SpecSymbols.IsModel(f) && Unseen(f)));
                // (what it changes in other libraries' objects, a list's elements say: what is said of those is said through
                // the fields that hold them)
                var others = fields.OfType<IMethodSymbol>().Where(SpecSymbols.IsModel).Select(f => f.Parameters[0].Type.OriginalDefinition).ToList();
                if (all || others.Count > 0)
                {
                    _leaky.UnionWith(OwnFields().Where(f => Unseen(f) && (all || others.Any(o => Holds(TypeOf(f), o)))));
                }
            }
            return _leaky.Count > before;
        }

        /// <summary>
        /// Do a type's Equals, GetHashCode and ToString run no code anyone wrote: a record's, which the compiler writes to
        /// ask those of its parts, and theirs neither? (They then change nothing.)
        /// </summary>
        private bool AsksOnlyParts(ITypeSymbol t, HashSet<ITypeSymbol> seen) =>
            FieldEffects.IsPlain(t) || t is INamedTypeSymbol { IsValueType: true } library && !Own(library) && library.TypeArguments.All(x => AsksOnlyParts(x, seen)) ||
            t is INamedTypeSymbol { TypeKind: TypeKind.Class or TypeKind.Struct } n && Own(n) && (n.IsSealed || n.IsValueType) && n.BaseType?.SpecialType is SpecialType.System_Object or SpecialType.System_ValueType &&
            (!seen.Add(n) ||
             !n.GetMembers().OfType<IMethodSymbol>().Any(x => !x.IsImplicitlyDeclared && x.Name is "Equals" or "GetHashCode" or "ToString" or "PrintMembers" or "op_Equality") &&
             n.GetMembers().OfType<IFieldSymbol>().Where(x => !x.IsStatic).All(x => AsksOnlyParts(x.Type, seen)));

        /// <summary>The fields a call may change, but those of a library's object it makes, which none had before.</summary>
        private (HashSet<ISymbol> fields, bool all) WritesOf(IMethodSymbol m) => _engine.Fields.WritesOf(m, made =>
            made.MethodKind == MethodKind.Constructor && !Own(made) && _engine.ContractOf(made.OriginalDefinition) is { IsStub: true, Modifies: null } && !_engine.Fields.RunsUserCode(made));

        private IEnumerable<ISymbol> OwnFields() => _engine.SourceTypes.Where(Own).SelectMany(t => t.GetMembers()).Where(f => !f.IsStatic && FieldEffects.IsHeapField(f));

        private static ITypeSymbol TypeOf(ISymbol field) => (field as IFieldSymbol)?.Type ?? ((IPropertySymbol)field).Type;

        /// <summary>Could a value of a type be, or lead to, an object of another?</summary>
        private static bool Holds(ITypeSymbol t, ITypeSymbol other) => !FieldEffects.IsPlain(t) && t switch
        {
            IArrayTypeSymbol a => Holds(a.ElementType, other),
            INamedTypeSymbol n => n.SpecialType == SpecialType.System_Object || n.TypeKind is TypeKind.Interface or TypeKind.Struct || other is ITypeParameterSymbol || other.SpecialType == SpecialType.System_Object ||
                                  other.TypeKind == TypeKind.Interface || DataTypes.Derives(n, other) || DataTypes.Derives(other, n) || n.TypeArguments.Any(x => Holds(x, other)),
            _ => true,
        };

        /// <summary>
        /// Is a member a function to the library's users: [Pure] (or an expression with no effects), and its value, as
        /// its stub's, of its arguments alone where it is static, and of the state where it is an object's?
        /// </summary>
        private bool Function(IMethodSymbol m)
        {
            m = m.OriginalDefinition;
            if (_functions.TryGetValue(m, out var known))
            {
                return known;
            }
            return _functions[m] = IsFunction(m);
        }

        private bool IsFunction(IMethodSymbol m)
        {
            if (!Public((ISymbol)m) || _refused.ContainsKey(m) || m.ReturnsVoid || m.IsAsync || m.RefKind != RefKind.None ||
                m.MethodKind is not (MethodKind.Ordinary or MethodKind.PropertyGet) || m.ContainingType.ContainingType?.IsGenericType == true ||
                m.Parameters.Any(p => p.RefKind != RefKind.None || IsProof(p.Type) || p.Type.IsRefLikeType) || IsProof(m.ReturnType) || m.ReturnType.IsRefLikeType || SpecSymbols.IsOwned(m.ContainingType) ||
                SpecSymbols.IsLemma(m) || SpecSymbols.IsGhostFunction(m) || SpecSymbols.IsPredicate(m) || SpecSymbols.IsInvariant(m) ||
                !m.IsStatic && m.ContainingType.IsValueType && Boogie.KernelTypes.WritesStructThis(m))
            {
                return false;
            }
            if (m.AssociatedSymbol is IPropertySymbol p0 && (FieldEffects.IsHeapField(p0) || IsStructState(p0)))
            {
                return Modelled(p0);
            }
            if (m.AssociatedSymbol is IPropertySymbol auto && FieldEffects.IsAutoProperty(auto) || !_engine.ContractOf(m).IsPure)
            {
                return false;
            }
            var reads = _engine.Fields.ReadsOf(m);
            if (m.IsStatic)
            {
                return reads.Count == 0 && !_engine.Fields.Runs(m).Where(Own).Any(r => ReadsObjects(r) || ReadsStatics(r) || ReadsCells(r));
            }
            return reads.All(f => SpecSymbols.IsModel(f) || !f.IsStatic && !_leaky.Contains(f)) && !_engine.Fields.Runs(m).Where(Own).Any(r => ReadsStatics(r) || ReadsCells(r));
        }

        /// <summary>Does it name a static field of the library's (a readonly one's object may change), or another library's static property?</summary>
        private bool ReadsStatics(IMethodSymbol m) =>
            _engine.ContractOf(m) is { HasSource: true } c &&
            c.Declaration.DescendantNodes().OfType<SimpleNameSyntax>().Select(n => c.Model.GetSymbolInfo(n).Symbol)
                .Any(s => s is IFieldSymbol { IsStatic: true, IsConst: false } f && !(f.IsReadOnly && FieldEffects.IsPlain(f.Type)) ||
                          s is IPropertySymbol { IsStatic: true } p && (!Own(p) || FieldEffects.IsAutoProperty(p)));

        /// <summary>Does it read an array's cells, or a span's (or hand it to what may)? Its length and which one it is aren't its cells.</summary>
        private bool ReadsCells(IMethodSymbol m) =>
            _engine.ContractOf(m) is { HasSource: true } c &&
            c.Declaration.DescendantNodes().OfType<ExpressionSyntax>().Any(e => e is not TypeSyntax { Parent: ArrayTypeSyntax or ParameterSyntax } && c.Model.GetSymbolInfo(e).Symbol is not ITypeSymbol &&
                c.Model.GetTypeInfo(e).Type is IArrayTypeSymbol or INamedTypeSymbol { Name: "Span" or "ReadOnlySpan" or "Memory" or "ReadOnlyMemory" } &&
                !(e.Parent is MemberAccessExpressionSyntax { Name.Identifier.Text: "Length" } a && a.Expression == e ||
                  e.Parent is MemberAccessExpressionSyntax q && q.Name == e || e.Parent is BinaryExpressionSyntax { RawKind: (int)SyntaxKind.EqualsExpression or (int)SyntaxKind.NotEqualsExpression }));

        /// <summary>
        /// Does it ask an object for anything (a list's Count, an interface's member)? A static function of the library's
        /// is, to its users, of its arguments alone, and the object may answer otherwise later.
        /// </summary>
        private bool ReadsObjects(IMethodSymbol m)
        {
            var c = _engine.ContractOf(m);
            return c.HasSource && c.Declaration.DescendantNodes().OfType<ExpressionSyntax>().Any(e => c.Model.GetSymbolInfo(e).Symbol is IFieldSymbol or IPropertySymbol or IMethodSymbol { MethodKind: MethodKind.Ordinary or MethodKind.ReducedExtension or MethodKind.DelegateInvoke } &&
                e switch
                {
                    MemberAccessExpressionSyntax a => Object(a.Expression),
                    ConditionalAccessExpressionSyntax a => Object(a.Expression),
                    ElementAccessExpressionSyntax a => Object(a.Expression),
                    InvocationExpressionSyntax i => i.ArgumentList.Arguments.Any(a => Object(a.Expression)) && !(c.Model.GetSymbolInfo(i).Symbol is { } callee && (Own(callee) || SpecSymbols.IsSpecClass(callee.ContainingType))),
                    _ => false,
                } || e is ConditionalAccessExpressionSyntax q && Object(q.Expression));

            bool Object(ExpressionSyntax e) => c.Model.GetSymbolInfo(e).Symbol is not INamespaceOrTypeSymbol && c.Model.GetTypeInfo(e).Type is { } t && !FieldEffects.IsPlain(t) && !(t.IsValueType && t is INamedTypeSymbol { IsGenericType: false });
        }

        // ================================================================================= stubs

        /// <summary>The member's stub, if it has a contract that can be said.</summary>
        private void Stub(IMethodSymbol m)
        {
            m = m.OriginalDefinition;
            if (!_visited.Add(m) || SpecSymbols.IsLemma(m) || SpecSymbols.IsGhostFunction(m) || SpecSymbols.IsInvariant(m) || SpecSymbols.IsPredicate(m))
            {
                return;
            }
            var property = m.AssociatedSymbol as IPropertySymbol;
            if (property != null && (FieldEffects.IsHeapField(property) || IsStructState(property)) && _engine.ContractOf(m) is { Requires.Count: 0, Ensures.Count: 0, Modifies: null })
            {
                Accessor(m, property);
                return;
            }
            var c = _engine.ContractOf(m);
            if (IsPositionalConstructor(m) && c is { Requires.Count: 0, Ensures.Count: 0, Modifies: null })
            {
                Positional(m);
                return;
            }
            bool function = Function(m);
            bool says = c.Requires.Count > 0 || c.Ensures.Count > 0 || c.ThrowEnsures.Count > 0 || c.Modifies != null;
            if (!says && !SpecSymbols.IsPure(m) && !(function && m.MethodKind == MethodKind.PropertyGet))
            {
                return; // (it has no contract)
            }
            var what = $"the contract of '{Name(m)}' isn't in the spec assembly: ";
            if (!says && !function)
            {
                _notes.Add((m, At(m), what + (_refused.TryGetValue(m, out var refused) ? refused : "it is a function that a stub can't be (it reads an array, static state, or what a member without a contract may change)")));
                return;
            }
            try
            {
                var (body, notes) = Contract(m, c, function);
                if (body == null)
                {
                    return;
                }
                _stubs[m] = body;
                _notes.AddRange(notes.Select(n => (m, n.at, n.message)));
            }
            catch (Unsayable e)
            {
                _again |= function && _refused.TryAdd(m, e.Message);
                _notes.Add((m, At(m), what + e.Message));
            }
        }

        /// <summary>An auto-property's: a model function's value, read and set.</summary>
        private void Accessor(IMethodSymbol m, IPropertySymbol property)
        {
            if (!Modelled(property) || _refused.ContainsKey(m))
            {
                return;
            }
            var self = TypeName(SelfType(m.ContainingType));
            var type = TypeName(property.Type);
            var value = $"{Model(property)}(@this)";
            _stubs[m] = m.MethodKind == MethodKind.PropertyGet
                ? $"[global::CsVerify.Pure]\npublic static {type} {Escape(m.Name)}({self} @this)\n{{\n{Is(property.Type, value)}\nthrow null!;\n}}"
                : m.ContainingType.IsValueType
                ? $"public static void {Escape(m.Name)}(ref {self} @this, {type} value)\n{{\nglobal::CsVerify.Spec.Ensures({Same(property.Type, value, "value")});\n" +
                  string.Concat(Kept(m.ContainingType, property).Select(k => $"global::CsVerify.Spec.Ensures({k});\n")) + "throw null!;\n}"
                : $"public static void {Escape(m.Name)}({self} @this, {type} value)\n{{\nglobal::CsVerify.Spec.Modifies(global::CsVerify.ObjSet.Of(@this));\n" +
                  $"global::CsVerify.Spec.Ensures({Same(property.Type, value, "value")});\nthrow null!;\n}}";
        }

        /// <summary>
        /// That a struct's fields and auto-properties, but one, are as they were: what a write of that one leaves. (Not
        /// where fields are laid out by hand, and may overlap.)
        /// </summary>
        private IEnumerable<string> Kept(INamedTypeSymbol type, ISymbol but) =>
            from s in type.GetMembers()
            where !type.GetMembers().OfType<IFieldSymbol>().Any(f => f.GetAttributes().Any(a => a.AttributeClass?.Name == "FieldOffsetAttribute"))
            where IsStructState(s) && !SymbolEqualityComparer.Default.Equals(s, but) && (IsOpenField(s) || Modelled(s))
            let now = IsOpenField(s) ? $"@this.{Escape(s.Name)}" : $"{Model(s)}(@this)"
            select Same(TypeOf(s), now, $"global::CsVerify.Spec.Old({now})");

        /// <summary>The constructor a record struct's parameters declare: it sets the property of each, and is written by no one.</summary>
        private static bool IsPositionalConstructor(IMethodSymbol m) =>
            m is { MethodKind: MethodKind.Constructor, Parameters.Length: > 0, ContainingType: { IsValueType: true, IsRecord: true } } && m.DeclaringSyntaxReferences.Any(r => r.GetSyntax() is RecordDeclarationSyntax);

        private void Positional(IMethodSymbol m)
        {
            // (a property of its own declaration may be of anything else)
            var set = m.Parameters.Select(p => (p, of: m.ContainingType.GetMembers(p.Name).OfType<IPropertySymbol>().FirstOrDefault(DataTypes.IsPositional)))
                .Where(x => x.of != null && Modelled(x.of)).ToList();
            if (_refused.ContainsKey(m) || m.Parameters.Any(p => p.RefKind != RefKind.None || !Public(p.Type)) || set.Count == 0)
            {
                return;
            }
            var self = TypeName(SelfType(m.ContainingType));
            _stubs[m] = $"public static {self} @new({string.Join(", ", m.Parameters.Select(p => $"{TypeName(p.Type)} {Escape(p.Name)}"))})\n{{\n" +
                        string.Concat(set.Select(x => $"global::CsVerify.Spec.Ensures<{self}>(r_ => {Same(x.of.Type, $"{Model(x.of)}(r_)", Escape(x.p.Name))});\n")) + "throw null!;\n}";
        }

        /// <summary>A function's value: a postcondition that is its definition.</summary>
        private string Is(ITypeSymbol type, string value) => $"global::CsVerify.Spec.Ensures<{TypeName(type)}>(r_ => {Same(type, "r_", $"({value})")});";

        /// <summary>
        /// The equality of two values as the values they are: C#'s == where it is that, Ghost's otherwise (a type
        /// parameter's, a struct's with no ==, a floating-point number's, whose NaN is not == itself).
        /// </summary>
        private static string Same(ITypeSymbol type, string a, string b)
        {
            var t = type is INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Nullable_T } n ? n.TypeArguments[0] : type;
            bool plain = t.TypeKind is TypeKind.Enum or TypeKind.Class or TypeKind.Interface or TypeKind.Delegate or TypeKind.Array ||
                         t.SpecialType is SpecialType.System_Boolean or SpecialType.System_Char or SpecialType.System_Decimal or SpecialType.System_DateTime or
                             >= SpecialType.System_SByte and <= SpecialType.System_UInt64;
            return plain ? $"{a} == {b}" : $"global::CsVerify.Ghost.Of({a}) == global::CsVerify.Ghost.Of({b})";
        }

        private (string body, List<(SyntaxNode at, string message)> notes) Contract(IMethodSymbol m, Contract c, bool function)
        {
            var notes = new List<(SyntaxNode, string)>();
            var type = m.ContainingType;
            bool ctor = m.MethodKind == MethodKind.Constructor;
            Shape(m, c, function);

            var env = Environment(m, c);
            var lines = new List<string>();
            // (its guards, as code: they are read of the stub as they were of the member. One that can't be said is left to
            // the library's code, which throws)
            var guards = new List<string>();
            foreach (var g in c.Requires.Select(Guard.Of).Where(g => g != null))
            {
                try
                {
                    guards.Add(Written(g, env));
                }
                catch (Unsayable e)
                {
                    notes.Add((g.Syntax, $"the guard '{g.Text}' of '{Name(m)}' isn't in the spec assembly: {e.Message}"));
                }
            }
            foreach (var r in c.Requires.Where(r => Guard.Of(r) == null))
            {
                try
                {
                    lines.Add($"global::CsVerify.Spec.Requires({Translate(r.Syntax, env)});");
                }
                catch (Unsayable e)
                {
                    throw new Unsayable($"its precondition '{r.Syntax}' can't be said in public terms ({e.Message})");
                }
            }
            if (c.Modifies != null)
            {
                try
                {
                    lines.Add($"global::CsVerify.Spec.Modifies({Translate(c.Modifies.Syntax, env)});");
                }
                catch (Unsayable e)
                {
                    throw new Unsayable($"its frame '{c.Modifies.Syntax}' can't be said in public terms ({e.Message})");
                }
            }
            else if (!c.IsPure && c.Default == FrameDefault.Self && !m.IsStatic && !type.IsValueType)
            {
                lines.Add("global::CsVerify.Spec.Modifies(global::CsVerify.ObjSet.Of(@this));");
            }
            else if (!c.IsPure && (c.Default == FrameDefault.Inferred || type.IsValueType))
            {
                // (a stub without a frame changes nothing: that must be so. A constructor's own object is new)
                var (fields, all) = WritesOf(m);
                if (all || _engine.MayWriteHeap(m) || fields.Count > 0)
                {
                    throw new Unsayable("it changes objects or arrays (or runs code that may), and says which in no Spec.Modifies");
                }
            }
            int promised = 0;
            void Promise(SyntaxNode at, Func<string> clause)
            {
                try
                {
                    lines.Add(clause());
                    promised++;
                }
                catch (Unsayable e)
                {
                    notes.Add((at, $"the postcondition '{at}' of '{Name(m)}' isn't in the spec assembly: {e.Message}"));
                }
            }
            foreach (var post in c.Ensures.Where(p => p.Expr != null))
            {
                Promise(post.Syntax, () =>
                {
                    if (post.Guard != null)
                    {
                        throw new Unsayable("the member it is inherited from promises it only under its own precondition");
                    }
                    // (Spec.Ensures(P) of a constructor is of the new object, its stub's result)
                    if (ctor)
                    {
                        return $"global::CsVerify.Spec.Ensures<{TypeName(SelfType(type))}>(r_ => {Translate(post.Expr.Syntax, env with { Self = "r_" })});";
                    }
                    return Translate(post.Syntax, env) + ";";
                });
            }
            foreach (var (_, _, syntax) in c.ThrowEnsures)
            {
                Promise(syntax, () => Translate(syntax, env) + ";");
            }
            if (function && Definition(m, c) is { } value && !Recursive(m))
            {
                try
                {
                    lines.Add(Is(m.ReturnType, Converted(c.PureBody.Type, m.ReturnType, Translate(value, env with { Inlined = env.Inlined.Add(m) }))));
                }
                catch (Unsayable e)
                {
                    if (SpecSymbols.IsPure(m))
                    {
                        notes.Add((At(m), $"the definition of '{Name(m)}' isn't in the spec assembly (its value is known only by its postconditions): {e.Message}"));
                    }
                }
            }
            // (a struct's member that leaves it as it is, where the struct's code doesn't say so with readonly)
            bool byRef = !m.IsStatic && !ctor && type.IsValueType && !function && !m.IsReadOnly;
            if (byRef && !Boogie.KernelTypes.WritesStructThis(m))
            {
                lines.Add("global::CsVerify.Spec.Ensures(global::CsVerify.Ghost.Of(@this) == global::CsVerify.Spec.Old(global::CsVerify.Ghost.Of(@this)));");
                promised++;
            }
            if (!function && c.Requires.Count(r => Guard.Of(r) == null) + guards.Count == 0 && promised == 0 && c.Modifies == null)
            {
                return (null, notes);
            }

            var parameters = m.Parameters.Select(p => $"{(p.RefKind == RefKind.Out ? "out " : "")}{TypeName(p.Type)} {Escape(p.Name)}").ToList();
            if (!m.IsStatic && !ctor)
            {
                parameters.Insert(0, (byRef ? "ref " : "") + TypeName(SelfType(type)) + " @this");
            }
            var assigned = m.Parameters.Where(p => p.RefKind == RefKind.Out).Select(p => $"{Escape(p.Name)} = default!;");
            var text = (function ? "[global::CsVerify.Pure]\n" : "") +
                       $"public static {(m.IsAsync ? "async " : "")}{(ctor ? TypeName(SelfType(type)) : m.ReturnsVoid ? "void" : TypeName(m.ReturnType))} {(ctor ? "@new" : Escape(m.Name))}{Generics(m.TypeParameters).parameters}({string.Join(", ", parameters)}){Generics(m.TypeParameters).constraints}\n" +
                       "{\n" + string.Join("\n", guards.Concat(assigned).Concat(lines).Append("throw null!;")) + "\n}";
            if (Oblivious(m))
            {
                text = "#nullable disable\n" + text + "\n#nullable restore";
            }
            return (text, notes);
        }

        /// <summary>A function's one expression, where its users may know it (not an [Opaque] one's).</summary>
        private static ExpressionSyntax Definition(IMethodSymbol m, Contract c) =>
            SpecSymbols.IsOpaque(m) || Engine.IsOverridable(m) || Boogie.KernelTypes.AsksItsType(m, trusted: false) ? null : c.PureBody?.Syntax as ExpressionSyntax;

        /// <summary>
        /// Does a function's definition lead back to it? A stub's definition is put in the place of each call, which
        /// would have no end: the function is known by its postconditions then.
        /// </summary>
        private bool Recursive(IMethodSymbol m)
        {
            var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            var work = new Stack<IMethodSymbol>();
            work.Push(m);
            while (work.Count > 0)
            {
                var c = _engine.ContractOf(work.Pop());
                foreach (var name in c.HasSource ? c.Declaration.DescendantNodes().OfType<SimpleNameSyntax>() : Enumerable.Empty<SimpleNameSyntax>())
                {
                    var s = c.Model.GetSymbolInfo(name).Symbol;
                    var called = ((s as IPropertySymbol)?.GetMethod ?? s as IMethodSymbol) is { } x ? (x.ReducedFrom ?? x).OriginalDefinition : null;
                    if (SymbolEqualityComparer.Default.Equals(called, m))
                    {
                        return true;
                    }
                    if (called != null && Own(called) && seen.Add(called))
                    {
                        work.Push(called);
                    }
                }
            }
            return false;
        }

        /// <summary>A signature that a stub can't have, or a contract that is more than its clauses (permissions, locks): no stub.</summary>
        private void Shape(IMethodSymbol m, Contract c, bool function)
        {
            if (_refused.TryGetValue(m, out var why))
            {
                throw new Unsayable(why);
            }
            var type = m.ContainingType;
            if (type.ContainingType?.IsGenericType == true)
            {
                throw new Unsayable("its type is nested in a generic one");
            }
            if (m.MethodKind is MethodKind.UserDefinedOperator or MethodKind.Conversion)
            {
                throw new Unsayable("it is an operator");
            }
            if (SpecSymbols.IsOwned(type))
            {
                throw new Unsayable("its class is [Owned]");
            }
            if (m.IsAbstract && m.IsStatic)
            {
                throw new Unsayable("it is a static member of an interface");
            }
            if (m.RefKind != RefKind.None || m.Parameters.Any(p => p.RefKind is not (RefKind.None or RefKind.Out)))
            {
                throw new Unsayable("it passes by reference");
            }
            if (IsProof(m.ReturnType) || m.Parameters.Any(p => IsProof(p.Type)))
            {
                throw new Unsayable("it takes or returns a proof (a view, a ghost value)");
            }
            if (!Public(m.ReturnType) || m.Parameters.Any(p => !Public(p.Type)))
            {
                throw new Unsayable("its signature has a type a stub can't name");
            }
            if (SpecSymbols.HasAttribute(m, "AcquiresAttribute") || SpecSymbols.HasAttribute(m, "ReleasesAttribute"))
            {
                throw new Unsayable("it takes or releases a lock");
            }
            if (c.BodyLocal != null)
            {
                throw new Unsayable($"it names the local '{c.BodyLocal}'");
            }
            if (c.Declaration is { } body && body.DescendantNodes(n => n is not (AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax) || n == body).Any(n => n is YieldStatementSyntax))
            {
                throw new Unsayable("it is an iterator");
            }
        }

        /// <summary>Does the signature have a reference type written where nullable annotations are off?</summary>
        private static bool Oblivious(IMethodSymbol m) =>
            m.Parameters.Select(p => p.Type).Append(m.ReturnType).Any(t => t.IsReferenceType && t is not ITypeParameterSymbol && t.NullableAnnotation == NullableAnnotation.None);

        // ================================================================================= the text

        /// <summary>The source, and the line each stub or model function begins at.</summary>
        private (string source, List<(int line, ISymbol member)> lines) Render()
        {
            var text = new StringBuilder();
            var lines = new List<(int, ISymbol)>();
            int line = 0;
            void Add(string s, int indent = 0)
            {
                foreach (var l in s.Split('\n'))
                {
                    // (a stub's own body, within its braces)
                    if (l == "}" && indent > 0)
                    {
                        indent--;
                    }
                    text.Append(l.StartsWith("#") || l.Length == 0 ? l : new string(' ', indent * 4) + l).Append('\n');
                    line++;
                    if (l == "{")
                    {
                        indent++;
                    }
                }
            }
            Add("// <auto-generated>");
            Add($"// The contracts of {_library}, written by csverify from its specifications. They are trusted by what references them.");
            Add("// </auto-generated>");
            Add("#nullable enable");
            // (an async stub awaits nothing)
            Add("#pragma warning disable");
            Add($"[assembly: global::CsVerify.SpecAssembly({SymbolDisplay.FormatLiteral(_library, true)})]");
            Add($"namespace {_namespace}");
            Add("{");
            // (generic methods of a class that isn't, as a generic class has no extension methods)
            Add($"{Hidden}\npublic static class StateOf", 1);
            Add("    {", 0);
            foreach (var (field, name) in _models.OrderBy(x => x.Value, StringComparer.Ordinal))
            {
                lines.Add((line, field));
                var of = (field as IFieldSymbol)?.Type ?? ((IPropertySymbol)field).Type;
                var (generics, constraints) = Generics(field.ContainingType);
                Add($"[global::CsVerify.Model] public static {TypeName(of)} {name}{generics}(this {TypeName(SelfType(field.ContainingType))} @object){constraints} => throw null!;", 2);
            }
            Add("    }", 0);
            var types = _stubs.Keys.Select(m => m.ContainingType).Distinct<INamedTypeSymbol>(SymbolEqualityComparer.Default)
                .OrderBy(t => t.ToDisplayString(), StringComparer.Ordinal);
            foreach (var type in types)
            {
                var named = type.IsGenericType ? type.ConstructUnboundGenericType() : type;
                Add($"[global::CsVerify.ContractsFor(typeof({named.ToDisplayString(NotNullableFormat)}))]", 1);
                Add(Hidden, 1);
                if (SpecSymbols.HasAttribute(type, "MustDisposeAttribute"))
                {
                    Add("[global::CsVerify.MustDispose]", 1);
                }
                var (generics, constraints) = Generics(type);
                Add($"public static class {ClassOf(type)}{generics}{constraints}", 1);
                Add("    {", 0);
                foreach (var (m, stub) in _stubs.Where(x => SymbolEqualityComparer.Default.Equals(x.Key.ContainingType, type)).OrderBy(x => x.Key.ToDisplayString(), StringComparer.Ordinal))
                {
                    lines.Add((line, m));
                    Add(stub, 2);
                }
                Add("    }", 0);
            }
            Add("}");
            return (text.ToString(), lines);
        }

        /// <summary>A type's own type parameters, as its stub class declares them.</summary>
        private static (string parameters, string constraints) Generics(INamedTypeSymbol type) => Generics(type.TypeParameters);

        private static (string parameters, string constraints) Generics(System.Collections.Immutable.ImmutableArray<ITypeParameterSymbol> parameters)
        {
            if (parameters.Length == 0)
            {
                return ("", "");
            }
            var constraints = new StringBuilder();
            foreach (var t in parameters)
            {
                var all = new List<string>();
                if (t.HasUnmanagedTypeConstraint)
                {
                    all.Add("unmanaged");
                }
                else if (t.HasValueTypeConstraint)
                {
                    all.Add("struct");
                }
                else if (t.HasReferenceTypeConstraint)
                {
                    all.Add(t.ReferenceTypeConstraintNullableAnnotation == NullableAnnotation.Annotated ? "class?" : "class");
                }
                else if (t.HasNotNullConstraint)
                {
                    all.Add("notnull");
                }
                all.AddRange(t.ConstraintTypes.Select(TypeName));
                if (t.HasConstructorConstraint)
                {
                    all.Add("new()");
                }
                if (all.Count > 0)
                {
                    constraints.Append($" where {Escape(t.Name)} : {string.Join(", ", all)}");
                }
            }
            return ("<" + string.Join(", ", parameters.Select(t => Escape(t.Name))) + ">", constraints.ToString());
        }

        /// <summary>The name of a type's stub class.</summary>
        private static string ClassOf(INamedTypeSymbol type) => Identifier(type.OriginalDefinition.ToDisplayString(new SymbolDisplayFormat(typeQualificationStyle: SymbolDisplayTypeQualificationStyle.NameAndContainingTypesAndNamespaces))) +
                                                                (type.Arity > 0 ? "_" + type.Arity : "");

        private static ITypeSymbol SelfType(INamedTypeSymbol type) => type.OriginalDefinition.WithNullableAnnotation(NullableAnnotation.NotAnnotated);

        private static string Name(IMethodSymbol m) => m.ContainingType.Name + "." + (m.MethodKind == MethodKind.Constructor ? m.ContainingType.Name : m.AssociatedSymbol?.Name ?? m.Name);

        private static readonly SymbolDisplayFormat NotNullableFormat = SymbolDisplayFormat.FullyQualifiedFormat.WithMiscellaneousOptions(
            SymbolDisplayMiscellaneousOptions.EscapeKeywordIdentifiers | SymbolDisplayMiscellaneousOptions.UseSpecialTypes);

        private static readonly SymbolDisplayFormat Format = SymbolDisplayFormat.FullyQualifiedFormat.WithMiscellaneousOptions(
            SymbolDisplayMiscellaneousOptions.EscapeKeywordIdentifiers | SymbolDisplayMiscellaneousOptions.UseSpecialTypes | SymbolDisplayMiscellaneousOptions.IncludeNullableReferenceTypeModifier);

        private static string TypeName(ITypeSymbol t) => t.ToDisplayString(Format);

        /// <summary>Not offered by the IDE's completion: nobody writes its name.</summary>
        private const string Hidden = "[global::System.ComponentModel.EditorBrowsable(global::System.ComponentModel.EditorBrowsableState.Never)]";

        private static string Escape(string name) =>
            SyntaxFacts.GetKeywordKind(name) != SyntaxKind.None || SyntaxFacts.GetContextualKeywordKind(name) != SyntaxKind.None ? "@" + name : name;

        private static string Identifier(string name) => (name.Length > 0 && char.IsDigit(name[0]) ? "_" : "") + string.Concat(name.Select(ch => char.IsLetterOrDigit(ch) ? ch : '_'));
    }
}
