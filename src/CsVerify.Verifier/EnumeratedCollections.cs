using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using CsVerify.Verifier.Boogie;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.Operations;

namespace CsVerify.Verifier
{
    /// <summary>
    /// Which collections a sequence may read as it is enumerated, and which it can't: a program's own iterator or query
    /// reads what its body does; a private field whose collection never leaves its class (nor a sequence that reads
    /// it) is no sequence's that comes from elsewhere. What isn't known is any.
    /// </summary>
    internal sealed class EnumeratedCollections
    {
        private readonly Engine _engine;
        private readonly Dictionary<IFieldSymbol, bool> _kept = new Dictionary<IFieldSymbol, bool>(SymbolEqualityComparer.Default);
        private readonly Dictionary<IMethodSymbol, List<ITypeSymbol>> _changed = new Dictionary<IMethodSymbol, List<ITypeSymbol>>(SymbolEqualityComparer.Default);

        public EnumeratedCollections(Engine engine)
        {
            _engine = engine;
        }

        // ------------------------------------------------------------------ what a sequence reads

        /// <summary>The types of the collections that enumerating this value reads; null: any.</summary>
        public List<ITypeSymbol> ReadBy(IOperation sequence)
        {
            var types = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
            _steps = 0;
            return Reads(sequence, Scope.None, types) ? types.ToList() : null;
        }

        /// <summary>What a member's code is run with: its parameters' arguments and its receiver, each with the scope it is of.</summary>
        private sealed class Scope
        {
            public static readonly Scope None = new Scope();
            public readonly Dictionary<IParameterSymbol, (IOperation value, Scope of)> Given = new Dictionary<IParameterSymbol, (IOperation, Scope)>(SymbolEqualityComparer.Default);
            public (IOperation value, Scope of) This;
            /// <summary>The members being run, innermost first: one within itself isn't followed.</summary>
            public ISymbol Member;
            public Scope Within;

            public bool Runs(ISymbol member) => SymbolEqualityComparer.Default.Equals(Member, member) || Within?.Runs(member) == true;
        }

        /// <summary>How much has been followed for one sequence: past the limit, what it reads isn't known.</summary>
        private int _steps;
        private const int MostSteps = 20000;

        private bool Reads(IOperation value, Scope scope, HashSet<ITypeSymbol> types)
        {
            value = Unwrapped(value);
            // (a type parameter's value may be a sequence: what it is, is followed)
            bool any = value?.Type is ITypeParameterSymbol;
            if (value?.Type == null || value is ILiteralOperation || KernelTypes.IsArray(value.Type) || KernelTypes.IsString(value.Type) || !any && !IsEnumerable(value.Type))
            {
                return value != null;
            }
            if (KernelTypes.IsCollection(value.Type))
            {
                types.Add(value.Type);
                return !OfTypeParameter(value.Type);
            }
            switch (value)
            {
                // (as a read-only interface: new, and nobody changes it)
                case ICollectionExpressionOperation when value.Type.Name is "IEnumerable" or "IReadOnlyCollection" or "IReadOnlyList":
                    return true;
                case IInvocationOperation call when IsLinq(call.TargetMethod):
                    // (First, of sequences: an element, which is any)
                    return call.TargetMethod.OriginalDefinition.ReturnType is not ITypeParameterSymbol && call.Arguments.All(a => Unwrapped(a.Value) switch
                    {
                        IDelegateCreationOperation { Target: IAnonymousFunctionOperation fn } => Returned(fn.Body).All(r => Reads(r, scope, types)),
                        IDelegateCreationOperation => !IsEnumerable((a.Value.Type as INamedTypeSymbol)?.DelegateInvokeMethod?.ReturnType),
                        var v => v.Type?.TypeKind == TypeKind.Delegate ? !IsEnumerable((v.Type as INamedTypeSymbol)?.DelegateInvokeMethod?.ReturnType) : Reads(v, scope, types),
                    });
                // (an iterator's: whatever its body mentions)
                case IInvocationOperation { TargetMethod: { IsIterator: true } iterator } call:
                    return !iterator.IsGenericMethod && !iterator.ContainingType.IsGenericType && Entered(iterator, call.Arguments, call.Instance, scope) is { } body && MentionedReads(iterator, body, types);
                case IPropertyReferenceOperation { Property.GetMethod: { IsIterator: true } getter } p:
                    return !getter.ContainingType.IsGenericType && Entered(getter, p.Arguments, p.Instance, scope) is { } within && MentionedReads(getter, within, types);
                default:
                    return From(value, scope) is { } values && values.All(v => Reads(v.value, v.of, types));
            }
        }

        private bool MentionedReads(IMethodSymbol iterator, Scope scope, HashSet<ITypeSymbol> types) =>
            BodyOf(iterator.OriginalDefinition) is { Count: > 0 } body &&
            body.SelectMany(b => b.DescendantsAndSelf()).Where(o => o.Type != null && IsEnumerable(o.Type) && !(o is IConversionOperation) && !(o.Parent is IArgumentOperation { Parent: IInvocationOperation linq } && IsLinq(linq.TargetMethod)))
                .All(o => Reads(o, scope, types));

        private static bool OfTypeParameter(ITypeSymbol t) => t is ITypeParameterSymbol || t is INamedTypeSymbol n && n.TypeArguments.Any(OfTypeParameter) || t is IArrayTypeSymbol a && OfTypeParameter(a.ElementType);

        /// <summary>
        /// The expressions a value may be of, each a step nearer to where it was made: a local's or a parameter's, what it is
        /// given; a call's, what the member returns; an init-only property's, what each object it may be read of was made with.
        /// Null: not known. A null reference, and what throws, give none.
        /// </summary>
        private List<(IOperation value, Scope of)> From(IOperation value, Scope scope)
        {
            if (++_steps > MostSteps)
            {
                return null;
            }
            List<(IOperation, Scope)> Here(params IOperation[] of) => of.Select(o => (o, scope)).ToList();
            switch (value)
            {
                case ILiteralOperation or IDefaultValueOperation or IThrowOperation:
                    return Here();
                case IParameterReferenceOperation p:
                    return scope.Given.TryGetValue(p.Parameter.OriginalDefinition, out var given) && !Assigned(p.Parameter) ? new List<(IOperation, Scope)> { given } : null;
                case IInstanceReferenceOperation { ReferenceKind: InstanceReferenceKind.ContainingTypeInstance }:
                    return scope.This.value != null ? new List<(IOperation, Scope)> { scope.This } : null;
                case ILocalReferenceOperation l:
                    return GivenTo(l.Local)?.Select(o => (o, scope)).ToList();
                case IConditionalOperation c:
                    return Here(c.WhenTrue, c.WhenFalse);
                case ICoalesceOperation c:
                    return Here(c.Value, c.WhenNull);
                case ISwitchExpressionOperation s:
                    return Here(s.Arms.Select(a => a.Value).ToArray());
                case IInvocationOperation call when !IsLinq(call.TargetMethod) && !call.TargetMethod.IsAsync && !call.TargetMethod.IsIterator:
                    return Entered(call.TargetMethod, call.Arguments, call.Instance, scope) is { } body ? Results(call.TargetMethod, body) : null;
                case IPropertyReferenceOperation { Property: { GetMethod: { IsIterator: false } getter } property } p:
                    return IsAuto(property) ? MadeWith(p, scope)
                        : Entered(getter, p.Arguments, p.Instance, scope) is { } run ? Results(getter, run) : null;
                default:
                    return null;
            }
        }

        /// <summary>The scope a call of a member runs its code in; null where that code isn't known, or is running already.</summary>
        private Scope Entered(IMethodSymbol m, IEnumerable<IArgumentOperation> arguments, IOperation instance, Scope scope)
        {
            var member = (m.ReducedFrom ?? m).OriginalDefinition;
            if (Engine.IsOverridable(member) || member.MethodKind is not (MethodKind.Ordinary or MethodKind.PropertyGet) || scope.Runs(member))
            {
                return null;
            }
            var entered = new Scope { This = (instance, scope), Member = member, Within = scope };
            foreach (var a in arguments.Where(a => a.Parameter != null && a.Parameter.RefKind == RefKind.None))
            {
                entered.Given[a.Parameter.OriginalDefinition] = (a.Value, scope);
            }
            return entered;
        }

        private List<(IOperation, Scope)> Results(IMethodSymbol m, Scope scope) =>
            BodyOf((m.ReducedFrom ?? m).OriginalDefinition).SelectMany(Returned).ToList() is { Count: > 0 } returned ? returned.Select(r => (r, scope)).ToList() : null;

        /// <summary>A property that is its stored value: no accessor of it has code.</summary>
        private static bool IsAuto(IPropertySymbol p) =>
            !new[] { p.GetMethod, p.SetMethod }.Where(a => a != null).SelectMany(a => a.DeclaringSyntaxReferences).Select(r => r.GetSyntax())
                .Any(a => a is Microsoft.CodeAnalysis.CSharp.Syntax.ArrowExpressionClauseSyntax or Microsoft.CodeAnalysis.CSharp.Syntax.AccessorDeclarationSyntax { Body: not null } or Microsoft.CodeAnalysis.CSharp.Syntax.AccessorDeclarationSyntax { ExpressionBody: not null }) &&
            p.ContainingType.GetMembers().OfType<IFieldSymbol>().Any(f => SymbolEqualityComparer.Default.Equals(f.AssociatedSymbol?.OriginalDefinition, p.OriginalDefinition));

        /// <summary>
        /// An init-only property's values: of each object it may be read of, what its object initializer, its primary
        /// constructor's argument or the property's own initializer gives. An object of another type isn't read here.
        /// </summary>
        private List<(IOperation, Scope)> MadeWith(IPropertyReferenceOperation read, Scope scope)
        {
            var property = read.Property.OriginalDefinition;
            if (read.Instance == null || property.SetMethod is { IsInitOnly: false } || property.IsVirtual || property.IsOverride || property.IsAbstract ||
                SetByConstructor(property) || Made(read.Instance, scope) is not { } objects)
            {
                return null;
            }
            var values = new List<(IOperation, Scope)>();
            foreach (var (made, of) in objects)
            {
                var type = made.Type.OriginalDefinition;
                if (!SymbolEqualityComparer.Default.Equals(type, property.ContainingType))
                {
                    // (one of a class derived from it: its construction isn't read)
                    for (var up = made.Type.BaseType; up != null; up = up.BaseType)
                    {
                        if (SymbolEqualityComparer.Default.Equals(up.OriginalDefinition, property.ContainingType))
                        {
                            return null;
                        }
                    }
                    continue;
                }
                var set = made.Initializer?.Initializers.OfType<ISimpleAssignmentOperation>()
                    .FirstOrDefault(i => i.Target is IPropertyReferenceOperation t && SymbolEqualityComparer.Default.Equals(t.Property.OriginalDefinition, property));
                var syntax = property.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax();
                bool primary = made.Constructor?.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is Microsoft.CodeAnalysis.CSharp.Syntax.TypeDeclarationSyntax;
                if (set != null)
                {
                    values.Add((set.Value, of));
                }
                else if (!primary && made.Constructor?.IsImplicitlyDeclared != true || made.Constructor.Parameters.Length == 1 && made.Constructor.IsImplicitlyDeclared)
                {
                    return null;
                }
                else if (syntax is Microsoft.CodeAnalysis.CSharp.Syntax.ParameterSyntax)
                {
                    if (made.Arguments.FirstOrDefault(a => a.Parameter?.Name == property.Name) is not { } argument)
                    {
                        return null;
                    }
                    values.Add((argument.Value, of));
                }
                else if (syntax is Microsoft.CodeAnalysis.CSharp.Syntax.PropertyDeclarationSyntax declared)
                {
                    if (declared.Initializer != null)
                    {
                        var built = new Scope { Member = made.Constructor.OriginalDefinition, Within = of };
                        foreach (var a in made.Arguments.Where(a => a.Parameter != null))
                        {
                            built.Given[a.Parameter.OriginalDefinition] = (a.Value, of);
                        }
                        values.Add((_engine.ModelOf(declared.SyntaxTree).GetOperation(declared.Initializer.Value), built));
                    }
                }
                else
                {
                    return null;
                }
            }
            return values.Any(v => v.Item1 == null) ? null : values;
        }

        /// <summary>May code of the property's class assign it, but for an object's initializer?</summary>
        private static bool SetByConstructor(IPropertySymbol property) =>
            property.ContainingType.DeclaringSyntaxReferences.SelectMany(r => r.GetSyntax().DescendantNodes()).OfType<Microsoft.CodeAnalysis.CSharp.Syntax.AssignmentExpressionSyntax>()
                .Any(a => a.Parent is not Microsoft.CodeAnalysis.CSharp.Syntax.InitializerExpressionSyntax && a.Left.DescendantNodesAndSelf().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.IdentifierNameSyntax>().Any(i => i.Identifier.ValueText == property.Name));

        /// <summary>The object creations a value may be of; null: not known.</summary>
        private List<(IObjectCreationOperation made, Scope of)> Made(IOperation value, Scope scope)
        {
            var found = new List<(IObjectCreationOperation, Scope)>();
            var seen = new HashSet<(IOperation, Scope)>();
            var next = new Stack<(IOperation value, Scope of)>(new[] { (value, scope) });
            while (next.Count > 0)
            {
                var (v, of) = next.Pop();
                v = Unwrapped(v);
                if (!seen.Add((v, of)))
                {
                    continue;
                }
                if (v is IObjectCreationOperation made)
                {
                    found.Add((made, of));
                    continue;
                }
                if (From(v, of) is not { } from)
                {
                    return null;
                }
                foreach (var f in from)
                {
                    next.Push(f);
                }
            }
            return found;
        }

        private readonly Dictionary<ISymbol, List<IOperation>> _givenTo = new Dictionary<ISymbol, List<IOperation>>(SymbolEqualityComparer.Default);

        /// <summary>What a local is given anywhere: its initializer, assignments, the value a pattern names; null where something else gives it one.</summary>
        private List<IOperation> GivenTo(ILocalSymbol local)
        {
            if (_givenTo.TryGetValue(local, out var known))
            {
                return known;
            }
            return _givenTo[local] = local.IsRef || local.ContainingSymbol is not IMethodSymbol { MethodKind: MethodKind.Ordinary or MethodKind.PropertyGet or MethodKind.Constructor } m ? null : Find();

            List<IOperation> Find()
            {
                bool Is(ISymbol s) => SymbolEqualityComparer.Default.Equals(s, local);
                var given = new List<IOperation>();
                foreach (var op in BodyOf(m.OriginalDefinition).SelectMany(b => b.DescendantsAndSelf()))
                {
                    switch (op)
                    {
                        case IVariableDeclaratorOperation d when Is(d.Symbol):
                            if (d.Parent is not IVariableDeclarationOperation)
                            {
                                return null;
                            }
                            if ((d.Initializer ?? ((IVariableDeclarationOperation)d.Parent).Initializer) is { } first)
                            {
                                given.Add(first.Value);
                            }
                            break;
                        case ILocalReferenceOperation r when Is(r.Local) && Written(r):
                            if (r.Parent is not ISimpleAssignmentOperation { IsRef: false } set || set.Target != r)
                            {
                                return null;
                            }
                            given.Add(set.Value);
                            break;
                        case IDeclarationPatternOperation { DeclaredSymbol: { } named } when Is(named):
                        case IRecursivePatternOperation { DeclaredSymbol: { } part } when Is(part):
                            if (Matched((IPatternOperation)op) is not { } matched)
                            {
                                return null;
                            }
                            given.Add(matched);
                            break;
                        case IListPatternOperation { DeclaredSymbol: { } listed } when Is(listed):
                            return null;
                    }
                }
                return given.Count > 0 ? given : null;
            }
        }

        /// <summary>What a whole pattern is matched against; null for a part of one.</summary>
        private static IOperation Matched(IPatternOperation pattern)
        {
            IOperation at = pattern;
            while (at.Parent is INegatedPatternOperation or IBinaryPatternOperation)
            {
                at = at.Parent;
            }
            return at.Parent switch
            {
                IIsPatternOperation i => i.Value,
                ISwitchExpressionArmOperation { Parent: ISwitchExpressionOperation s } => s.Value,
                IPatternCaseClauseOperation { Parent: ISwitchCaseOperation { Parent: ISwitchOperation s } } => s.Value,
                _ => null,
            };
        }

        /// <summary>Is a variable written where it is named: assigned, passed by reference, its address taken, in a deconstruction?</summary>
        private static bool Written(IOperation named) =>
            named.Parent is IAssignmentOperation set && set.Target == named || named.Parent is IIncrementOrDecrementOperation or IAddressOfOperation or ITupleOperation or IDeclarationExpressionOperation ||
            named.Parent is IArgumentOperation { Parameter: { RefKind: not RefKind.None } } || named.Parent is IVariableInitializerOperation { Parent: IVariableDeclaratorOperation { Symbol.IsRef: true } };

        private bool Assigned(IParameterSymbol p) =>
            p.ContainingSymbol is not IMethodSymbol m || BodyOf(m.OriginalDefinition).SelectMany(b => b.DescendantsAndSelf()).OfType<IParameterReferenceOperation>()
                .Any(r => SymbolEqualityComparer.Default.Equals(r.Parameter, p.OriginalDefinition) && Written(r));

        private static IEnumerable<IOperation> Returned(IOperation body) =>
            Own(body).OfType<IReturnOperation>().Where(r => r.Kind == OperationKind.Return && r.ReturnedValue != null).Select(r => r.ReturnedValue);

        // ------------------------------------------------------------------ collections that never leave their class

        /// <summary>
        /// The fields of a class whose collection is made in it and only ever used in it, by the collection's own members, by
        /// LINQ that has read it when it returns, and by foreach: no other variable holds it, nor a sequence that reads it.
        /// </summary>
        public IEnumerable<IFieldSymbol> KeptFields(INamedTypeSymbol type) =>
            type.GetMembers().OfType<IFieldSymbol>().Where(f => !f.IsStatic && Kept(f));

        private bool Kept(IFieldSymbol field)
        {
            field = field.OriginalDefinition;
            if (_kept.TryGetValue(field, out bool known))
            {
                return known;
            }
            return _kept[field] = field.DeclaredAccessibility == Accessibility.Private && field.AssociatedSymbol == null && KernelTypes.IsCollection(field.Type) &&
                                  !field.ContainingType.IsRecord && field.ContainingType.TypeKind == TypeKind.Class && UsesOf(field).All(u => u);
        }

        private IEnumerable<bool> UsesOf(IFieldSymbol field)
        {
            foreach (var part in field.ContainingType.DeclaringSyntaxReferences.Select(r => r.GetSyntax()))
            {
                var model = _engine.ModelOf(part.SyntaxTree);
                foreach (var name in part.DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.SimpleNameSyntax>().Where(n => n.Identifier.ValueText == field.Name))
                {
                    if (!SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(name).Symbol?.OriginalDefinition, field) || SpecSymbols.EnclosingSpecCall(name, model) != null)
                    {
                        continue;
                    }
                    SyntaxNode at = name.Parent is Microsoft.CodeAnalysis.CSharp.Syntax.MemberAccessExpressionSyntax access && access.Name == name ? access : name;
                    yield return model.GetOperation(at) is IFieldReferenceOperation use && !InIterator(use, model) && StaysHere(use);
                }
                foreach (var declared in part.DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.VariableDeclaratorSyntax>()
                             .Where(d => d.Identifier.ValueText == field.Name && d.Initializer != null && SymbolEqualityComparer.Default.Equals(model.GetDeclaredSymbol(d), field)))
                {
                    yield return IsNew(model.GetOperation(declared.Initializer.Value));
                }
            }
        }

        private static bool InIterator(IOperation use, SemanticModel model) => model.GetEnclosingSymbol(use.Syntax.SpanStart) is IMethodSymbol { IsIterator: true };

        /// <summary>Does this value go nowhere, neither itself nor in a sequence that reads it?</summary>
        private static bool StaysHere(IOperation value)
        {
            var use = value.Parent;
            while (use is IParenthesizedOperation or IConversionOperation { OperatorMethod: null } or ITranslatedQueryOperation)
            {
                (value, use) = (use, use.Parent);
            }
            switch (use)
            {
                case IForEachLoopOperation loop:
                    return loop.Collection == value;
                // (another name for it: that one's uses)
                case IVariableInitializerOperation { Parent: IVariableDeclaratorOperation { Symbol: var local } }:
                {
                    var root = value;
                    while (root.Parent != null)
                    {
                        root = root.Parent;
                    }
                    return !local.IsRef && root.Descendants().OfType<ILocalReferenceOperation>().Where(l => SymbolEqualityComparer.Default.Equals(l.Local, local))
                        .All(l => SpecSymbols.EnclosingSpecCall(l.Syntax, l.SemanticModel) != null || StaysHere(l));
                }
                // (handed as an element, a List<IEnumerable<int>>'s Add: kept, where a sequence parameter is read)
                case IArgumentOperation { Parameter.OriginalDefinition.Type: ITypeParameterSymbol }:
                    return false;
                case IAssignmentOperation set:
                    return set.Target == value && IsNew(set.Value);
                case IBinaryOperation { OperatorMethod: null, Type.SpecialType: SpecialType.System_Boolean } or IIsPatternOperation { Pattern: IConstantPatternOperation or INegatedPatternOperation { Pattern: IConstantPatternOperation } }:
                    return true;
                case IPropertyReferenceOperation p:
                    return p.Instance == value && (!Reads(p.Type) || StaysHere(p));
                case IInvocationOperation call:
                    return call.Instance == value && KernelTypes.IsCollection(call.TargetMethod.ContainingType) && (!Reads(call.Type) || StaysHere(call));
                case IArgumentOperation { Parent: IInvocationOperation call }:
                    return IsLinq(call.TargetMethod) ? !Reads(call.Type) || StaysHere(call) : call.Instance != null && KernelTypes.IsCollection(call.TargetMethod.ContainingType) && !Reads(call.Type);
                case IArgumentOperation { Parent: IObjectCreationOperation copy }:
                    return KernelTypes.IsCollection(copy.Type);
                default:
                    return false;
            }
        }

        /// <summary>May an object of this type read the collection it was made of: anything enumerable but a new collection (ToList), an array, a string?</summary>
        private static bool Reads(ITypeSymbol t) => t != null && !KernelTypes.IsCollection(t) && !KernelTypes.IsArray(t) && !KernelTypes.IsString(t) && (IsEnumerable(t) || t.AllInterfaces.Any(i => i.SpecialType == SpecialType.System_Collections_IEnumerator || i.Name == "IEnumerator"));

        /// <summary>A collection made here: new, a collection expression, what ToList gives (not First, of lists: an element); or null.</summary>
        internal static bool IsNew(IOperation value)
        {
            value = Unwrapped(value);
            return value is IObjectCreationOperation or ICollectionExpressionOperation or IDefaultValueOperation or ILiteralOperation ||
                   value is IInvocationOperation call && IsLinq(call.TargetMethod) && KernelTypes.IsCollection(call.TargetMethod.OriginalDefinition.ReturnType);
        }

        // ------------------------------------------------------------------ what a call changes

        /// <summary>
        /// May calling this member change a collection of one of these types that isn't a kept field's, nor made in the call?
        /// </summary>
        public bool ChangesOthers(IMethodSymbol m, System.Func<ITypeSymbol, bool> mayBe)
        {
            var member = (m.ReducedFrom ?? m).OriginalDefinition;
            if (!_changed.TryGetValue(member, out var changed))
            {
                _changed[member] = changed = ChangedBy(member);
            }
            return changed == null || changed.Any(mayBe);
        }

        private List<ITypeSymbol> ChangedBy(IMethodSymbol m)
        {
            var types = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
            foreach (var run in _engine.Fields.Runs(m))
            {
                if (_engine.Fields.CallsOf(run).unknown || Engine.IsOverridable(run) || run.IsAsync)
                {
                    return null;
                }
                foreach (var op in BodyOf(run).SelectMany(b => b.DescendantsAndSelf()))
                {
                    var (instance, writes) = op switch
                    {
                        IInvocationOperation call when call.TargetMethod.DeclaringSyntaxReferences.Length == 0 && !SpecSymbols.IsSpecClass(call.TargetMethod.ContainingType) => (call.Instance, Writes(call)),
                        IPropertyReferenceOperation p when p.Instance != null && IsEnumerable(p.Instance.Type) =>
                            (p.Instance, p.Syntax is Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionSyntax e && Verifier.Writes.At(e, p.SemanticModel)),
                        _ => (null, false),
                    };
                    if (!writes)
                    {
                        continue;
                    }
                    if (instance?.Type == null)
                    {
                        return null;
                    }
                    if (!(instance is IInstanceReferenceOperation || Unwrapped(instance) is IFieldReferenceOperation { Field: var f } && Kept(f)))
                    {
                        types.Add(instance.Type);
                    }
                }
            }
            return types.ToList();
        }

        /// <summary>May a library's member change a collection it is of, or is handed: what its contract says; without one, unless LINQ's.</summary>
        private bool Writes(IInvocationOperation call) =>
            _engine.ContractOf(call.TargetMethod.OriginalDefinition) is { IsStub: true } stub ? stub.Modifies != null
                : !IsLinq(call.TargetMethod) && (IsEnumerable(call.Instance?.Type) || call.Arguments.Any(a => IsEnumerable(Unwrapped(a.Value)?.Type) && !KernelTypes.IsArray(Unwrapped(a.Value).Type)));

        // ------------------------------------------------------------------

        private List<IOperation> BodyOf(IMethodSymbol m)
        {
            var found = new List<IOperation>();
            void Outermost(SyntaxNode at, SemanticModel model)
            {
                if (model.GetOperation(at) is IOperation op)
                {
                    found.Add(op);
                    return;
                }
                foreach (var child in at.ChildNodes())
                {
                    Outermost(child, model);
                }
            }
            foreach (var part in m.DeclaringSyntaxReferences.Select(r => r.GetSyntax()))
            {
                // (a class for a constructor that isn't written: its initializers; a property's own arrow)
                Outermost(part, _engine.ModelOf(part.SyntaxTree));
            }
            return found;
        }

        private static IEnumerable<IOperation> Own(IOperation body) =>
            body.ChildOperations.Where(c => !(c is IAnonymousFunctionOperation or ILocalFunctionOperation)).SelectMany(Own).Prepend(body);

        private static IOperation Unwrapped(IOperation value)
        {
            while (true)
            {
                switch (value)
                {
                    case IConversionOperation { OperatorMethod: null } c: value = c.Operand; break;
                    case IParenthesizedOperation p: value = p.Operand; break;
                    case ITranslatedQueryOperation q: value = q.Operation; break;
                    default: return value;
                }
            }
        }

        private static bool IsLinq(IMethodSymbol m) => m.ContainingType is { Name: "Enumerable" } c && c.ContainingNamespace?.ToDisplayString() == "System.Linq";

        private static bool IsEnumerable(ITypeSymbol t) =>
            t != null && !KernelTypes.IsString(t) && (t.SpecialType == SpecialType.System_Collections_IEnumerable || t.AllInterfaces.Any(i => i.SpecialType == SpecialType.System_Collections_IEnumerable));
    }
}
