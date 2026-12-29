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
        private readonly Dictionary<IMethodSymbol, List<(ITypeSymbol type, IFieldSymbol own)>> _changed = new Dictionary<IMethodSymbol, List<(ITypeSymbol type, IFieldSymbol own)>>(SymbolEqualityComparer.Default);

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

        /// <summary>Is a sequence an array (or null), whichever of the expressions it may be of made it?</summary>
        public bool IsArray(IOperation sequence)
        {
            _steps = 0;
            return Arrays(sequence, Scope.None);
        }

        private bool Arrays(IOperation value, Scope scope)
        {
            value = Unwrapped(value);
            return value?.Type != null && (KernelTypes.IsArray(value.Type) || !KernelTypes.IsCollection(value.Type) && From(value, scope) is { } values && values.All(v => Arrays(v.value, v.of)));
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
                if (Finished(value, scope))
                {
                    return true;
                }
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

        /// <summary>
        /// A collection that a call, done by now, made and only filled before it handed it out as a read-only interface:
        /// whoever has it can't change it. (A cast back could: none where the program has one.)
        /// </summary>
        private bool Finished(IOperation value, Scope scope) => scope.Member is IMethodSymbol && AsReadOnly(value) && !CastBack(value.Type) && Built(value, scope, false);

        /// <summary>A new collection, that a local only fills or a call returns: nothing but this expression has it (or, returned, the call's).</summary>
        private bool Built(IOperation value, Scope scope, bool returned)
        {
            value = Unwrapped(value);
            if (++_steps > MostSteps || IsNew(value))
            {
                return _steps <= MostSteps;
            }
            if (value is IInvocationOperation { TargetMethod: { IsAsync: false, IsIterator: false } made } call && !IsLinq(made))
            {
                return Entered(made, call.Arguments, call.Instance, scope) is { } run && Results(made, run) is { } results && results.All(r => KernelTypes.IsCollection(Unwrapped(r.Item1)?.Type) && Built(r.Item1, run, true));
            }
            return value is ILocalReferenceOperation { Local: var local } && GivenTo(local) is { Count: > 0 } given && given.All(g => Unwrapped(g) is not ILocalReferenceOperation && Built(g, scope, false)) && BodyOf(((IMethodSymbol)local.ContainingSymbol).OriginalDefinition).SelectMany(b => b.DescendantsAndSelf())
                .OfType<ILocalReferenceOperation>().Where(r => SymbolEqualityComparer.Default.Equals(r.Local, local) && SpecSymbols.EnclosingSpecCall(r.Syntax, r.SemanticModel) == null)
                .All(r => !Within<IAnonymousFunctionOperation>(r) && !Within<ILocalFunctionOperation>(r) && (AsReadOnly(r) || returned && r.Parent is IReturnOperation || r.Parent switch
                {
                    IInvocationOperation call => call.Instance == r && KernelTypes.IsCollection(call.TargetMethod.ContainingType),
                    IPropertyReferenceOperation p => p.Instance == r,
                    IForEachLoopOperation loop => loop.Collection == r,
                    ISimpleAssignmentOperation set => set.Target == r,
                    IBinaryOperation { OperatorMethod: null, Type.SpecialType: SpecialType.System_Boolean } => true,
                    _ => false,
                }));
        }

        private static bool AsReadOnly(IOperation value)
        {
            var use = value.Parent;
            while (use is IParenthesizedOperation)
            {
                use = use.Parent;
            }
            return use is IConversionOperation { OperatorMethod: null, Type: INamedTypeSymbol { TypeKind: TypeKind.Interface, Name: "IEnumerable" or "IReadOnlyCollection" or "IReadOnlyList" or "IReadOnlySet" or "IReadOnlyDictionary" } };
        }

        private readonly Dictionary<ISymbol, List<IOperation>> _constants = new Dictionary<ISymbol, List<IOperation>>(SymbolEqualityComparer.Default);

        /// <summary>
        /// The constants a static member holds for good: set once, by its initializer, to a new array or collection
        /// expression of constants, as an IReadOnlyList or an IReadOnlyCollection, which the program casts to nothing
        /// that could change it. Else null.
        /// </summary>
        public List<IOperation> Constants(ISymbol member)
        {
            member = member.OriginalDefinition;
            if (!_constants.TryGetValue(member, out var known))
            {
                _constants[member] = known = Fixed(member);
            }
            return known;
        }

        // (what each fact costs a proof: a longer one is a table, not a named set)
        private const int MostConstants = 32;

        private List<IOperation> Fixed(ISymbol member)
        {
            if (!FieldEffects.IsStaticFixed(member) || member.DeclaringSyntaxReferences.Length != 1 ||
                (member is IFieldSymbol f ? f.Type : ((IPropertySymbol)member).Type) is not INamedTypeSymbol { TypeKind: TypeKind.Interface, Name: "IReadOnlyList" or "IReadOnlyCollection", TypeArguments: [var element] } ||
                !KernelTypes.IsIntegral(element) ||
                member.ContainingType.DeclaringSyntaxReferences.Any(r => KernelTypes.Written(member, r.GetSyntax())) || ChangeableAs(element))
            {
                return null;
            }
            var value = member.DeclaringSyntaxReferences[0].GetSyntax() switch
            {
                Microsoft.CodeAnalysis.CSharp.Syntax.VariableDeclaratorSyntax v => v.Initializer?.Value,
                Microsoft.CodeAnalysis.CSharp.Syntax.PropertyDeclarationSyntax p => p.Initializer?.Value,
                _ => null,
            };
            var elements = value == null ? null : KernelTypes.Compilation.ModelOf(value.SyntaxTree).GetOperation(value) switch
            {
                IArrayCreationOperation { Initializer: { } init, DimensionSizes.Length: 1 } => init.ElementValues.ToList(),
                ICollectionExpressionOperation c => c.Elements.ToList(),
                _ => null,
            };
            return elements is { Count: <= MostConstants } && elements.All(e => e.ConstantValue is { HasValue: true, Value: not null }) ? elements : null;
        }

        /// <summary>Does the program cast (or test, or match) something to a type through which an array or a list of these could be changed?</summary>
        private bool ChangeableAs(ITypeSymbol element) =>
            CastBack(KernelTypes.Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(element)) ||
            // (an array of enums is one of their integers, or of another enum's: any of integers)
            _castTo.Any(t => t.SpecialType == SpecialType.System_Array || t is IArrayTypeSymbol a && (a.ElementType is ITypeParameterSymbol || KernelTypes.IsIntegral(a.ElementType)));

        private List<ITypeSymbol> _castTo;

        /// <summary>Does the program cast (or test, or match) something to a type that lets it change a collection of this type?</summary>
        private bool CastBack(ITypeSymbol collection)
        {
            _castTo ??= _engine.UserTrees.SelectMany(t => CastsIn(t).Concat(DynamicIn(t))).Where(t => t != null).Distinct<ITypeSymbol>(SymbolEqualityComparer.Default)
                .SelectMany(t => t is ITypeParameterSymbol p ? GivenFor(p) ?? new List<ITypeSymbol> { p } : new List<ITypeSymbol> { t }).Distinct<ITypeSymbol>(SymbolEqualityComparer.Default).ToList();
            return _castTo.Any(t => t is ITypeParameterSymbol or IDynamicTypeSymbol || t is INamedTypeSymbol n &&
                (SymbolEqualityComparer.Default.Equals(n.OriginalDefinition, collection.OriginalDefinition) || n.TypeKind == TypeKind.Interface && Changing(n)) &&
                (OfTypeParameter(n) || OfTypeParameter(collection) || n.TypeArguments.AsEnumerable().SequenceEqual<ITypeSymbol>(((INamedTypeSymbol)collection).TypeArguments.Take(n.TypeArguments.Length), SymbolEqualityComparer.Default) || n.Name == "ICollection" || !n.IsGenericType));
        }

        /// <summary>
        /// The types a type parameter of the program's stands for, wherever its method or class is used; null: not known (its
        /// method is called through another, one it overrides or an interface's). One no code of the program uses stands for none.
        /// </summary>
        private List<ITypeSymbol> GivenFor(ITypeParameterSymbol parameter)
        {
            var found = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
            var seen = new HashSet<ITypeParameterSymbol>(SymbolEqualityComparer.Default);
            var next = new Stack<ITypeParameterSymbol>(new[] { parameter });
            while (next.Count > 0)
            {
                var p = next.Pop().OriginalDefinition as ITypeParameterSymbol;
                if (!seen.Add(p) || p.HasValueTypeConstraint || p.ConstraintTypes.Any(c => c.TypeKind == TypeKind.Class && c.SpecialType == SpecialType.None && !IsEnumerable(c)))
                {
                    continue;
                }
                ISymbol owner = p.ContainingSymbol;
                if (owner is IMethodSymbol m && (m.IsVirtual || m.IsAbstract || m.IsOverride || m.ExplicitInterfaceImplementations.Length > 0 ||
                                                 m.ContainingType.AllInterfaces.SelectMany(i => i.GetMembers(m.Name)).Any(i => SymbolEqualityComparer.Default.Equals(m.ContainingType.FindImplementationForInterfaceMember(i), m))))
                {
                    return null;
                }
                foreach (var tree in _engine.UserTrees)
                {
                    foreach (var name in tree.GetRoot().DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.SimpleNameSyntax>().Where(n => n.Identifier.ValueText == owner.Name))
                    {
                        var info = _engine.ModelOf(tree).GetSymbolInfo(name);
                        foreach (var symbol in info.Symbol != null ? new[] { info.Symbol } : info.CandidateSymbols.ToArray())
                        {
                            var of = symbol is IMethodSymbol { MethodKind: MethodKind.Constructor } made ? made.ContainingType : symbol;
                            if (!SymbolEqualityComparer.Default.Equals(((of as IMethodSymbol)?.ReducedFrom ?? of).OriginalDefinition, owner))
                            {
                                continue;
                            }
                            if (info.Symbol == null)
                            {
                                return null;
                            }
                            var given = of is IMethodSymbol { ReducedFrom: { } } reduced ? reduced.GetTypeInferredDuringReduction(reduced.ReducedFrom.TypeParameters[p.Ordinal]) ?? reduced.TypeArguments.ElementAtOrDefault(p.Ordinal - (reduced.ReducedFrom.TypeParameters.Length - reduced.TypeArguments.Length))
                                : of is IMethodSymbol called ? called.TypeArguments[p.Ordinal] : ((INamedTypeSymbol)of).TypeArguments[p.Ordinal];
                            if (given is null or IErrorTypeSymbol)
                            {
                                return null;
                            }
                            if (given is ITypeParameterSymbol outer)
                            {
                                next.Push(outer);
                            }
                            else
                            {
                                found.Add(given);
                            }
                        }
                    }
                }
            }
            return found.ToList();
        }

        /// <summary>
        /// What a dynamic value is used as: the types it is converted to; itself, where a member is called on it (but
        /// object's own), it is indexed, or handed to what is chosen as it runs.
        /// </summary>
        private IEnumerable<ITypeSymbol> DynamicIn(SyntaxTree tree)
        {
            var model = _engine.ModelOf(tree);
            var any = KernelTypes.Compilation.DynamicType;
            var next = new Stack<SyntaxNode>(new[] { tree.GetRoot() });
            while (next.Count > 0)
            {
                var node = next.Pop();
                if (model.GetOperation(node) is not { } body)
                {
                    foreach (var child in node.ChildNodes())
                    {
                        next.Push(child);
                    }
                    continue;
                }
                foreach (var op in body.DescendantsAndSelf())
                {
                    switch (op)
                    {
                        case IDynamicInvocationOperation { Arguments.Length: 0, Operation: IDynamicMemberReferenceOperation { MemberName: var called } } when KernelTypes.Compilation.ObjectType.GetMembers(called).Length > 0:
                            break;
                        case IDynamicInvocationOperation or IDynamicIndexerAccessOperation or IDynamicObjectCreationOperation:
                            yield return any;
                            break;
                        case IConversionOperation { Operand.Type.TypeKind: TypeKind.Dynamic } to when to.Type?.TypeKind != TypeKind.Dynamic:
                            yield return to.Type;
                            break;
                    }
                }
            }
        }

        private static bool Changing(INamedTypeSymbol t) => t.Name is "IList" or "ICollection" or "ISet" or "IDictionary" && t.ContainingNamespace?.ToDisplayString() is "System.Collections" or "System.Collections.Generic";

        private IEnumerable<ITypeSymbol> CastsIn(SyntaxTree tree)
        {
            var model = _engine.ModelOf(tree);
            // (a specification's isn't run)
            foreach (var node in tree.GetRoot().DescendantNodes(n => !(n is Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax call && IsSpecCall(call, model))))
            {
                switch (node)
                {
                    case Microsoft.CodeAnalysis.CSharp.Syntax.CastExpressionSyntax cast:
                        if (!KernelTypes.IsCollection(model.GetTypeInfo(cast.Expression).Type))
                        {
                            yield return Held(model.GetTypeInfo(cast.Type).Type, model.GetTypeInfo(cast.Expression).Type);
                        }
                        break;
                    case Microsoft.CodeAnalysis.CSharp.Syntax.BinaryExpressionSyntax test when test.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.AsExpression) || test.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.IsExpression):
                        yield return Held(model.GetTypeInfo(test.Right).Type, model.GetTypeInfo(test.Left).Type);
                        break;
                    case Microsoft.CodeAnalysis.CSharp.Syntax.PatternSyntax pattern:
                        yield return model.GetOperation(pattern) switch
                        {
                            IDeclarationPatternOperation d when !d.MatchesNull => Held(d.MatchedType, d.InputType),
                            ITypePatternOperation t => Held(t.MatchedType, t.InputType),
                            IRecursivePatternOperation r => Held(r.MatchedType, r.InputType),
                            _ => null,
                        };
                        break;
                    // (OfType, Cast, Unsafe.As)
                    case Microsoft.CodeAnalysis.CSharp.Syntax.GenericNameSyntax { Identifier.ValueText: "OfType" or "Cast" or "As" } named:
                        foreach (var t in named.TypeArgumentList.Arguments)
                        {
                            yield return Held(model.GetTypeInfo(t).Type, null);
                        }
                        break;
                    case Microsoft.CodeAnalysis.CSharp.Syntax.ForEachStatementSyntax loop when Microsoft.CodeAnalysis.CSharp.CSharpExtensions.GetForEachStatementInfo(model, loop) is { ElementConversion: { IsExplicit: true } } info:
                        yield return Held(model.GetTypeInfo(loop.Type).Type, info.ElementType);
                        break;
                }
            }
        }

        private static bool IsSpecCall(Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax call, SemanticModel model) =>
            model.GetSymbolInfo(call).Symbol is IMethodSymbol m && SpecSymbols.IsSpecClass(m.ContainingType);

        private HashSet<string> _tested;
        private const string ArrayOfAny = "[]";

        /// <summary>Does the program, its specifications too, test whether something is of this type?</summary>
        public bool IsTested(ITypeSymbol type)
        {
            _tested ??= _engine.UserTrees.SelectMany(t => t.GetRoot().DescendantNodes().Select(n => n switch
            {
                Microsoft.CodeAnalysis.CSharp.Syntax.BinaryExpressionSyntax b when b.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.IsExpression) => b.Right,
                Microsoft.CodeAnalysis.CSharp.Syntax.DeclarationPatternSyntax d => d.Type,
                Microsoft.CodeAnalysis.CSharp.Syntax.TypePatternSyntax p => p.Type,
                Microsoft.CodeAnalysis.CSharp.Syntax.RecursivePatternSyntax { Type: { } r } => r,
                _ => null,
            }).Where(n => n != null).Select(n => _engine.ModelOf(t).GetTypeInfo(n).Type)
                // (an array of a type parameter's: of whatever type it is given)
                .Select(x => x is IArrayTypeSymbol { ElementType: ITypeParameterSymbol } ? ArrayOfAny : x?.ToDisplayString(KernelTypes.Unannotated))).Where(n => n != null).ToHashSet();
            return _tested.Contains(type.ToDisplayString(KernelTypes.Unannotated)) || type is IArrayTypeSymbol && _tested.Contains(ArrayOfAny);
        }

        /// <summary>The type cast to, where what is cast may be a collection held as something else. (As dynamic, it is what it is used as.)</summary>
        private static ITypeSymbol Held(ITypeSymbol to, ITypeSymbol from) =>
            to is IDynamicTypeSymbol ? null : from == null || from.SpecialType == SpecialType.System_Object || from is ITypeParameterSymbol or IDynamicTypeSymbol || IsEnumerable(from) && !KernelTypes.IsString(from) ? to : null;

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
                    return Assigned(p.Parameter) ? null
                        : scope.Given.TryGetValue(p.Parameter.OriginalDefinition, out var given) ? new List<(IOperation, Scope)> { given }
                        : scope.Member == null || scope.Member is IParameterSymbol ? ByCallers(p.Parameter.OriginalDefinition, scope) : null;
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

        /// <summary>
        /// What a private method's callers give a parameter: every call is in its class. Null where the method is used other
        /// than by calling it, or is called from within what is followed already.
        /// </summary>
        private List<(IOperation, Scope)> ByCallers(IParameterSymbol parameter, Scope scope)
        {
            if (parameter.ContainingSymbol is not IMethodSymbol { MethodKind: MethodKind.Ordinary, DeclaredAccessibility: Accessibility.Private } method || method.IsPartialDefinition ||
                method.PartialImplementationPart != null || parameter.RefKind != RefKind.None || scope.Runs(parameter))
            {
                return null;
            }
            var calls = _callsOf.TryGetValue(method, out var known) ? known : _callsOf[method] = CallsOf(method);
            var callers = new Scope { Member = parameter, Within = scope };
            var given = calls?.Select(c => c.Arguments.FirstOrDefault(a => SymbolEqualityComparer.Default.Equals(a.Parameter?.OriginalDefinition, parameter))?.Value).ToList();
            return given == null || given.Count == 0 || given.Contains(null) ? null : given.Select(v => (v, callers)).ToList();
        }

        private readonly Dictionary<IMethodSymbol, List<IInvocationOperation>> _callsOf = new Dictionary<IMethodSymbol, List<IInvocationOperation>>(SymbolEqualityComparer.Default);

        /// <summary>Each call of a private method; null where it is named other than to call it.</summary>
        private List<IInvocationOperation> CallsOf(IMethodSymbol method)
        {
            var calls = new List<IInvocationOperation>();
            foreach (var part in method.ContainingType.DeclaringSyntaxReferences.Select(r => r.GetSyntax()))
            {
                var model = _engine.ModelOf(part.SyntaxTree);
                foreach (var name in part.DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.SimpleNameSyntax>().Where(n => n.Identifier.ValueText == method.Name))
                {
                    var symbols = model.GetSymbolInfo(name) is var info && info.Symbol != null ? new[] { info.Symbol } : info.CandidateSymbols.ToArray();
                    if (!symbols.OfType<IMethodSymbol>().Any(s => SymbolEqualityComparer.Default.Equals((s.ReducedFrom ?? s).OriginalDefinition, method)))
                    {
                        continue;
                    }
                    SyntaxNode called = name.Parent is Microsoft.CodeAnalysis.CSharp.Syntax.MemberAccessExpressionSyntax access && access.Name == name ? access : name;
                    if (called.Parent is not Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax invocation || invocation.Expression != called || model.GetOperation(invocation) is not IInvocationOperation call)
                    {
                        return null;
                    }
                    calls.Add(call);
                }
            }
            return calls;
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
            // (a lambda's, or a local function's: its code is in the member's)
            var within = local.ContainingSymbol;
            while (within is IMethodSymbol { MethodKind: MethodKind.AnonymousFunction or MethodKind.LocalFunction })
            {
                within = within.ContainingSymbol;
            }
            return _givenTo[local] = local.IsRef || within is not IMethodSymbol { MethodKind: MethodKind.Ordinary or MethodKind.PropertyGet or MethodKind.Constructor } m ? null : Find();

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

        /// <summary>
        /// The fields whose collection no sequence from elsewhere reads, in a loop of this method: the kept ones, and in a
        /// constructor that hands its object to nothing, those it makes. Not one a sequence of the method's own may be, or read.
        /// </summary>
        public IEnumerable<IFieldSymbol> OwnFields(IMethodSymbol method)
        {
            var type = method.ContainingType;
            var made = method.MethodKind == MethodKind.Constructor ? MadeIn(method.OriginalDefinition) : new HashSet<IFieldSymbol>(SymbolEqualityComparer.Default);
            return type.GetMembers().OfType<IFieldSymbol>().Where(f => !f.IsStatic && (Kept(f) || made.Contains(f.OriginalDefinition)) && !NamedAgain(f.OriginalDefinition, method.OriginalDefinition));
        }

        /// <summary>Does a local that is a sequence hold the field's collection, or read it?</summary>
        private bool NamedAgain(IFieldSymbol field, IMethodSymbol method)
        {
            var locals = BodyOf(method).SelectMany(b => b.DescendantsAndSelf()).OfType<IVariableDeclaratorOperation>().ToList();
            var names = new HashSet<ISymbol>(SymbolEqualityComparer.Default) { field };
            bool more = true;
            while (more)
            {
                more = false;
                foreach (var l in locals.Where(l => !names.Contains(l.Symbol) && (l.Initializer ?? (l.Parent as IVariableDeclarationOperation)?.Initializer) is { } made &&
                                                    made.Descendants().Any(o => o is IFieldReferenceOperation f && names.Contains(f.Field.OriginalDefinition) || o is ILocalReferenceOperation other && names.Contains(other.Local))))
                {
                    if (Reads(l.Symbol.Type))
                    {
                        return true;
                    }
                    more = names.Add(l.Symbol) || more;
                }
            }
            return false;
        }

        private readonly Dictionary<IMethodSymbol, HashSet<IFieldSymbol>> _madeIn = new Dictionary<IMethodSymbol, HashSet<IFieldSymbol>>(SymbolEqualityComparer.Default);

        /// <summary>
        /// The fields a constructor gives new collections that nothing else reaches while it runs: it, and the members of its
        /// object it calls, hand neither the object nor the collection to anything. None where they may.
        /// </summary>
        private HashSet<IFieldSymbol> MadeIn(IMethodSymbol constructor)
        {
            if (_madeIn.TryGetValue(constructor, out var known))
            {
                return known;
            }
            var type = constructor.ContainingType;
            var made = _madeIn[constructor] = new HashSet<IFieldSymbol>(SymbolEqualityComparer.Default);
            if (type.TypeKind != TypeKind.Class || type.BaseType?.SpecialType != SpecialType.System_Object ||
                constructor.DeclaringSyntaxReferences.Any(r => r.GetSyntax() is not Microsoft.CodeAnalysis.CSharp.Syntax.ConstructorDeclarationSyntax { Initializer: null }))
            {
                return made;
            }
            var bodies = new List<IOperation>();
            var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            var next = new Stack<IMethodSymbol>(new[] { constructor });
            while (next.Count > 0)
            {
                var member = next.Pop();
                if (!seen.Add(member))
                {
                    continue;
                }
                if (member.DeclaringSyntaxReferences.Length == 0 || member.IsAsync || member.IsIterator || Engine.IsOverridable(member))
                {
                    return made;
                }
                var body = BodyOf(member);
                bodies.AddRange(body);
                foreach (var self in body.SelectMany(b => b.DescendantsAndSelf()).OfType<IInstanceReferenceOperation>()
                             .Where(o => o.ReferenceKind == InstanceReferenceKind.ContainingTypeInstance && SpecSymbols.EnclosingSpecCall(o.Syntax, o.SemanticModel) == null))
                {
                    if (Within<IAnonymousFunctionOperation>(self) || Within<ILocalFunctionOperation>(self))
                    {
                        return made;
                    }
                    switch (self.Parent)
                    {
                        case IFieldReferenceOperation:
                            break;
                        case IPropertyReferenceOperation { Property.OriginalDefinition: var p }:
                            if (!IsAuto(p))
                            {
                                new[] { p.GetMethod, p.SetMethod }.Where(a => a != null).ToList().ForEach(next.Push);
                            }
                            break;
                        // (object's own constructor)
                        case IInvocationOperation { TargetMethod: { MethodKind: MethodKind.Constructor, ContainingType.SpecialType: SpecialType.System_Object } }:
                            break;
                        case IInvocationOperation call when call.Instance == self:
                            next.Push(call.TargetMethod.OriginalDefinition);
                            break;
                        default:
                            return made;
                    }
                }
            }
            var uses = bodies.SelectMany(b => b.DescendantsAndSelf()).OfType<IFieldReferenceOperation>().Where(f => SpecSymbols.EnclosingSpecCall(f.Syntax, f.SemanticModel) == null)
                .ToLookup(f => f.Field.OriginalDefinition, SymbolEqualityComparer.Default);
            made.UnionWith(type.GetMembers().OfType<IFieldSymbol>().Where(f => !f.IsStatic && f.AssociatedSymbol == null && KernelTypes.IsCollection(f.Type) && uses[f].All(StaysHere) &&
                f.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).OfType<Microsoft.CodeAnalysis.CSharp.Syntax.VariableDeclaratorSyntax>()
                    .All(d => d.Initializer == null || IsNew(_engine.ModelOf(d.SyntaxTree).GetOperation(d.Initializer.Value)))));
            return made;
        }

        private static bool Within<T>(IOperation at) where T : IOperation
        {
            for (var up = at.Parent; up != null; up = up.Parent)
            {
                if (up is T)
                {
                    return true;
                }
            }
            return false;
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

        /// <summary>A list or an array LINQ makes of a sequence: ToList, ToArray.</summary>
        internal static bool IsCopy(IOperation value) =>
            Unwrapped(value) is IInvocationOperation { TargetMethod: { } made } && IsLinq(made) &&
            (KernelTypes.IsCollection(made.OriginalDefinition.ReturnType) || KernelTypes.IsArray(made.OriginalDefinition.ReturnType));

        // ------------------------------------------------------------------ what a call changes

        /// <summary>
        /// May calling this member change a collection of one of these types that isn't a kept field's, nor made in the call?
        /// Called on the object a constructor (from) makes, nor a field's that it made.
        /// </summary>
        public bool ChangesOthers(IMethodSymbol m, System.Func<ITypeSymbol, bool> mayBe, IMethodSymbol from = null)
        {
            var member = (m.ReducedFrom ?? m).OriginalDefinition;
            if (!_changed.TryGetValue(member, out var changed))
            {
                _changed[member] = changed = ChangedBy(member);
            }
            var made = from == null ? null : OwnFields(from).Select(f => f.OriginalDefinition).ToHashSet<ISymbol>(SymbolEqualityComparer.Default);
            return changed == null || changed.Any(c => !(c.own != null && made?.Contains(c.own) == true) && mayBe(c.type));
        }

        /// <summary>The types of the collections a call may change; of one that is a field's of the object it is called on, the field.</summary>
        private List<(ITypeSymbol type, IFieldSymbol own)> ChangedBy(IMethodSymbol m)
        {
            var types = new List<(ITypeSymbol type, IFieldSymbol own)>();
            // (does what it runs call another object of its class? that one's fields are others)
            bool another = _engine.Fields.Runs(m).SelectMany(BodyOf).SelectMany(b => b.DescendantsAndSelf()).Any(op => op switch
            {
                IObjectCreationOperation made => SymbolEqualityComparer.Default.Equals(made.Type?.OriginalDefinition, m.ContainingType),
                IMemberReferenceOperation { Instance: { } on, Member: { } member } => on is not IInstanceReferenceOperation && SymbolEqualityComparer.Default.Equals(member.ContainingType?.OriginalDefinition, m.ContainingType),
                IInvocationOperation { Instance: { } on } call => on is not IInstanceReferenceOperation && SymbolEqualityComparer.Default.Equals(call.TargetMethod.ContainingType?.OriginalDefinition, m.ContainingType),
                _ => false,
            });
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
                        types.Add((instance.Type, !another && Unwrapped(instance) is IFieldReferenceOperation { Instance: IInstanceReferenceOperation, Field: var mine } &&
                                                  SymbolEqualityComparer.Default.Equals(mine.OriginalDefinition.ContainingType, m.ContainingType) ? mine.OriginalDefinition : null));
                    }
                }
            }
            return types;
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
