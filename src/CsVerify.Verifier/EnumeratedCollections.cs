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
            return Reads(sequence, new Dictionary<IParameterSymbol, IOperation>(SymbolEqualityComparer.Default), new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default), types) ? types.ToList() : null;
        }

        private bool Reads(IOperation value, Dictionary<IParameterSymbol, IOperation> given, HashSet<IMethodSymbol> within, HashSet<ITypeSymbol> types)
        {
            value = Unwrapped(value);
            if (value?.Type == null || value is ILiteralOperation || KernelTypes.IsArray(value.Type) || KernelTypes.IsString(value.Type) || !IsEnumerable(value.Type))
            {
                return value != null;
            }
            if (KernelTypes.IsCollection(value.Type))
            {
                types.Add(value.Type);
                return true;
            }
            switch (value)
            {
                case IParameterReferenceOperation p when given.TryGetValue(p.Parameter, out var argument):
                    return Reads(argument, new Dictionary<IParameterSymbol, IOperation>(SymbolEqualityComparer.Default), within, types);
                case IConditionalOperation c:
                    return Reads(c.WhenTrue, given, within, types) && Reads(c.WhenFalse, given, within, types);
                case ICoalesceOperation c:
                    return Reads(c.Value, given, within, types) && Reads(c.WhenNull, given, within, types);
                case IInvocationOperation call when IsLinq(call.TargetMethod):
                    return call.Arguments.All(a => Unwrapped(a.Value) switch
                    {
                        IDelegateCreationOperation { Target: IAnonymousFunctionOperation fn } => Returned(fn.Body).All(r => Reads(r, given, within, types)),
                        IDelegateCreationOperation => !IsEnumerable((a.Value.Type as INamedTypeSymbol)?.DelegateInvokeMethod?.ReturnType),
                        var v => v.Type?.TypeKind == TypeKind.Delegate ? !IsEnumerable((v.Type as INamedTypeSymbol)?.DelegateInvokeMethod?.ReturnType) : Reads(v, given, within, types),
                    });
                case IInvocationOperation call:
                    return OfMember(call.TargetMethod, call.Arguments.Where(a => a.Parameter != null).ToDictionary<IArgumentOperation, IParameterSymbol, IOperation>(a => a.Parameter.OriginalDefinition, a => a.Value, SymbolEqualityComparer.Default), given, within, types);
                case IPropertyReferenceOperation { Property.GetMethod: { } getter, Arguments.Length: 0 }:
                    return OfMember(getter, new Dictionary<IParameterSymbol, IOperation>(SymbolEqualityComparer.Default), given, within, types);
                default:
                    return false;
            }
        }

        /// <summary>What a member of the program gives: an iterator, whatever its body mentions; another, what it returns.</summary>
        private bool OfMember(IMethodSymbol m, Dictionary<IParameterSymbol, IOperation> arguments, Dictionary<IParameterSymbol, IOperation> outer, HashSet<IMethodSymbol> within, HashSet<ITypeSymbol> types)
        {
            var member = (m.ReducedFrom ?? m).OriginalDefinition;
            if (Engine.IsOverridable(member) || member.IsGenericMethod || member.ContainingType.IsGenericType || !within.Add(member))
            {
                return false;
            }
            // (an argument that is the caller's own parameter: what that was given)
            foreach (var (p, a) in arguments.ToList())
            {
                if (Unwrapped(a) is IParameterReferenceOperation passed && outer.TryGetValue(passed.Parameter, out var from))
                {
                    arguments[p] = from;
                }
            }
            var body = BodyOf(member);
            bool known = body.Count > 0 && (member.IsIterator
                ? body.SelectMany(b => b.DescendantsAndSelf()).Where(o => o.Type != null && IsEnumerable(o.Type) && !(o is IConversionOperation) && !(o.Parent is IArgumentOperation { Parent: IInvocationOperation linq } && IsLinq(linq.TargetMethod)))
                      .All(o => Reads(o, arguments, within, types))
                : body.SelectMany(Returned).ToList() is { Count: > 0 } returned && returned.All(r => Reads(r, arguments, within, types)));
            within.Remove(member);
            return known;
        }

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
