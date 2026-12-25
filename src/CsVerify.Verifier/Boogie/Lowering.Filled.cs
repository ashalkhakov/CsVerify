using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Arrays of a type that isn't nullable. new string[n] is all nulls whatever its type says, so an array's elements
    /// are known by themselves, and one read may be null. A sequence's or a list's aren't: each is taken to be what its
    /// type says. So where an array's elements become a sequence's (it is converted to one, or a query of it gives a
    /// collection), every one of them is proved not null (CSV1014), as at the commit point of Fähndrich and Leino's
    /// arrays of non-null types (OOPSLA 2003); and they stay so, as each store in an array is checked.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>The expressions being lowered that were looked at already (Expr comes back to each).</summary>
        private readonly HashSet<SyntaxNode> _filling = new HashSet<SyntaxNode>();

        /// <summary>The element type an expression's elements must be of here, where they may yet be null: an array that becomes a sequence, a query over one that gives a collection.</summary>
        private ITypeSymbol BecomesSequence(IOperation e)
        {
            if (e.Type == null || InSpec(e.Syntax) || _p.Ghost)
            {
                return null;
            }
            if (e.Type is IArrayTypeSymbol)
            {
                return e.Syntax is ExpressionSyntax && MayHoldNull(e) && TakenAs(e.Syntax) is ITypeSymbol element && MathTypes.SaysHeld(element) ? element : null;
            }
            // (not First of a sequence of lists, which gives one of them)
            return e is IInvocationOperation call && IsEnumerableCall(call.TargetMethod) && call.TargetMethod.OriginalDefinition.ReturnType is not ITypeParameterSymbol && (IsCollection(e.Type) || IsCollectionInterface(e.Type)) && MayHoldNull(e) &&
                   ((INamedTypeSymbol)e.Type).TypeArguments.Any(MathTypes.SaysHeld)
                ? ((INamedTypeSymbol)e.Type).TypeArguments.Last() : null;
        }

        /// <summary>The element type of the sequence or collection an array is converted to where it is written; null where it isn't, or where LINQ reads it (what it gives is looked at instead).</summary>
        private ITypeSymbol TakenAs(SyntaxNode at)
        {
            var info = TypeAt(at);
            if (at.Parent is SpreadElementSyntax { Parent: CollectionExpressionSyntax made })
            {
                return TypeAt(made).ConvertedType is INamedTypeSymbol { TypeArguments: { Length: 1 } of } ? of[0] : null;
            }
            // (LINQ's, as an argument or as what an extension is called on)
            var call = at.Parent is ArgumentSyntax { Parent.Parent: InvocationExpressionSyntax given } ? given
                : at.Parent is MemberAccessExpressionSyntax { Parent: InvocationExpressionSyntax on } access && access.Expression == at ? on : null;
            if (call != null && SymbolAt(call).Symbol is IMethodSymbol m && (IsEnumerableCall(m) || IsQueryableMethod(m)))
            {
                return null;
            }
            return info.ConvertedType is INamedTypeSymbol to && !IsSpan(to) ? ElementsOf(to) : null;
        }

        private static ITypeSymbol ElementsOf(INamedTypeSymbol t) =>
            t.AllInterfaces.Prepend(t).FirstOrDefault(i => i.OriginalDefinition.SpecialType == SpecialType.System_Collections_Generic_IEnumerable_T)?.TypeArguments[0];

        /// <summary>
        /// May an expression's elements be null though their type says not: an array's, or a query's that passes on an
        /// array's? (A selector's may, of such a source: x => x gives its elements.)
        /// </summary>
        private bool MayHoldNull(IOperation e)
        {
            e = Unconverted(e);
            switch (e)
            {
                case null: return false;
                // (one written out: each element is checked as it is stored, and no other code has the array)
                case IArrayCreationOperation { Initializer: not null, IsImplicit: false, Type: IArrayTypeSymbol { Rank: 1 } }: return false;
                case IArrayCreationOperation { DimensionSizes: { Length: 1 } sizes, Initializer: null } when sizes[0].ConstantValue is { HasValue: true, Value: 0 }: return false;
                case IInvocationOperation { TargetMethod: { Name: "Empty", IsStatic: true, Parameters.Length: 0 } }: return false;
            }
            // (an array a library makes of a collection's elements, which are what their type says; or whose type says so itself, Split's)
            if (e.Type is IArrayTypeSymbol && e is IInvocationOperation { TargetMethod: { DeclaringSyntaxReferences.Length: 0 } made } from)
            {
                if (made.Name == "ToArray" && (made.IsStatic || made.IsExtensionMethod))
                {
                    return from.Arguments.Any(a => MayHoldNull(a.Value));
                }
                if (made.Name == "ToArray" && IsCollection(from.Instance?.Type) || made.OriginalDefinition.ReturnType is IArrayTypeSymbol { ElementType: not ITypeParameterSymbol })
                {
                    return false;
                }
            }
            if (e.Type is IArrayTypeSymbol array)
            {
                return MathTypes.SaysHeld(array.ElementType);
            }
            return e switch
            {
                IInvocationOperation { TargetMethod: { Name: not "OfType" } m } q when IsEnumerableCall(m) => q.Arguments.Any(a => MayHoldNull(a.Value)),
                ILocalReferenceOperation l when _lazyQueries.TryGetValue(l.Local, out var kept) => MayHoldNull(kept),
                IConditionalOperation c => MayHoldNull(c.WhenTrue) || MayHoldNull(c.WhenFalse),
                ICoalesceOperation c => MayHoldNull(c.Value) || MayHoldNull(c.WhenNull),
                _ => false,
            };
        }

        /// <summary>An array a library's member makes of elements that aren't null (MayHoldNull says which): ToArray's.</summary>
        private bool GivesFilled(IOperation e) =>
            e is IInvocationOperation { TargetMethod: { Name: "ToArray", DeclaringSyntaxReferences.Length: 0 }, Type: IArrayTypeSymbol made } && !_p.Ghost && !InSpec(e.Syntax) && IsArray(made) &&
            MathTypes.SaysHeld(made.ElementType) && !MayHoldNull(e);

        private KExpr HeldBy(KExpr array, IArrayTypeSymbol type, SyntaxNode at)
        {
            var i = Atom();
            ShapeFact(Over(KLit.Zero, Length(array), i, KernelTerms.Of(MathTypes.Held(MathTerms.Math(FromItem(Sel(Elements(type), array, i), type.ElementType)), type.ElementType))), at);
            return array;
        }

        /// <summary>Each element of an array, or of the list a query made, is proved to be what the element type says; one that can't be read is reported.</summary>
        private KExpr Filled(IOperation e, KExpr value, ITypeSymbol element)
        {
            var held = e.Type is IArrayTypeSymbol array ? array.ElementType : ((INamedTypeSymbol)e.Type).TypeArguments.Last();
            var message = $"'{e.Syntax}' might hold null, where it becomes a sequence of {element.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)}, which is not nullable";
            var i = Atom();
            LSeq all = IsArray(e.Type) ? new LSeq { Length = Length(value), Elem = KAbs.Of(i, FromItem(Sel(Elements(e.Type), value, i), held)), Type = held }
                : IsList(e.Type) ? new LSeq { Length = Sel(SizeMap, value), Elem = KAbs.Of(i, FromItem(Sel(ModelOf("Items", (INamedTypeSymbol)e.Type).Name, value, i), held)), Type = held } : null;
            // (a set of references: null is no member)
            if (CollectionKind(e.Type) == "HashSet" && TypeOf(held) == "Ref" && NotNullable(held))
            {
                Emit(KCheck.Of(Not(Sel(ModelOf("Members", (INamedTypeSymbol)e.Type).Name, value, Key(KLit.Null, held))), "CSV1014", e.Syntax, message));
                return value;
            }
            // (a dictionary a query makes, whose contents aren't modeled: what it is given for each element, read once more
            // where no code of the program's runs for it; a key that is null throws)
            if (CollectionKind(e.Type) == "Dictionary" && Unconverted(e) is IInvocationOperation { TargetMethod.Name: "ToDictionary" } made && IsEnumerableCall(made.TargetMethod) &&
                made.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList() is { Count: 2 or 3 } args && LambdaArg(made, args.Count - 1) is { p2: null } given)
            {
                if (!MathTypes.SaysHeld(held))
                {
                    return value;
                }
                if (!args[0].Value.DescendantsAndSelf().Any(o => o is IInvocationOperation { TargetMethod.DeclaringSyntaxReferences.Length: > 0 }))
                {
                    var from = Sequence(args[0].Value);
                    all = args.Count == 2 ? from : new LSeq { Length = from.Length, Elem = KAbs.Of(i, Apply(given, from.Elem.At(i), i)), Type = held };
                }
            }
            NoneNull(all, e.Syntax, message, all == null || CollectionKind(e.Type) == "Dictionary" ? null : value);
            return value;
        }

        /// <summary>
        /// System.Array's own members write an array whatever its elements' type: Clear puts null in it, Copy and CopyTo
        /// what another array holds, SetValue any object. In one whose type isn't nullable, none may be null.
        /// </summary>
        private void WrittenAsAny(IInvocationOperation call)
        {
            var m = call.TargetMethod;
            if (m.ContainingType?.SpecialType != SpecialType.System_Array || m.Name is not ("Clear" or "Copy" or "ConstrainedCopy" or "CopyTo" or "SetValue"))
            {
                return;
            }
            var arrays = (call.Instance == null ? Enumerable.Empty<IOperation>() : new[] { call.Instance }).Concat(call.Arguments.OrderBy(a => a.Parameter.Ordinal).Where(a => a.Parameter.Type.SpecialType == SpecialType.System_Array).Select(a => a.Value))
                .Select(Unconverted).ToList();
            var written = arrays.LastOrDefault()?.Type is IArrayTypeSymbol to ? to.ElementType : null;
            if (written == null || !MathTypes.SaysHeld(written))
            {
                return;
            }
            var message = $"'{call.Syntax}' might store null in an array of {written.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)}, which is not nullable";
            if (arrays.Count == 2 && IsArray(arrays[0].Type) && ((IArrayTypeSymbol)arrays[0].Type).ElementType is var from && MathTypes.SaysHeld(from))
            {
                var given = Hoisted(Expr(arrays[0]), arrays[0].Type);
                var i = Atom();
                NoneNull(new LSeq { Length = Length(given), Elem = KAbs.Of(i, FromItem(Sel(Elements(arrays[0].Type), given, i), from)), Type = from }, call.Syntax, message, given);
                return;
            }
            NoneNull(null, call.Syntax, message);
        }

        /// <summary>
        /// A params array of this program's method: none of its elements is null where their type says so, as each call
        /// checks of what it gives. (Any other array may be new string[n], and code that reads it says what it needs of it.)
        /// </summary>
        internal static ITypeSymbol FilledParameter(IParameterSymbol x) =>
            x is { IsParams: true, Type: IArrayTypeSymbol { Rank: 1 } array, ContainingSymbol: IMethodSymbol { MethodKind: not (MethodKind.AnonymousFunction or MethodKind.LocalFunction), OriginalDefinition: { DeclaringSyntaxReferences.Length: > 0, OverriddenMethod: null } m } } &&
            IsArray(array) && MathTypes.SaysHeld(array.ElementType) && (m.IsStatic || !m.ContainingType.AllInterfaces.SelectMany(i => i.GetMembers(m.Name)).Any(i => SymbolEqualityComparer.Default.Equals(m.ContainingType.FindImplementationForInterfaceMember(i), m))) && m.ExplicitInterfaceImplementations.Length == 0 ? array.ElementType : null;

        private void FilledArgument(KExpr array, IParameterSymbol x, SyntaxNode at)
        {
            if (FilledParameter(x.OriginalDefinition) == null || FilledParameter(x) is not ITypeSymbol held)
            {
                return;
            }
            array = Hoisted(array, x.Type);
            var i = Atom();
            NoneNull(new LSeq { Length = Length(array), Elem = KAbs.Of(i, FromItem(Sel(Elements(x.Type), array, i), held)), Type = held }, at,
                $"'{at}' might hold null, but the elements of parameter '{x.Name}' of '{x.ContainingSymbol.Name}' are not nullable", array);
        }

        /// <summary>A value put in a sequence: what the elements' type says.</summary>
        private void PutIn(KExpr x, ITypeSymbol element, SyntaxNode at, string by)
        {
            if (MathTypes.SaysHeld(element))
            {
                Emit(KCheck.Of(Held(x, element), "CSV1014", at, $"'{at}' might be null, but {by} gives a sequence of {element.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)}, which is not nullable"));
            }
        }

        private void NoneNull(LSeq all, SyntaxNode at, string message, KExpr where = null)
        {
            var i = Atom();
            KExpr none = all == null ? KLit.False : Over(KLit.Zero, all.Length, i, KLet.Of("q$held", all.Elem.At(i), KernelTerms.Of(MathTypes.Held(new MVar("q$held"), all.Type))));
            Emit(KCheck.Of(where == null ? none : OrElse(IsNull(where), none), "CSV1014", at, message));
        }
    }
}
