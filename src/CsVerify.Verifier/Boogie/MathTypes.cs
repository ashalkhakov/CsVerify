using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using Microsoft.CodeAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// What C#'s types mean, as level 2's mathematics: a type's default value, its range, a value wrapped into it, a
    /// collection read through an interface. Those of no expression are the kernel's too (KernelTypes embeds them).
    /// </summary>
    internal static class MathTypes
    {
        public static MExpr Number(BigInteger n) => MLit.Of(n);

        public static MExpr Default(ITypeSymbol t) =>
            IsGhost(t) ? Default(GhostOf(t)) : IsStruct(t) ? StructDefault(t) : IsLibraryStruct(t) ? MathTerms.Math(LibraryStructDefault(t)) : IsTuple(t) && t.IsValueType ? MathTerms.Math(MakeTuple(t, PartsOf(t).Select(p => KernelTerms.Of(Default(p))).ToList())) : IsObjSet(t) ? MLit.NoObjects : IsFloating(t) ? FloatLiteral(0.0, t)
            : IsNullable(t) || TypeOf(t) == "Ref" ? MLit.Null : t.SpecialType == SpecialType.System_Boolean ? MLit.False : MLit.Zero;

        /// <summary>A struct's default value: each element its type's.</summary>
        /// <summary>A struct's or a tuple's parts, at any depth (a struct's struct's fields too), each with its type.</summary>
        public static IEnumerable<(MExpr part, ITypeSymbol type)> Parts(MExpr v, ITypeSymbol t, int depth = 0)
        {
            // (a nullable struct's: its value's, whatever it is where it has none)
            if (depth <= 8 && IsNullableStruct(t))
            {
                foreach (var inner in Parts(new MOp(NullableValueFunction(t), v), Underlying(t), depth + 1))
                {
                    yield return inner;
                }
                yield break;
            }
            if (depth > 8 || !(IsStruct(t) || IsTuple(t)))
            {
                yield break;
            }
            var parts = IsTuple(t) ? PartsOf(t) : StructFields(t).Select(f => f.Type).ToList();
            for (int k = 0; k < parts.Count; k++)
            {
                var item = TupleItem(v, t, k);
                yield return (item, parts[k]);
                foreach (var inner in Parts(item, parts[k], depth + 1))
                {
                    yield return inner;
                }
            }
        }

        /// <summary>
        /// What a parameter's type says of its argument that a specification's term of that type needn't be: not null
        /// (it may be suppressed, s!), and in its type's range (a specification's arithmetic is mathematical), it and its
        /// parts; but a [GhostFunction]'s are mathematical (Mathematical). (Of what class it is, and which case of a data type, C#'s types have checked of the term itself.)
        /// </summary>
        public static IEnumerable<MExpr> OfParameter(MExpr v, IParameterSymbol x)
        {
            if (IsNullable(x.Type) && !NotNullable(x.Type) && NotNullParameter(x))
            {
                yield return NotNull(v);
            }
            foreach (var part in (x.ContainingSymbol is IMethodSymbol m && Mathematical(m) ? Enumerable.Empty<MExpr>() : InTypesRange(v, x.Type)).Concat(NotNullParts(v, x.Type)))
            {
                yield return part;
            }
        }

        /// <summary>v, and each of its parts, within its type's range.</summary>
        public static IEnumerable<MExpr> InTypesRange(MExpr v, ITypeSymbol t) => PartsWithin(v, t).Prepend(Within(v, t)).Where(x => x != null);

        /// <summary>
        /// What a type says of its values' nulls: v isn't null, where t is a reference type not nullable, nor is any part
        /// of it of such a type, at any depth: a struct's field, a tuple's or an anonymous object's item, a pair's key and
        /// value, those of a nullable struct's value where it has one. The runtime keeps to none of it (default(S)), so
        /// it is proved wherever a value is handed over (CSV1014), and assumed only of one that was.
        /// </summary>
        /// <param name="held">Of a value put in a collection, a sequence or a delegate's hands: a type parameter's is what its argument says too (OfArgument).</param>
        public static IEnumerable<MExpr> NotNullParts(MExpr v, ITypeSymbol t, int depth = 0, bool held = false)
        {
            // (dynamic: C# checks no nulls of it)
            if (t is null or IDynamicTypeSymbol || depth > 8)
            {
                yield break;
            }
            if (held && t is ITypeParameterSymbol { IsValueType: false, NullableAnnotation: NullableAnnotation.NotAnnotated } tp)
            {
                yield return OfArgument(v, tp);
                yield break;
            }
            if (IsNullable(t) && NotNullable(t))
            {
                yield return NotNull(v);
            }
            if (IsNullableValue(t))
            {
                var inner = NotNullParts(new MOp(NullableValueFunction(t), v), Underlying(t), depth + 1, held).ToList();
                if (inner.Count > 0)
                {
                    yield return Implies(NotNull(v), AndAll(inner));
                }
                yield break;
            }
            var parts = IsPair(t) ? ((INamedTypeSymbol)t).TypeArguments.Select((a, k) => ((MExpr)new MOp(PairPart(t, k), v), a))
                : IsTuple(t) || IsStruct(t) ? PartsOf(t).Select((p, k) => (TupleItem(v, t, k), p)) : Enumerable.Empty<(MExpr, ITypeSymbol)>();
            foreach (var (part, type) in parts)
            {
                foreach (var inner in NotNullParts(part, type, depth + 1, held))
                {
                    yield return inner;
                }
            }
        }

        /// <summary>All of them (NotNullParts); true of a type that says nothing.</summary>
        public static MExpr NoNulls(MExpr v, ITypeSymbol t) => NotNullParts(v, t).ToList() is { Count: > 0 } all ? AndAll(all) : MLit.True;

        /// <summary>
        /// A type parameter's value is what its type argument says of nulls: not null for string, anything for string?.
        /// Generic code doesn't know which, so it is a predicate nothing is known of but that a value not null has it
        /// (Fähndrich and Leino's annotation on a type parameter); a default(T) can't be shown to.
        /// </summary>
        private static MExpr OfArgument(MExpr v, ITypeParameterSymbol t)
        {
            var box = TypeOf(t) == "Ref" ? new MOp("$box.Ref", v) : v;
            return t.HasNotNullConstraint ? Ne(box, new MOp("$box.Ref", MLit.Null))
                : new MOp("$ofarg", MLit.Of(t.DeclaringMethod != null ? 100 + t.Ordinal : t.Ordinal), box);
        }

        /// <summary>What a type says of the nulls of a value held in a collection, a sequence or a delegate's hands; true of one that says nothing.</summary>
        public static MExpr Held(MExpr v, ITypeSymbol t) => NotNullParts(v, t, held: true).ToList() is { Count: > 0 } all ? AndAll(all) : MLit.True;

        public static bool SaysHeld(ITypeSymbol t) => NotNullParts(MLit.Null, t, held: true).Any();

        /// <summary>Does a type say anything of its values' nulls?</summary>
        public static bool SaysNotNull(ITypeSymbol t) => NotNullParts(MLit.Null, t).Any();

        public static MExpr StructDefault(ITypeSymbol t) =>
            new MOp(TupleMaker(t), StructFields(t).Select((f, k) => Box(Default(f.Type), LayoutOf(t)[k], f.Type)).ToArray());

        /// <summary>A float's value, exactly: its bits.</summary>
        public static MExpr FloatLiteral(object v, ITypeSymbol t)
        {
            if (t.SpecialType == SpecialType.System_Single)
            {
                return new MOp("$fp.bits32", new MLit(((uint)System.BitConverter.SingleToInt32Bits(System.Convert.ToSingle(v))).ToString() + "bv32"));
            }
            return new MOp("$fp.bits64", new MLit(((ulong)System.BitConverter.DoubleToInt64Bits(System.Convert.ToDouble(v))).ToString() + "bv64"));
        }

        /// <summary>lo &lt;= e &lt;= hi of t.</summary>
        public static MExpr InRange(MExpr e, ITypeSymbol t)
        {
            var (lo, hi) = Range(t);
            return AndAlso(Le(Number(lo), e), Le(e, Number(hi)));
        }

        /// <summary>e wrapped around into t's range: two's complement, as Euclidean mod.</summary>
        public static MExpr Wrap(MExpr e, ITypeSymbol t)
        {
            var (lo, _) = Range(t);
            return new MOp("wrap", e, Number(lo), Number(BigInteger.Pow(2, Widths[Sp(t)].bits)));
        }

        /// <summary>A tuple's element i.</summary>
        public static MExpr TupleItem(MExpr v, ITypeSymbol tuple, int i) =>
            Unbox(new MOp(TuplePart(i, TypeOf(LayoutOf(tuple)[i])), v), LayoutOf(tuple)[i], PartsOf(tuple)[i]);

        /// <summary>A data value is of this type: not null, and its tag one of the type's cases'.</summary>
        public static MExpr IsCase(MExpr v, ITypeSymbol type)
        {
            // (an open type's values: of any case, those the program has or others)
            if (Data.IsOpen(DataTypes.Def(type)))
            {
                return NotNull(v);
            }
            var tags = Data.Cases(DataTypes.Def(type)).Select(c => (MExpr)new MOp(CaseTest(c), v)).ToList();
            var any = tags.Count == 0 ? MLit.False : OrAny(tags);
            return AndAlso(NotNull(v), any);
        }

        /// <summary>
        /// v is a value of t, as far as t says: a data value one of its cases (or null, where t is nullable), an integer
        /// in its range; null where t says no more.
        /// </summary>
        public static MExpr OfType(MExpr v, ITypeSymbol t) =>
            IsGhost(t) ? OfType(v, GhostOf(t))
            : IsData(t) ? (NotNullable(t) ? IsCase(v, t) : OrElse(IsNull(v), IsCase(v, t)))
            : IsIntegral(t) ? InRange(v, t)
            : IsDecimal(t) ? AndAlso(Le(Number(-Lowering.DecimalMax), v), Le(v, Number(Lowering.DecimalMax)))
            // (a DateTime's ticks within its range, a TimeSpan's within long's)
            : t?.ToDisplayString() == "System.DateTime" ? AndAlso(Le(MLit.Zero, v), Le(v, Number(Lowering.MaxTicks)))
            : t?.ToDisplayString() == "System.TimeSpan" ? AndAlso(Le(Number(long.MinValue), v), Le(v, Number(long.MaxValue))) : null;

        /// <summary>
        /// A reference of a static type is null or an instance of it (Dafny's $Is of a class or a trait, which every
        /// variable and result has): of a type that has instances (KernelTypes.HasInstances). Null of any other type.
        /// </summary>
        public static MExpr OfClass(MExpr v, ITypeSymbol t) =>
            HasInstances(t)
                ? OrElse(IsNull(v), new MOp("sub", new MOp("dtype", v), new MLit(TypeConst(t.WithNullableAnnotation(NullableAnnotation.None)))))
                : null;

        /// <summary>v is within its type's range: an integer's, a decimal's, a DateTime's or a TimeSpan's ticks'; null where t has none.</summary>
        public static MExpr Within(MExpr v, ITypeSymbol t) => IsGhost(t) || IsData(t) ? null : OfType(v, t);

        /// <summary>
        /// Each part of v, a value of t, within its type's range, at any depth: a struct's fields, a tuple's items; a
        /// nullable struct's value's, where it has one.
        /// </summary>
        public static IEnumerable<MExpr> PartsWithin(MExpr v, ITypeSymbol t, int depth = 0)
        {
            if (depth > 8)
            {
                yield break;
            }
            if (IsNullableStruct(t))
            {
                var inner = PartsWithin(new MOp(NullableValueFunction(t), v), Underlying(t), depth + 1).ToList();
                if (inner.Count > 0)
                {
                    yield return Implies(NotNull(v), AndAll(inner));
                }
                yield break;
            }
            if (!(IsStruct(t) || IsTuple(t)))
            {
                yield break;
            }
            var parts = IsTuple(t) ? PartsOf(t) : StructFields(t).Select(f => f.Type).ToList();
            for (int k = 0; k < parts.Count; k++)
            {
                var item = TupleItem(v, t, k);
                if (Within(item, parts[k]) is MExpr within)
                {
                    yield return within;
                }
                foreach (var inner in PartsWithin(item, parts[k], depth + 1))
                {
                    yield return inner;
                }
            }
        }

        /// <summary>A value as a box (where generic code takes it), and back.</summary>
        public static MExpr Box(MExpr v, ITypeSymbol def, ITypeSymbol actual) =>
            IsTypeParameter(def) && !IsTypeParameter(actual) && actual != null ? new MOp("$box." + BoxKind(actual), v) : v;
        public static MExpr Unbox(MExpr v, ITypeSymbol def, ITypeSymbol actual) =>
            IsTypeParameter(def) && !IsTypeParameter(actual) && actual != null ? new MOp("$unbox." + UnboxKind(actual), v) : v;

        /// <summary>A reference of a collection type kept as boxes is null or a collection of its element kind (KernelTypes.ElementKind).</summary>
        public static MExpr OfElementKind(MExpr v, ITypeSymbol type) =>
            ElementKind(type) is int kind ? OrElse(IsNull(v), Eq(new MOp("$ek", v), MLit.Of(kind))) : null;

        /// <summary>
        /// A field declared as a collection of its class's own type parameter holds null or a collection of the kind
        /// the object's type argument is ($targ, KernelTypes.TypeArgumentKind): of the field's value at an object.
        /// </summary>
        public static MExpr OfOwnersKind(MExpr value, MExpr owner, ISymbol field)
        {
            if (!(SharedKinds is { Count: > 0 }) || !(CollectionShape(FieldType(field)) is var (elements, sort)) || !elements.Any(IsBoxElement))
            {
                return null;
            }
            // (the tag KernelTypes.KindTag gives the collection's type at the owner's type arguments)
            MExpr tag = MLit.Of(sort);
            foreach (var element in elements)
            {
                bool owned = element is ITypeParameterSymbol { TypeParameterKind: TypeParameterKind.Type } p && SymbolEqualityComparer.Default.Equals(p.ContainingSymbol, field.ContainingType?.OriginalDefinition);
                if (IsBoxElement(element) && !owned)
                {
                    return null;
                }
                tag = Plus(new MOp("*", tag, MLit.Of(100)), owned ? new MOp(TypeArgumentKind((ITypeParameterSymbol)element), owner) : MLit.Of(KindNumber(element)));
            }
            return OrElse(IsNull(value), Eq(new MOp("$ek", value), tag));
        }

        /// <summary>
        /// An object of a generic class at type arguments the code knows: each one's kind ($targ), where collections
        /// of that kind are kept as boxes. Of the class and of the generic classes it derives from.
        /// </summary>
        public static IEnumerable<MExpr> OfTypeArguments(MExpr v, ITypeSymbol type)
        {
            if (!(SharedKinds is { Count: > 0 }) || !IsClass(type))
            {
                yield break;
            }
            for (var c = type as INamedTypeSymbol; c != null && c.SpecialType != SpecialType.System_Object; c = c.BaseType)
            {
                for (int k = 0; k < c.TypeArguments.Length; k++)
                {
                    if (c.DeclaringSyntaxReferences.Length > 0 && IsTypeParameter(c.OriginalDefinition.TypeParameters[k]) && SharedKind(c.TypeArguments[k]) is string kind && SharedKinds.Contains(kind))
                    {
                        yield return OrElse(IsNull(v), Eq(new MOp(TypeArgumentKind(c.OriginalDefinition.TypeParameters[k]), v), MLit.Of(KindNumber(c.TypeArguments[k]))));
                    }
                }
            }
        }

        /// <summary>KernelTypes.FromItem and ToItem, of this level's terms.</summary>
        public static MExpr FromItem(MExpr stored, ITypeSymbol element) =>
            BoxStored(element) && !IsBoxElement(element) ? new MOp("$unbox." + UnboxKind(element), stored) : stored;
        public static MExpr ToItem(MExpr value, ITypeSymbol element) =>
            BoxStored(element) && !IsBoxElement(element) ? new MOp("$box." + BoxKind(element), value) : value;
        public static MExpr FromRow(MExpr stored, ITypeSymbol element) =>
            BoxStored(element) && !IsBoxElement(element) ? new MOp("$unrow." + UnboxKind(element), stored) : stored;
        public static MExpr ToRow(MExpr row, ITypeSymbol element) =>
            BoxStored(element) && !IsBoxElement(element) ? new MOp("$row." + BoxKind(element), row) : row;

        /// <summary>A collection interface's Count or element, as an expression: an array's, a modeled collection's (Size, Items), or the state's.</summary>
        public static MExpr IfcRead(MExpr x, MExpr index, ITypeSymbol element)
        {
            var list = (INamedTypeSymbol)KernelTypes.Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(element);
            var kind = Kind(element);
            if (index == null)
            {
                return Ite(new MOp("$arr", x), Length(x), Ite(new MOp("$coll", x), Sel(SizeMap, x), new MOp("$ocount", x, new MOp("$state"))));
            }
            var other = Ite(new MOp("$coll", x), FromItem(Sel(ModelOf("Items", list).Name, x, index), element), new MOp("$oitem." + kind, x, index, new MOp("$state")));
            // (an array of Guids has no element map: what it holds is the state's, as any other object's)
            return KernelTypes.IsOpaqueKind(kind) && !BoxStored(element) ? other : Ite(new MOp("$arr", x), FromItem(Sel(Elements((IArrayTypeSymbol)KernelTypes.Compilation.CreateArrayTypeSymbol(element)), x, index), element), other);
        }
    }
}
