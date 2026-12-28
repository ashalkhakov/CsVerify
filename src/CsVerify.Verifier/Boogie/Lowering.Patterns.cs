using System;
using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Patterns: type, constant, relational, list and property patterns; type tests.</summary>
    internal sealed partial class Lowering
    {
        /// <summary>o is C, of a class or an interface: not null, and of a dynamic type below C's.</summary>
        private KExpr ClassTest(KExpr v, ITypeSymbol t)
        {
            _p.AddClassType(t.OriginalDefinition);
            var test = AndAlso(NotNull(v), new KOp("sub", new KOp("dtype", v), new KLit(TypeConst(t))));
            // (an instance of a class with invariants, in code: they hold, as of every one that was built)
            if (HasObjectInvariant(t) && _cfgBlock != null && !_inSpecTest)
            {
                Emit(KAssumeInvariant.Of(v, test, t));
            }
            return test;
        }

        /// <summary>
        /// o is T, of a reference: of a class, not null and an instance of it; of a data type, a case of it. Of a static
        /// type that is T or below it: not null. No other type is tested (a value type's: its boxes).
        /// </summary>
        private KExpr InstanceOf(KExpr o, ITypeSymbol of, ITypeSymbol tested)
        {
            if (of != null && of.IsReferenceType && Microsoft.CodeAnalysis.CSharp.CSharpExtensions.ClassifyConversion(KernelTypes.Compilation, of, tested) is { } up &&
                (up.IsIdentity || up.IsImplicit && up.IsReference))
            {
                return NotNull(o);
            }
            if (IsModeledClass(tested))
            {
                return ClassTest(o, tested);
            }
            if (IsData(tested) && of?.SpecialType != SpecialType.System_Object)
            {
                Data(tested);
                return AndAlso(NotNull(o), IsCase(o, tested));
            }
            if (Unboxed(o, tested) is var (isBox, _))
            {
                return isBox;
            }
            if (IsTestedByName(tested))
            {
                return IsInstance(o, tested);
            }
            throw new NotTranslated("a type test for " + tested.ToDisplayString() + (tested.IsValueType ? " (a value type: its boxes aren't tested)" : ""));
        }

        /// <summary>(T)o, of a reference: o, which must be null or a T.</summary>
        private KExpr CastTo(KExpr o, ITypeSymbol of, ITypeSymbol target, SyntaxNode at) =>
            new KCast { Value = o, Test = OrElse(IsNull(o), InstanceOf(o, of, target)), At = at };

        /// <summary>A type test in a specification: nothing emitted for it.</summary>
        private bool _inSpecTest;

        /// <summary>In code: a value of a static type (not null) is an instance of it, as C# has it.</summary>
        private void StaticType(KExpr v, ITypeSymbol type, bool inSpec)
        {
            if (inSpec || !IsModeledClass(type))
            {
                return;
            }
            _p.AddClassType(type.OriginalDefinition);
            Emit(KAssume.Of(Implies(NotNull(v), new KOp("sub", new KOp("dtype", v), new KLit(TypeConst(type)))), Why.Typed));
        }

        /// <summary>A pattern, as a condition of the value; the variables it declares bound to their parts.</summary>
        /// <summary>A pattern of a reference that tests only for null: is null, is not null, a discard, a declaration of its own type (x is { } y too).</summary>
        private static bool NullPattern(IPatternOperation p) => p switch
        {
            IConstantPatternOperation cp => cp.Value.ConstantValue is { HasValue: true, Value: null },
            INegatedPatternOperation np => NullPattern(np.Pattern),
            IDiscardPatternOperation _ => true,
            IDeclarationPatternOperation d => SymbolEqualityComparer.Default.Equals(d.MatchedType?.WithNullableAnnotation(NullableAnnotation.None), d.InputType.WithNullableAnnotation(NullableAnnotation.None)),
            IRecursivePatternOperation r => r.DeconstructionSubpatterns.Length == 0 && r.PropertySubpatterns.Length == 0 &&
                                            (r.MatchedType == null || SymbolEqualityComparer.Default.Equals(r.MatchedType.WithNullableAnnotation(NullableAnnotation.None), r.InputType.WithNullableAnnotation(NullableAnnotation.None))),
            _ => false,
        };

        /// <summary>A pattern of a nullable value: null, or a pattern of its value where it has one.</summary>
        private KExpr NullablePattern(IPatternOperation p, KExpr v, ITypeSymbol nullable, LowerMode mode)
        {
            var has = NotNull(v);
            var u = Underlying(nullable);
            switch (p)
            {
                case IDiscardPatternOperation _: return KLit.True;
                case IConstantPatternOperation c when c.Value.ConstantValue is { HasValue: true, Value: null }: return IsNull(v);
                case INegatedPatternOperation n: return Not(SubPattern(n.Pattern, v, nullable, mode, u));
                case IBinaryPatternOperation b: return new KOp(b.OperatorKind == BinaryOperatorKind.And ? "&&" : "||", SubPattern(b.LeftPattern, v, nullable, mode, u), SubPattern(b.RightPattern, v, nullable, mode, u));
                case IDeclarationPatternOperation d when d.MatchesNull:
                    if (d.DeclaredSymbol is ILocalSymbol dl)
                    {
                        Bind(dl, v, mode);
                    }
                    return KLit.True;
                case IDeclarationPatternOperation d:
                    if (d.DeclaredSymbol is ILocalSymbol dv)
                    {
                        Bind(dv, NullableValue(v, nullable), mode);
                    }
                    return has;
                case ITypePatternOperation _: return has;
                default: return AndAlso(has, Pattern(p, NullableValue(v, nullable), u, mode));
            }
        }

        private KExpr SubPattern(IPatternOperation q, KExpr v, ITypeSymbol nullable, LowerMode mode, ITypeSymbol u) => IsNullableValue(q.InputType) ? NullablePattern(q, v, nullable, mode) : Pattern(q, NullableValue(v, nullable), u, mode);

        /// <summary>A part's pattern: a nullable value's as <see cref="NullablePattern"/> says.</summary>
        /// <summary>A struct's member k, as a read of it has it: not null where its type says so.</summary>
        private KExpr StructPart(KExpr v, ITypeSymbol type, int k, ITypeSymbol member, LowerMode mode)
        {
            return TupleItem(v, type, k);
        }

        private KExpr PartPattern(IPatternOperation p, KExpr v, ITypeSymbol type, LowerMode mode) =>
            IsNullableValue(type) ? NullablePattern(p, v, type, mode) : Pattern(p, v, type, mode);

        private KExpr Pattern(IPatternOperation p, KExpr v, ITypeSymbol type, LowerMode mode)
        {
            // (a boxed value is an object of its own: a test of it as a value type unboxes. Whether it is a box of that
            // type, and the value it holds, are the object's, which never change)
            if (Unboxes(p, type))
            {
                var of = p switch
                {
                    IConstantPatternOperation c => c.Value.Type, IRelationalPatternOperation r => r.Value.Type,
                    IDeclarationPatternOperation d => d.MatchedType, ITypePatternOperation t => t.MatchedType, _ => null,
                };
                if (!(Unboxed(v, of) is var (isBox, held)))
                {
                    throw new NotTranslated("unboxing: the pattern " + p.Syntax + " of a value of type " + type);
                }
                if (p is IDeclarationPatternOperation { DeclaredSymbol: ILocalSymbol named })
                {
                    Bind(named, held, mode);
                }
                return AndAlso(AndAlso(NotNull(v), isBox), p is IConstantPatternOperation or IRelationalPatternOperation ? Pattern(p, held, of, mode) : KLit.True);
            }
            switch (p)
            {
                case IDiscardPatternOperation _: return KLit.True;
                case IDeclarationPatternOperation d:
                {
                    if (d.DeclaredSymbol is ILocalSymbol l)
                    {
                        Bind(l, v, mode);
                    }
                    return d.MatchesNull ? KLit.True : IsData(d.MatchedType) ? TypeTest(d.MatchedType, type, v) :
                           IsModeledClass(d.MatchedType) && !SymbolEqualityComparer.Default.Equals(d.MatchedType.OriginalDefinition, type.OriginalDefinition) ? ClassTest(v, d.MatchedType) :
                           TestOfReference(v, type, d.MatchedType) ?? (IsNullable(type) ? NotNull(v) : KLit.True);
                }
                case ITypePatternOperation tp: return TestOfReference(v, type, tp.MatchedType) ?? TypeTest(tp.MatchedType, type, v);
                case IConstantPatternOperation sc when IsString(type) && sc.Value.ConstantValue is { HasValue: true, Value: string }:
                    return AndAlso(NotNull(v), new KOp("streq", v, Lower(sc.Value, mode)));
                case IConstantPatternOperation cp: return Eq(v, Lower(cp.Value, mode));
                case IRelationalPatternOperation rp:
                {
                    var op = rp.OperatorKind switch
                    {
                        BinaryOperatorKind.LessThan => "<", BinaryOperatorKind.LessThanOrEqual => "<=", BinaryOperatorKind.GreaterThan => ">",
                        BinaryOperatorKind.GreaterThanOrEqual => ">=", BinaryOperatorKind.Equals => "==", BinaryOperatorKind.NotEquals => "!=",
                        _ => throw new NotTranslated("the pattern " + rp.Syntax),
                    };
                    return new KOp(op, v, Lower(rp.Value, mode));
                }
                case INegatedPatternOperation np: return Not(Pattern(np.Pattern, v, type, mode));
                case IBinaryPatternOperation bp:
                    return new KOp(bp.OperatorKind == BinaryOperatorKind.And ? "&&" : "||", Pattern(bp.LeftPattern, v, type, mode), Pattern(bp.RightPattern, v, type, mode));
                // (x is { } y of a value that isn't a struct of parts, an int's or a date's (of an int?, where it has one): it is one)
                case IRecursivePatternOperation vp when type.IsValueType && !IsStruct(type) && !IsTuple(type) && vp.DeconstructionSubpatterns.Length == 0 && vp.PropertySubpatterns.Length == 0 &&
                                                        (vp.MatchedType == null || SymbolEqualityComparer.Default.Equals(vp.MatchedType, type)):
                    if (vp.DeclaredSymbol is ILocalSymbol vl)
                    {
                        Bind(vl, v, mode);
                    }
                    return KLit.True;
                // (a list's, an array's or a string's, xs is { Count: > 0 }: not null, and its count as the pattern says)
                case IRecursivePatternOperation np when (Listed(type) || IsString(type)) && np.DeconstructionSubpatterns.Length == 0 && np.PropertySubpatterns.Length > 0 &&
                                                        (np.MatchedType == null || SymbolEqualityComparer.Default.Equals(np.MatchedType.WithNullableAnnotation(NullableAnnotation.None), type.WithNullableAnnotation(NullableAnnotation.None))) &&
                                                        np.PropertySubpatterns.All(sp => sp.Member is IPropertyReferenceOperation { Property: { Name: "Count" or "Length", Type.SpecialType: SpecialType.System_Int32 } }):
                {
                    if (np.DeclaredSymbol is ILocalSymbol nl)
                    {
                        Bind(nl, v, mode);
                    }
                    KExpr cond = NotNull(v);
                    foreach (var sp in np.PropertySubpatterns)
                    {
                        var count = IsString(type) ? new KOp("slen", v) : CountOf(v, type);
                        cond = AndAlso(cond, Pattern(sp.Pattern, count, ((IPropertyReferenceOperation)sp.Member).Property.Type, mode));
                    }
                    return cond;
                }
                // (x is { } y of a reference: not null)
                case IRecursivePatternOperation rn when !IsData(type) && NullPattern(rn):
                    if (rn.DeclaredSymbol is ILocalSymbol rl)
                    {
                        Bind(rl, v, mode);
                    }
                    return NotNull(v);
                // (a class's property pattern, p is { F: 3 }: not null, and each field as its pattern says)
                case IRecursivePatternOperation cp when IsClass(type) && !IsData(type) && cp.DeconstructionSubpatterns.Length == 0 &&
                                                        (cp.MatchedType == null || SymbolEqualityComparer.Default.Equals(cp.MatchedType.WithNullableAnnotation(NullableAnnotation.None), type.WithNullableAnnotation(NullableAnnotation.None))):
                {
                    if (cp.DeclaredSymbol is ILocalSymbol cl)
                    {
                        Bind(cl, v, mode);
                    }
                    KExpr cond = NotNull(v);
                    // (a computed property: in a contract, its getter's function, where it is one; in code, its getter called where the
                    // pattern so far matched, the whole pattern's value then in matched)
                    string matched = null;
                    var ifs = new List<IfBlocks>();
                    foreach (var sp in cp.PropertySubpatterns)
                    {
                        var member = sp.Member switch { IFieldReferenceOperation f => (ISymbol)f.Field, IPropertyReferenceOperation pr => pr.Property, _ => null };
                        if (member is IPropertySymbol { IsStatic: false, GetMethod: IMethodSymbol getter } computed && IsComputed(computed) && !IsField(computed.OriginalDefinition) &&
                            sp.Member is IPropertyReferenceOperation { Arguments.Length: 0 } read)
                        {
                            KExpr value;
                            if (mode.InSpec && _isFunction(getter))
                            {
                                value = new KFnCall { Callee = getter, Receiver = v, ReceiverAt = sp.Syntax, Args = new KExpr[0], At = sp.Syntax };
                            }
                            else if (!mode.InSpec)
                            {
                                if (matched == null)
                                {
                                    matched = Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Boolean));
                                    Emit(KAssign.Of(matched, KLit.False));
                                    // (what it matches as it is now: a getter may change what it was read from)
                                    if (!(v is KVar))
                                    {
                                        var input = Declare("t$" + _temps++, type);
                                        Emit(KAssign.Of(input, v));
                                        v = new KVar(input);
                                    }
                                }
                                ifs.Add(If(cond));
                                cond = KLit.True;
                                var outer = _patternInput;
                                _patternInput = v;
                                try
                                {
                                    value = Invoke(getter, read.Instance, read.Arguments, sp.Syntax, null);
                                }
                                finally
                                {
                                    _patternInput = outer;
                                }
                            }
                            else
                            {
                                throw new NotTranslated("a property pattern of " + sp.Member.Syntax);
                            }
                            cond = AndAlso(cond, PartPattern(sp.Pattern, value, computed.Type, mode));
                            continue;
                        }
                        if (member == null || member.IsStatic || !IsField(member.OriginalDefinition))
                        {
                            throw new NotTranslated("a property pattern of " + sp.Member.Syntax);
                        }
                        _p.AddField(member.OriginalDefinition);
                        var field = new KField
                        {
                            Field = member.OriginalDefinition,
                            Instance = v,
                            NoNull = true,
                            At = sp.Syntax,
                            InstanceAt = sp.Syntax,
                        };
                        cond = AndAlso(cond, PartPattern(sp.Pattern, field, FieldType(member), mode));
                    }
                    if (matched == null)
                    {
                        return cond;
                    }
                    Emit(KAssign.Of(matched, cond));
                    for (int k = ifs.Count - 1; k >= 0; k--)
                    {
                        Else(ifs[k]);
                        EndIf(ifs[k]);
                    }
                    return new KVar(matched);
                }
                // (a struct's property pattern, s is { F.G: 3 }, or a record struct's positional one, (3, var y): each member as
                // its pattern says; a struct is never null)
                case IRecursivePatternOperation sp when IsStruct(type) &&
                                                        (sp.MatchedType == null || SymbolEqualityComparer.Default.Equals(sp.MatchedType, type)) &&
                                                        (sp.DeconstructionSubpatterns.Length == 0 || sp.DeconstructSymbol is IMethodSymbol { IsImplicitlyDeclared: true } && type.IsRecord):
                {
                    if (sp.DeclaredSymbol is ILocalSymbol sl)
                    {
                        Bind(sl, v, mode);
                    }
                    KExpr cond = KLit.True;
                    for (int k = 0; k < sp.DeconstructionSubpatterns.Length; k++)
                    {
                        var member = DataTypes.PositionalProperty((INamedTypeSymbol)type, k);
                        var at = member == null ? -1 : StructIndex(type, member);
                        if (at < 0)
                        {
                            throw new NotTranslated("a positional pattern of " + type.Name);
                        }
                        cond = AndAlso(cond, PartPattern(sp.DeconstructionSubpatterns[k], StructPart(v, type, at, member.Type, mode), member.Type, mode));
                    }
                    foreach (var mp in sp.PropertySubpatterns)
                    {
                        var member = mp.Member switch { IFieldReferenceOperation f => (ISymbol)f.Field, IPropertyReferenceOperation pr => pr.Property, _ => null };
                        var at = member == null || member.IsStatic ? -1 : StructIndex(type, member);
                        if (at < 0)
                        {
                            throw new NotTranslated("a property pattern of " + mp.Member.Syntax);
                        }
                        cond = AndAlso(cond, PartPattern(mp.Pattern, StructPart(v, type, at, FieldType(member), mode), FieldType(member), mode));
                    }
                    return cond;
                }
                // (a tuple's positional pattern, (0, var y): each item as its pattern says; a tuple is never null)
                case IRecursivePatternOperation tup when IsTuple(type) && (tup.DeconstructionSubpatterns.Length == 0 || tup.DeconstructionSubpatterns.Length == PartsOf(type).Count()):
                {
                    if (tup.DeclaredSymbol is ILocalSymbol tl)
                    {
                        Bind(tl, v, mode);
                    }
                    // (an anonymous object is a reference: not null)
                    KExpr cond = type.IsValueType ? KLit.True : NotNull(v);
                    var parts = PartsOf(type).ToList();
                    for (int k = 0; k < tup.DeconstructionSubpatterns.Length; k++)
                    {
                        // (a part that is a nullable value, (int?, Guid?): its pattern is of its value where it has one)
                        cond = AndAlso(cond, PartPattern(tup.DeconstructionSubpatterns[k], TupleItem(v, type, k), parts[k], mode));
                    }
                    // (and by its members' names)
                    foreach (var mp in tup.PropertySubpatterns)
                    {
                        var member = mp.Member switch { IFieldReferenceOperation f => (ISymbol)f.Field, IPropertyReferenceOperation pr => pr.Property, _ => null };
                        var k = member == null ? -1 : type.IsAnonymousType ? PartIndex(type, member.Name)
                            : ((INamedTypeSymbol)type).TupleElements.ToList().FindIndex(e => e.Name == member.Name || e.CorrespondingTupleField?.Name == member.Name);
                        if (k < 0)
                        {
                            throw new NotTranslated("a property pattern of " + mp.Member.Syntax);
                        }
                        cond = AndAlso(cond, PartPattern(mp.Pattern, TupleItem(v, type, k), parts[k], mode));
                    }
                    return cond;
                }
                // (an EF entry's state, entry is { State: EntityState.Modified })
                case IRecursivePatternOperation ep when IsEntryType(type) && !IsPropertyEntry(type) && ep.DeconstructionSubpatterns.Length == 0 &&
                                                        ep.PropertySubpatterns.All(sp => sp.Member is IPropertyReferenceOperation { Property.Name: "State" }):
                {
                    if (ep.DeclaredSymbol is ILocalSymbol el)
                    {
                        Bind(el, v, mode);
                    }
                    return ep.PropertySubpatterns.Aggregate(NotNull(v), (cond, sp) =>
                        AndAlso(cond, Pattern(sp.Pattern, State(new KOp("$ectx", v), new KOp("$eobj", v)), ((IPropertyReferenceOperation)sp.Member).Property.Type, mode)));
                }
                case IRecursivePatternOperation rp when rp.MatchedType == null || IsData(rp.MatchedType):
                {
                    var matched = rp.MatchedType ?? type;
                    if (!IsData(matched))
                    {
                        throw new NotTranslated("a recursive pattern of " + matched);
                    }
                    KExpr cond = TypeTest(matched, type, v);
                    if (rp.DeclaredSymbol is ILocalSymbol l)
                    {
                        Bind(l, v, mode);
                    }
                    for (int k = 0; k < rp.DeconstructionSubpatterns.Length; k++)
                    {
                        var prop = DataTypes.PositionalProperty((INamedTypeSymbol)matched, k) ?? throw new NotTranslated("a deconstruction of " + matched);
                        var actual = Actual(matched, prop.Name);
                        cond = AndAlso(cond, PartPattern(rp.DeconstructionSubpatterns[k], FieldOfData(v, prop, matched), actual?.Type ?? prop.Type, mode));
                    }
                    foreach (var sp in rp.PropertySubpatterns)
                    {
                        if (!(sp.Member is IPropertyReferenceOperation { Property: IPropertySymbol member }) || !DataTypes.IsDataField(member.OriginalDefinition))
                        {
                            throw new NotTranslated("a property pattern of " + sp.Member.Syntax);
                        }
                        cond = AndAlso(cond, PartPattern(sp.Pattern, FieldOfData(v, member.OriginalDefinition, matched), member.Type, mode));
                    }
                    return cond;
                }
                // (an array's list pattern, [a, .., b]: not null, of a length, each element as its pattern says, those after
                // the slice counted from the end)
                case IListPatternOperation lp when IsArray(type) && type is IArrayTypeSymbol { Rank: 1 } at:
                {
                    // (a is [1, ..] b: b is the array matched)
                    if (lp.DeclaredSymbol is ILocalSymbol whole)
                    {
                        Bind(whole, v, mode);
                    }
                    else if (lp.DeclaredSymbol != null)
                    {
                        throw new NotTranslated("a list pattern that declares its value");
                    }
                    int slice = lp.Patterns.IndexOf(lp.Patterns.FirstOrDefault(x => x is ISlicePatternOperation));
                    var slicePattern = slice >= 0 ? ((ISlicePatternOperation)lp.Patterns[slice]).Pattern : null;
                    // (in a specification a pattern makes nothing: there a slice's own pattern binds the slice itself, of
                    // which Spec reads its Length and elements; only a variable's, .. var rest)
                    bool sliceInSpec = slicePattern != null && _cfgBlock == null;
                    if (sliceInSpec && !(slicePattern is IDeclarationPatternOperation { DeclaredSymbol: ILocalSymbol }))
                    {
                        throw new NotTranslated("a slice pattern with a pattern of its own, in a specification");
                    }
                    int fixedCount = lp.Patterns.Length - (slice >= 0 ? 1 : 0);
                    var len = Length(v);
                    KExpr cond = AndAlso(NotNull(v), new KOp(slice >= 0 ? ">=" : "==", len, KLit.Of(fixedCount)));
                    // (.. var rest: a new array of the elements between, as C#'s GetSubArray makes; where v doesn't match
                    // the length, an empty one nothing reads)
                    if (sliceInSpec)
                    {
                        Bind(((IDeclarationPatternOperation)slicePattern).DeclaredSymbol as ILocalSymbol, new KOp("$slice", v, KLit.Of(slice), Minus(len, KLit.Of(fixedCount))), mode);
                    }
                    else if (slicePattern != null)
                    {
                        var between = Ite(cond, Minus(len, KLit.Of(fixedCount)), KLit.Zero);
                        var rest = CopyOf(v, KLit.Of(slice), between, type, lp.Syntax);
                        cond = AndAlso(cond, Pattern(slicePattern, rest, type, mode));
                    }
                    for (int k = 0; k < lp.Patterns.Length; k++)
                    {
                        if (k == slice)
                        {
                            continue;
                        }
                        KExpr index = slice < 0 || k < slice ? KLit.Of(k) : Minus(len, KLit.Of(lp.Patterns.Length - k));
                        var element = new KElem
                        {
                            Array = v,
                            Index = index,
                            ArrayType = type,
                            Unchecked = true,
                            NoNull = true,
                            InSpec = true,
                            At = lp.Syntax,
                            ArrayAt = lp.Syntax,
                        };
                        cond = AndAlso(cond, Pattern(lp.Patterns[k], element, at.ElementType, mode));
                    }
                    return cond;
                }
                // (a list's, or a list interface's: as an array's, its count and elements read as a query over it reads them.
                // A slice's own pattern would be of a new list, which isn't modeled)
                case IListPatternOperation lp when !IsArray(type) && Listed(type) && !lp.Patterns.Any(x => x is ISlicePatternOperation { Pattern: not null }):
                {
                    if (lp.DeclaredSymbol is ILocalSymbol whole)
                    {
                        Bind(whole, v, mode);
                    }
                    int slice = lp.Patterns.IndexOf(lp.Patterns.FirstOrDefault(x => x is ISlicePatternOperation));
                    var count = CountOf(v, type);
                    var cond = AndAlso(NotNull(v), new KOp(slice >= 0 ? ">=" : "==", count, KLit.Of(lp.Patterns.Length - (slice >= 0 ? 1 : 0))));
                    for (int k = 0; k < lp.Patterns.Length; k++)
                    {
                        if (k != slice)
                        {
                            var element = ElementAt(v, slice < 0 || k < slice ? KLit.Of(k) : Minus(count, KLit.Of(lp.Patterns.Length - k)), type);
                            cond = AndAlso(cond, Pattern(lp.Patterns[k], element, ElementOf(type), mode));
                        }
                    }
                    return cond;
                }
                default: throw new NotTranslated("the pattern " + p.Kind);
            }
        }

        /// <summary>
        /// An object as a box of a value type: whether it
        /// is one ($valbox.is.T), and the value it then holds ($valbox.of.T), functions of the object. Null for any other type.
        /// </summary>
        private (KExpr isBox, KExpr held)? Unboxed(KExpr o, ITypeSymbol type)
        {
            if (type == null || !(type.IsValueType || IsData(type)) || IsNullableValue(type) || !IsAnyValue(type) || type is ITypeParameterSymbol)
            {
                return null;
            }
            var name = Ident(type.ToDisplayString());
            _p.AddFunction($"function $valbox.is.{name}(o: Ref): bool;");
            _p.AddFunction($"function $valbox.of.{name}(o: Ref): {TypeOf(type)};");
            var held = new KOp("$valbox.of." + name, o);
            _p.AddFunction($"axiom !$valbox.is.{name}(null);");
            if (RangeWithin(type) is var (lo, hi))
            {
                _p.AddFunction($"axiom (forall o: Ref :: {{ $valbox.of.{name}(o) }} {lo} <= $valbox.of.{name}(o) && $valbox.of.{name}(o) <= {hi});");
            }
            return (new KOp("$valbox.is." + name, o), held);
        }

        private static bool Unboxes(IPatternOperation p, ITypeSymbol type) => type is { IsReferenceType: true } && p switch
        {
            IConstantPatternOperation c => c.Value.ConstantValue is { HasValue: true, Value: not null and not string },
            IRelationalPatternOperation _ => true,
            IDeclarationPatternOperation d => d.MatchedType is { IsValueType: true },
            ITypePatternOperation t => t.MatchedType is { IsValueType: true },
            IRecursivePatternOperation r => r.MatchedType is { IsValueType: true },
            _ => false,
        };

        /// <summary>A pattern's test of a reference for a type that has no dynamic type here (a collection, an array, a library's), or that its own is; null: another's.</summary>
        private KExpr TestOfReference(KExpr v, ITypeSymbol of, ITypeSymbol tested)
        {
            if (tested == null || IsData(tested) || IsModeledClass(tested) && !(of is ITypeParameterSymbol))
            {
                return null;
            }
            if (of is ITypeParameterSymbol && !SymbolEqualityComparer.Default.Equals(of.WithNullableAnnotation(NullableAnnotation.None), tested.WithNullableAnnotation(NullableAnnotation.None)))
            {
                throw new NotTranslated("a type test of a value of the type parameter " + of);
            }
            return of is { IsReferenceType: true } && !(of is ITypeParameterSymbol) && !IsData(of) ? InstanceOf(v, of, tested) : null;
        }

        private KExpr TypeTest(ITypeSymbol t, ITypeSymbol type, KExpr v)
        {
            if (t == null || SymbolEqualityComparer.Default.Equals(DataTypes.Def(t), DataTypes.Def(type)) && !IsData(t))
            {
                return KLit.True;
            }
            if (IsData(t))
            {
                Data(t);
                return IsCase(v, t);
            }
            if (Scalar(t) && SymbolEqualityComparer.Default.Equals(t, type))
            {
                return KLit.True;
            }
            if (IsModeledClass(t))
            {
                return ClassTest(v, t);
            }
            throw new NotTranslated("a type test of " + t);
        }
    }
}
