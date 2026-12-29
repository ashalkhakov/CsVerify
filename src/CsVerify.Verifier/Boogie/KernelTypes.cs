using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Text;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>The C# types the kernel has, and how each is named and bounded in Boogie (every pass's vocabulary).</summary>
    internal static class KernelTypes
    {
        /// <summary>Each C# integer type: its bits, and whether it is signed (char is an unsigned 16-bit integer here).</summary>
        public static readonly Dictionary<SpecialType, (int bits, bool signed)> Widths = new Dictionary<SpecialType, (int, bool)>
        {
            [SpecialType.System_SByte] = (8, true),
            [SpecialType.System_Byte] = (8, false),
            [SpecialType.System_Int16] = (16, true),
            [SpecialType.System_UInt16] = (16, false),
            [SpecialType.System_Char] = (16, false),
            [SpecialType.System_Int32] = (32, true),
            [SpecialType.System_UInt32] = (32, false),
            [SpecialType.System_Int64] = (64, true),
            [SpecialType.System_UInt64] = (64, false),
        };

        /// <summary>The element types of arrays: each integer type, bool, and references (object's map, of every reference element type).</summary>
        public static SpecialType[] ElementTypes => (RefArrays ? WithReferences : Scalars).Where(t => ScalarArrays == null || ScalarArrays.Contains(t) || t == SpecialType.System_Object)
                                                    .Concat(FloatArrays ? Floats : new SpecialType[0]).ToArray();

        /// <summary>
        /// The scalar element types the program's code may have arrays (or spans, or memory) of, for the run this thread
        /// is in: only their maps are declared, so that every frame, await and havoc speaks of fewer (null: all of them).
        /// int is always one.
        /// </summary>
        [System.ThreadStatic] public static HashSet<SpecialType> ScalarArrays;

        /// <summary>The program's static readonly fields the kernel reads as constants ($sf), numbered, for the run this thread is in.</summary>
        [System.ThreadStatic] public static Dictionary<string, int> StaticReadonlyIds;
        /// <summary>Of those, the ones never null (made by new, of a non-nullable type): an axiom each.</summary>
        [System.ThreadStatic] public static HashSet<int> StaticReadonlyNonNull;
        /// <summary>Each one's type: its value is a value of it.</summary>
        [System.ThreadStatic] public static Dictionary<int, ITypeSymbol> StaticReadonlyTypes;

        /// <summary>The scalar types the user's code has arrays, spans or memory of: of any type an expression or a declaration of it has.</summary>
        public static HashSet<SpecialType> NamesScalarArrays(Compilation c, IEnumerable<SyntaxTree> userTrees)
        {
            var found = new HashSet<SpecialType> { SpecialType.System_Int32 };
            foreach (var t in userTrees)
            {
                var model = c.ModelOf(t);
                foreach (var n in t.GetRoot().DescendantNodes())
                {
                    if (n is Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionSyntax || n is Microsoft.CodeAnalysis.CSharp.Syntax.TypeSyntax)
                    {
                        var info = model.GetTypeInfo(n);
                        CollectSpecialTypes(info.Type, 0, found);
                        CollectSpecialTypes(info.ConvertedType, 0, found);
                    }
                    else if (model.GetDeclaredSymbol(n) is ISymbol d)
                    {
                        CollectSpecialTypes(d switch { IMethodSymbol m => m.ReturnType, IPropertySymbol pr => pr.Type, IFieldSymbol f => f.Type, ILocalSymbol l => l.Type, IParameterSymbol ps => ps.Type, _ => null }, 0, found);
                    }
                }
            }
            return found;
        }

        private static void CollectSpecialTypes(ITypeSymbol t, int depth, HashSet<SpecialType> found)
        {
            if (t == null || depth > 4)
            {
                return;
            }
            if (t is IArrayTypeSymbol a)
            {
                found.Add(Sp(a.ElementType));
                CollectSpecialTypes(a.ElementType, depth + 1, found);
            }
            if (t is INamedTypeSymbol n)
            {
                foreach (var x in n.TypeArguments)
                {
                    found.Add(Sp(x));
                    CollectSpecialTypes(x, depth + 1, found);
                }
            }
            if (t is IPointerTypeSymbol p)
            {
                found.Add(Sp(p.PointedAtType));
            }
        }
        private static readonly SpecialType[] Floats = { SpecialType.System_Single, SpecialType.System_Double };

        /// <summary>The program has arrays of floats (their maps declared), for the run this thread is in.</summary>
        [System.ThreadStatic] public static bool FloatArrays;

        /// <summary>
        /// No nonlinear arithmetic, for the run this thread is in (the default; VerifierOptions.NonlinearArithmetic
        /// turns it on): a quotient and a remainder by what is no constant are functions the solver knows only the
        /// sign and the bounds of.
        /// </summary>
        [System.ThreadStatic] public static bool LinearArithmetic;

        /// <summary>float and double: IEEE 754 binary32 and binary64, Boogie's float24e8 and float53e11.</summary>
        public static bool IsFloating(ITypeSymbol t) => t?.SpecialType is SpecialType.System_Single or SpecialType.System_Double;
        public static string FloatType(ITypeSymbol t) => t.SpecialType == SpecialType.System_Single ? "float24e8" : "float53e11";
        public static string FloatSize(ITypeSymbol t) => t.SpecialType == SpecialType.System_Single ? "32" : "64";

        /// <summary>A float's value, exactly: its bits.</summary>
        public static KExpr FloatLiteral(object v, ITypeSymbol t) => KernelTerms.Of(MathTypes.FloatLiteral(v, t));
        private static readonly SpecialType[] Scalars = Widths.Keys.Append(SpecialType.System_Boolean).ToArray();
        private static readonly SpecialType[] WithReferences = Scalars.Append(SpecialType.System_Object).ToArray();

        /// <summary>A special type's name in the names made of it ($E.Int32, a kind's): Roslyn's, less its namespace.</summary>
        public static string NameOf(SpecialType t) => t.ToString().Substring("System_".Length);

        /// <summary>A kind of value (Kind's): the name its functions carry, its Boogie type, and what it is.</summary>
        public sealed class ValueKind
        {
            public string Name, Type;

            /// <summary>An integer type's: its values are within the type's range. Null of any other kind.</summary>
            public SpecialType? Integer;

            /// <summary>What reads a box as one of its values ($unbox.): an integer type's own, bool's, a reference's.</summary>
            public string Unbox;
        }

        private static readonly Dictionary<string, ValueKind> Kinds = Widths.Keys
            .Select(t => new ValueKind { Name = NameOf(t), Type = "int", Integer = t, Unbox = NameOf(t) })
            .Append(new ValueKind { Name = NameOf(SpecialType.System_Boolean), Type = "bool", Unbox = "bool" })
            .Concat(Floats.Select(t => new ValueKind { Name = NameOf(t), Type = ElementValue(t), Unbox = ElementValue(t) }))
            .Append(new ValueKind { Name = "Ref", Type = "Ref", Unbox = "Ref" })
            .Append(new ValueKind { Name = BoxKindName, Type = "Box" })
            .Append(new ValueKind { Name = OpaqueKind, Type = "int", Unbox = "int" })
            .Append(new ValueKind { Name = GuidKind, Type = "int", Unbox = "int" })
            .Append(new ValueKind { Name = DecimalKind, Type = "int", Unbox = "Decimal" })
            .Append(new ValueKind { Name = InstantKind, Type = "int", Unbox = "instant" })
            .ToDictionary(k => k.Name);

        /// <summary>The kind of this name (Kind's, a signature's part).</summary>
        public static ValueKind KindNamed(string name) => Kinds[name];

        /// <summary>The program has arrays of references (its references' map, $E.Object, is declared), for the run this thread is in.</summary>
        [System.ThreadStatic] public static bool RefArrays;

        /// <summary>A type made of floats: an array of them, or a type one is an argument of (a list, whose interface may be an array's).</summary>
        private static bool OfFloats(ITypeSymbol t, int depth) =>
            t != null && depth <= 4 && (t is IArrayTypeSymbol a ? new[] { a.ElementType } : t is INamedTypeSymbol n ? n.TypeArguments : Enumerable.Empty<ITypeSymbol>()).Any(x => IsFloating(x) || OfFloats(x, depth + 1));

        /// <summary>Does the program name an array of references (a type, or an array it makes)?</summary>
        public static bool NamesFloatArrays(Compilation c) =>
            c.ProgramTrees().Any(t =>
            {
                var model = c.ModelOf(t);
                return t.GetRoot().DescendantNodes().Any(n =>
                    n is Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionSyntax && (OfFloats(model.GetTypeInfo(n).Type, 0) || OfFloats(model.GetTypeInfo(n).ConvertedType, 0)));
            });

        public static bool NamesRefArrays(Compilation c) =>
            c.ProgramTrees().Any(t =>
            {
                var model = c.ModelOf(t);
                return t.GetRoot().DescendantNodes().Any(n =>
                    (n is Microsoft.CodeAnalysis.CSharp.Syntax.ArrayTypeSyntax || n is Microsoft.CodeAnalysis.CSharp.Syntax.ImplicitArrayCreationExpressionSyntax ||
                     n is Microsoft.CodeAnalysis.CSharp.Syntax.CollectionExpressionSyntax || n is Microsoft.CodeAnalysis.CSharp.Syntax.AwaitExpressionSyntax) &&
                    (model.GetTypeInfo(n).Type ?? model.GetTypeInfo(n).ConvertedType) is IArrayTypeSymbol a && !Scalar(a.ElementType));
            });

        /// <summary>An element map's Boogie type of value.</summary>
        public static string ElementValue(SpecialType t) => t == SpecialType.System_Boolean ? "bool" : t == SpecialType.System_Object ? "Ref" :
            t == SpecialType.System_Single ? "float24e8" : t == SpecialType.System_Double ? "float53e11" : "int";
        public static string ElementValue(string map) => MapOf(map).Value;

        /// <summary>An array's element type: any value's, where the program has the map its cells are in.</summary>
        public static bool IsElement(ITypeSymbol t) => IsBoxElement(t) || t != null && !(t is ITypeParameterSymbol) && IsAnyValue(t) && (IsFloating(t) ? FloatArrays : Scalar(t) || ArraysAreBoxes(t) || RefArrays);

        public static bool IsIntegral(ITypeSymbol t) => t != null && Widths.ContainsKey(Sp(t));

        /// <summary>A type's kind of scalar: an enum's is its underlying type's (an enum is an integer of it, any value of it).</summary>
        public static SpecialType Sp(ITypeSymbol t) => t is INamedTypeSymbol { TypeKind: TypeKind.Enum, EnumUnderlyingType: { } u } ? u.SpecialType : t?.SpecialType ?? SpecialType.None;

        /// <summary>decimal: an int, its value in units of 10^-28 (Lowering.Decimals).</summary>
        public static bool IsDecimal(ITypeSymbol t) => t?.SpecialType == SpecialType.System_Decimal;

        public static bool Scalar(ITypeSymbol t) => IsIntegral(t) || t?.SpecialType == SpecialType.System_Boolean;

        /// <summary>
        /// A nullable value of a scalar (int?, bool?) or of a struct of the subset (AccountKey?): a reference, null where
        /// it has no value, $nmk.U(v) where it has v, one reference per value; $nv.U reads the value. Two of a scalar are
        /// equal as references (the lifted ==); two of a struct as their values are (IsNullableStruct).
        /// </summary>
        public static bool IsNullableValue(ITypeSymbol t) => t is INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Nullable_T } n &&
            (IsPlainNullable(n.TypeArguments[0]) || IsFloating(n.TypeArguments[0]) || IsInstant(n.TypeArguments[0]) || IsStruct(n.TypeArguments[0]) || IsTuple(n.TypeArguments[0]) || IsLibraryStruct(n.TypeArguments[0]) || IsPair(n.TypeArguments[0]));

        /// <summary>
        /// The types of which two nullable values are equal exactly where they are one reference: an int's, a decimal's, a
        /// DateTime's, a Guid's. Not a float's (NaN, and the zeros), nor a struct's or a tuple's (of their parts).
        /// </summary>
        public static bool IsPlainNullable(ITypeSymbol underlying) => Scalar(underlying) || IsDecimal(underlying) || IsOpaqueTicks(underlying) || IsOpaqueId(underlying);

        /// <summary>A nullable struct (IsNullableValue's): its value a struct's, which == compares as the struct's does.</summary>
        public static bool IsNullableStruct(ITypeSymbol t) => IsNullableValue(t) && IsStruct(Underlying(t));

        /// <summary>A nullable value's functions' suffix: its scalar's (Int32), the opaque value's name (DateTime, Guid), or S$ and the struct's.</summary>
        public static string NullableKey(ITypeSymbol nullable) =>
            Scalar(Underlying(nullable)) ? NameOf(Sp(Underlying(nullable)))
            : IsPlainNullable(Underlying(nullable)) || IsFloating(Underlying(nullable)) ? Underlying(nullable).Name : "S$" + Ident(Underlying(nullable).ToDisplayString());

        public static ITypeSymbol Underlying(ITypeSymbol nullable) => ((INamedTypeSymbol)nullable).TypeArguments[0];

        /// <summary>
        /// What a function the engine makes for a type is: a tuple's maker, a part of one, a nullable's value, the
        /// nullable of a value; of a delegate's signature, what one accepts, gives, accepts always and is of (the same
        /// in every state), and in a state what it accepts, gives and reads, and what a call of it may change.
        /// </summary>
        public enum FunctionKind
        {
            TupleMaker, TuplePart, NullableValue, NullableMaker, EqualityClass,
            DelegatePre, DelegatePost, DelegateTotal, DelegateHas, DelegatePreIn, DelegatePostIn, DelegateReadsIn, DelegateFrame,
            TypeArgument,
        }

        /// <summary>
        /// A function made for a type: its parameters' types and its result's; for a nullable's, its key, its
        /// values' type (null: a struct's, a reference) and their Boogie type. Declared where its name is made, once a
        /// run, and found by its name (FunctionOf), as a map of the heap is.
        /// </summary>
        public sealed class TypeFunction
        {
            public string Name, Result, Key, Value;
            public FunctionKind Kind;
            public string[] Params;
            public ITypeSymbol Of;
            public KExpr Body;
        }

        [System.ThreadStatic] private static Dictionary<string, TypeFunction> _typeFunctions;

        /// <summary>The function of this name made for a type (null: any other name).</summary>
        public static TypeFunction FunctionOf(string name) => _typeFunctions != null && _typeFunctions.TryGetValue(name, out var f) ? f : null;

        private static string Declared(TypeFunction f)
        {
            (_typeFunctions ??= new Dictionary<string, TypeFunction>()).TryAdd(f.Name, f);
            return f.Name;
        }

        /// <summary>A delegate's signature: the kinds of what it takes, and of what it gives (null: nothing).</summary>
        public sealed class DelegateSignature
        {
            public string Key, Result;
            public string[] Params;
        }

        [System.ThreadStatic] private static Dictionary<string, DelegateSignature> _delegateSignatures;

        /// <summary>The signature of this key (FuncKey's).</summary>
        public static DelegateSignature SignatureOf(string key) => _delegateSignatures[key];

        /// <summary>A function of the delegates of a signature: $pre.K, $post.K, $total.K, $has.K, $preS.K, $postS.K, $readsS.K, $frame.K.</summary>
        public static string DelegateFunction(FunctionKind kind, string key) => Declared(new TypeFunction
        {
            Name = kind switch
            {
                FunctionKind.DelegatePre => "$pre.",
                FunctionKind.DelegatePost => "$post.",
                FunctionKind.DelegateTotal => "$total.",
                FunctionKind.DelegateHas => "$has.",
                FunctionKind.DelegatePreIn => "$preS.",
                FunctionKind.DelegatePostIn => "$postS.",
                FunctionKind.DelegateReadsIn => "$readsS.",
                FunctionKind.DelegateFrame => "$frame.",
                _ => throw new System.ArgumentException(kind.ToString()),
            } + key,
            Kind = kind,
            Key = key,
        });

        /// <summary>A function of a delegate in a state, or of what a call of it may change: the state's maps are its arguments, or its frame's.</summary>
        public static bool OfDelegateState(string function) =>
            FunctionOf(function) is { Kind: FunctionKind.DelegatePreIn or FunctionKind.DelegatePostIn or FunctionKind.DelegateReadsIn or FunctionKind.DelegateFrame };

        /// <summary>A nullable value's function: its value ($nv.K), or the nullable of a value ($nmk.K).</summary>
        private static string NullableFunction(ITypeSymbol nullable, bool maker)
        {
            var u = Underlying(nullable);
            // (its values: a struct's, references; a scalar's, of the scalar's type; any other's, of its own)
            var of = Scalar(u) ? Compilation.GetSpecialType(Sp(u)) : TypeOf(u) == "Ref" ? null : u;
            var (key, value) = (NullableKey(nullable), of == null ? "Ref" : TypeOf(of));
            return Declared(new TypeFunction
            {
                Name = (maker ? "$nmk." : "$nv.") + key,
                Kind = maker ? FunctionKind.NullableMaker : FunctionKind.NullableValue,
                Key = key,
                Value = value,
                Params = new[] { maker ? value : "Ref" },
                Result = maker ? "Ref" : value,
                Of = of,
            });
        }

        public static string NullableValueFunction(ITypeSymbol nullable) => NullableFunction(nullable, false);

        public static KExpr NullableValue(KExpr v, ITypeSymbol nullable) => new KOp(NullableValueFunction(nullable), v);

        public static KExpr NullableOf(KExpr v, ITypeSymbol nullable) => new KOp(NullableFunction(nullable, true), v);

        public static bool IsArray(ITypeSymbol t) => t is IArrayTypeSymbol a && a.IsSZArray && IsElement(a.ElementType);

        /// <summary>A span of scalars (Span&lt;T&gt;, ReadOnlySpan&lt;T&gt;): a value of a base array, an offset and a length (Lowering.Spans).</summary>
        public static bool IsSpan(ITypeSymbol t) => t is INamedTypeSymbol { Arity: 1 } n && n.ContainingNamespace?.ToDisplayString() == "System" &&
            n.Name is "Span" or "ReadOnlySpan" or "ArraySegment" && IsElement(n.TypeArguments[0]);

        public static ITypeSymbol SpanElement(ITypeSymbol span) => ((INamedTypeSymbol)span).TypeArguments[0];

        /// <summary>A rectangular array (int[,]): a reference, a length per dimension ($dim), its cells in its element type's map at $cell of their indices.</summary>
        public static bool IsMultiArray(ITypeSymbol t) => t is IArrayTypeSymbol { IsSZArray: false, Rank: > 1 } a && IsElement(a.ElementType);

        /// <summary>The cell of a rectangular array's indices: $cell(i, j), $cell($cell(i, j), k), an injective pairing.</summary>
        public static KExpr CellOf(IReadOnlyList<KExpr> indices)
        {
            var cell = indices[0];
            for (int d = 1; d < indices.Count; d++)
            {
                cell = new KOp("$cell", cell, indices[d]);
            }
            return cell;
        }

        /// <summary>An array of references (Shape[], string?[]): its elements in $E.Object, null where it's made.</summary>
        public static bool IsRefArray(ITypeSymbol t) => IsArray(t) && !IsBoxArray(t) && TypeOf(((IArrayTypeSymbol)t).ElementType) == "Ref";

        /// <summary>
        /// An array of a type parameter's values: generic code reads and writes its cells as boxes, the boxes' rows of
        /// the lists' (BoxItems: one view for a list's items and an array's cells, each an object of its own).
        /// </summary>
        public static bool IsBoxArray(ITypeSymbol t) => t is IArrayTypeSymbol { IsSZArray: true } a && IsBoxElement(a.ElementType);

        public const string BoxItems = "$F.$M.Items." + BoxKindName;

        /// <summary>
        /// A collection generic code reads as boxes: an array, a List, a collection's interface or a sequence of a
        /// type parameter.
        /// </summary>
        public static bool IsBoxCollection(ITypeSymbol t) =>
            IsBoxArray(t) || t is INamedTypeSymbol { TypeArguments: [var of] } n && IsBoxElement(of) && (CollectionKind(n) == "List" || IsCollectionInterface(n) || IsSequence(n));

        /// <summary>
        /// A collection of a method's type parameter: a call from code that knows the element type hands its view of
        /// the collection over to the method and takes it back (Lowering's calls), where the kind isn't a shared one.
        /// </summary>
        public static bool HandedOver(ITypeSymbol t) =>
            IsBoxCollection(t) && (t is IArrayTypeSymbol a ? a.ElementType : ((INamedTypeSymbol)t).TypeArguments[0]) is ITypeParameterSymbol { TypeParameterKind: TypeParameterKind.Method };

        /// <summary>
        /// Does a type hold such a collection inside another value (an array of them, a tuple's part, a delegate's
        /// argument)? Generic code reads the boxes' view of a collection it was handed (the call hands the view over),
        /// made, or got from generic code. One inside another value is handed over by no call: it would be read as
        /// nobody left it. So no signature of the subset has one.
        /// </summary>
        public static bool NestsBoxCollection(ITypeSymbol t)
        {
            IEnumerable<ITypeSymbol> parts = t switch
            {
                IArrayTypeSymbol a => new[] { a.ElementType },
                INamedTypeSymbol { TypeKind: TypeKind.Delegate, DelegateInvokeMethod: { } invoke } => invoke.Parameters.Select(p => p.Type).Append(invoke.ReturnType),
                INamedTypeSymbol n => n.TypeArguments,
                _ => Enumerable.Empty<ITypeSymbol>(),
            };
            return parts.Any(p => HandedOver(p) || NestsBoxCollection(p));
        }

        /// <summary>A type of the subset: a value's, an object's, a collection's, one of CsVerify's specifications', a library's the kernel models.</summary>
        public static bool InSubset(ITypeSymbol t) => IsValueType(t) || IsObjectType(t) || IsCollectionType(t) || IsSpecType(t) || IsModeledLibraryType(t);

        /// <summary>
        /// Any value the kernel has, one at a time: what a type parameter may be given, and an array or a list may hold.
        /// Every type of the subset but those that are no value to keep or to copy: a specification's own (views, shares,
        /// sets), what is read where it is made (a query, a group), a span, a semaphore, EF's handles.
        /// </summary>
        public static bool IsAnyValue(ITypeSymbol t) =>
            t is ITypeParameterSymbol ? IsGenericParameter(t)
            : IsValueType(t) && t.Name != "ValueTask" || IsObjectType(t) && !IsSpan(t) || IsCollectionType(t) && !IsLinqGroup(t) && !IsQueryHandle(t) ||
              IsSealedValue(t) || IsToken(t) || IsGivenTask(t) || IsLibraryObject(t) || IsLibraryInterface(t) && !IsEfTransaction(t) && !IsEfFactory(t);

        /// <summary>Values: integers and bools, floats, structs, tuples, int?, data types, values the kernel knows only by equality.</summary>
        private static bool IsValueType(ITypeSymbol t) =>
            Scalar(t) || IsFloating(t) || IsDecimal(t) || IsStruct(t) || IsTuple(t) || IsNullableValue(t) || IsData(t) || IsOpaqueValue(t) || IsLibraryStruct(t) || IsGenericParameter(t);

        /// <summary>Objects: arrays (and spans of them), classes and interfaces of the program's, object, strings, exceptions, delegates.</summary>
        private static bool IsObjectType(ITypeSymbol t) =>
            IsArray(t) || IsMultiArray(t) || IsSpan(t) || IsClass(t) || IsInterface(t) || t?.SpecialType is SpecialType.System_Object or SpecialType.System_Array || t is IDynamicTypeSymbol || IsString(t) || IsException(t) || IsDelegate(t);

        /// <summary>Collections, as their models: the BCL's, their interfaces, a dictionary's pairs, sequences, LINQ's groups and queries.</summary>
        private static bool IsCollectionType(ITypeSymbol t) =>
            IsCollection(t) || IsCollectionInterface(t) || IsPair(t) || IsSequence(t) || IsLinqGroup(t) || IsQueryHandle(t) || IsGenericCollection(t);

        /// <summary>CsVerify's own: views and shares, ghosts of the subset's, object sets, memory values, sequences of values.</summary>
        private static bool IsSpecType(ITypeSymbol t) =>
            IsView(t) || IsShare(t) || IsGhost(t) && InSubset(GhostOf(t)) || IsObjSet(t) || IsMemValue(t) || IsSeqValue(t) || IsSealedValue(t);

        /// <summary>The library's the kernel models by what they do: cancellation tokens, tasks one is given, library objects and interfaces, EF's transactions and factories, semaphores.</summary>
        private static bool IsModeledLibraryType(ITypeSymbol t) =>
            IsToken(t) || IsGivenTask(t) || IsLibraryObject(t) || IsLibraryInterface(t) || IsEfTransaction(t) || IsEfFactory(t) || IsSemaphore(t);

        /// <summary>A GroupBy's group (IGrouping): the index in its source of its key's first element.</summary>
        public static bool IsLinqGroup(ITypeSymbol t) => t is INamedTypeSymbol { Name: "IGrouping", Arity: 2 } g && g.ContainingNamespace?.ToDisplayString() == "System.Linq";

        /// <summary>A tuple of the subset's values: a value whose elements are functions of it ($tup.i.Kind).</summary>
        public static bool IsTuple(ITypeSymbol t) => t is INamedTypeSymbol n && (n.IsTupleType || n.IsAnonymousType) && PartsOf(t).All(InSubset);

        /// <summary>
        /// A struct of the program's, of the subset's values (structs and tuples among them; generic, of boxed type
        /// parameters): a value, as a tuple is, its instance fields (an auto-property's backing field too) its elements,
        /// in declaration order. A member written makes a new value of the others and it.
        /// </summary>
        /// <summary>
        /// A struct's method (not readonly) that writes this: a member of it, this itself, or by a call of such a method on
        /// it. Its this is a ref parameter, as C# has it.
        /// </summary>
        public static bool WritesStructThis(IMethodSymbol m)
        {
            // (a library's: where its stub takes @this by ref)
            if (!m.IsStatic && m.MethodKind != MethodKind.Constructor && IsLibraryStruct(m.ContainingType))
            {
                return StubOf?.Invoke(m) is { Parameters: { Length: > 0 } given } && given[0] is { Name: "this", RefKind: RefKind.Ref };
            }
            m = m.OriginalDefinition;
            if (m.IsStatic || m.IsReadOnly || !(m.MethodKind is MethodKind.Ordinary or MethodKind.PropertySet or MethodKind.PropertyGet) || !IsStruct(m.ContainingType) || Compilation == null)
            {
                return false;
            }
            _writesThisSeen ??= new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            if (!_writesThisSeen.Add(m))
            {
                return false;
            }
            try
            {
                foreach (var r in m.DeclaringSyntaxReferences)
                {
                    var node = r.GetSyntax();
                    var model = Compilation.ModelOf(node.SyntaxTree);
                    if (node.DescendantNodes().OfType<ExpressionSyntax>().Any(n => IsOfThis(n, model, m) &&
                            (Writes.At(n, model) || model.GetSymbolInfo(n).Symbol is IMethodSymbol called && WritesStructThis(called) ||
                             model.GetSymbolInfo(n).Symbol is IPropertySymbol { GetMethod: { } getter } && WritesStructThis(getter))))
                    {
                        return true;
                    }
                }
                return false;
            }
            finally
            {
                _writesThisSeen.Remove(m);
            }
        }

        /// <summary>this, or a member of it named without it (a primary constructor's parameter is one too).</summary>
        private static bool IsOfThis(ExpressionSyntax e, SemanticModel model, IMethodSymbol m) =>
            e is ThisExpressionSyntax ||
            e is SimpleNameSyntax && !(e.Parent is MemberAccessExpressionSyntax of && of.Name == e) && !(e.Parent is MemberBindingExpressionSyntax) &&
            model.GetSymbolInfo(e).Symbol is { IsStatic: false } s && SymbolEqualityComparer.Default.Equals(s.ContainingType?.OriginalDefinition, m.ContainingType) &&
            (s is IFieldSymbol or IPropertySymbol or IEventSymbol or IMethodSymbol || s is IParameterSymbol { ContainingSymbol: IMethodSymbol { MethodKind: MethodKind.Constructor } });

        [System.ThreadStatic] private static HashSet<IMethodSymbol> _writesThisSeen;

        public static bool IsStruct(ITypeSymbol t)
        {
            if (!(t is INamedTypeSymbol { TypeKind: TypeKind.Struct, IsRefLikeType: false } n) || n.DeclaringSyntaxReferences.Length == 0 ||
                // (a generic struct: of type parameters whose values are boxes, each argument one that boxes)
                n.IsGenericType && !n.OriginalDefinition.TypeParameters.Zip(n.TypeArguments, (p, a) => IsTypeParameter(p) && Instantiates(p, a)).All(x => x) ||
                n.IsTupleType || n.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace || IsData(n) ||
                n.GetAttributes().Any(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace))
            {
                return false;
            }
            if (!_structGuard.Add(n))
            {
                return false;
            }
            try
            {
                var fs = StructFields(n);
                return fs.Count > 0 && fs.All(f => InSubset(f.Type) && !IsView(f.Type) && !IsShare(f.Type) && !IsGhost(f.Type));
            }
            finally
            {
                _structGuard.Remove(n);
            }
        }

        [System.ThreadStatic] private static HashSet<ITypeSymbol> _structGuardSet;
        private static HashSet<ITypeSymbol> _structGuard => _structGuardSet ??= new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);

        /// <summary>A struct's instance fields, an auto-property's backing field for it, in declaration order.</summary>
        public static List<IFieldSymbol> StructFields(ITypeSymbol t) => t.GetMembers().OfType<IFieldSymbol>().Where(f => !f.IsStatic && !f.IsConst).ToList();

        /// <summary>A struct's element of a member (a field, or an auto-property): its position, or -1.</summary>
        public static int StructIndex(ITypeSymbol t, ISymbol member) =>
            StructFields(t.OriginalDefinition).FindIndex(f => SymbolEqualityComparer.Default.Equals(f, member.OriginalDefinition) || SymbolEqualityComparer.Default.Equals(f.AssociatedSymbol, member.OriginalDefinition));

        /// <summary>A struct's default value: each element its type's.</summary>
        public static KExpr StructDefault(ITypeSymbol t) => KernelTerms.Of(MathTypes.StructDefault(t));

        /// <summary>A tuple's elements' types, or an anonymous object's members', in order (an anonymous object is a tuple of its members).</summary>
        public static List<ITypeSymbol> PartsOf(ITypeSymbol t) =>
            ((INamedTypeSymbol)t).IsTupleType ? ((INamedTypeSymbol)t).TupleElements.Select(e => e.Type).ToList()
            : t.TypeKind == TypeKind.Struct && !t.IsAnonymousType ? StructFields(t).Select(f => f.Type).ToList()
            : t.GetMembers().OfType<IPropertySymbol>().Select(p => p.Type).ToList();

        /// <summary>An anonymous object's member's position.</summary>
        public static int PartIndex(ITypeSymbol t, string name) => t.GetMembers().OfType<IPropertySymbol>().Select(p => p.Name).ToList().IndexOf(name);

        /// <summary>
        /// A tuple's or a struct's parts as its values hold them: a generic struct's as its definition has them (a T's a
        /// box), so that it is one struct for all its instantiations, as a generic data type is.
        /// </summary>
        public static List<ITypeSymbol> LayoutOf(ITypeSymbol t) =>
            t is INamedTypeSymbol { IsGenericType: true, TypeKind: TypeKind.Struct, IsTupleType: false } n ? StructFields(n.OriginalDefinition).Select(f => f.Type).ToList() : PartsOf(t);

        /// <summary>The function making a tuple of this type from its elements ($tupmk.int_int): its elements are its arguments.</summary>
        public static string TupleMaker(ITypeSymbol tuple)
        {
            var types = LayoutOf(tuple).Select(TypeOf).ToArray();
            return Declared(new TypeFunction
            {
                // (a struct whose Equals isn't of its fields has values of its own: a tuple's or another struct's of the same
                // fields are compared otherwise)
                Name = "$tupmk." + (tuple is INamedTypeSymbol { TypeKind: TypeKind.Struct, IsTupleType: false } own && (!own.IsRecord || WritesEquals(own.OriginalDefinition)) ? Ident(own.OriginalDefinition.ToDisplayString()) + "." : "") + string.Join("_", types.Select(t => t.Replace("[", "-").Replace("]", "-"))),
                Kind = FunctionKind.TupleMaker,
                Params = types,
                Result = "Ref",
            });
        }

        /// <summary>The function that is the i-th part, of this type, of a tuple ($tup.0.int).</summary>
        public static string TuplePart(int i, string type) => Declared(new TypeFunction
        {
            Name = $"$tup.{i}.{type.Replace("[", "_").Replace("]", "_")}",
            Kind = FunctionKind.TuplePart,
            Params = new[] { "Ref" },
            Result = type,
        });

        /// <summary>A tuple or a struct of its parts, each boxed where its layout's is a type parameter's.</summary>
        public static KExpr MakeTuple(ITypeSymbol t, IReadOnlyList<KExpr> parts) =>
            new KOp(TupleMaker(t), parts.Select((v, k) => Box(v, LayoutOf(t)[k], PartsOf(t)[k])).ToArray());

        /// <summary>A tuple's element i (unboxed where its layout's is a type parameter's).</summary>
        public static KExpr TupleItem(KExpr v, ITypeSymbol tuple, int i) =>
            Unbox(new KOp(TuplePart(i, TypeOf(LayoutOf(tuple)[i])), v), LayoutOf(tuple)[i], PartsOf(tuple)[i]);

        /// <summary>A task one is given (Task, Task&lt;T&gt; of any value): a reference to work running elsewhere.</summary>
        public static bool IsGivenTask(ITypeSymbol t) =>
            t is INamedTypeSymbol n && n.ContainingNamespace?.ToDisplayString() == "System.Threading.Tasks" && n.Name == "Task" &&
            (n.Arity == 0 || n.Arity == 1 && (IsAnyValue(n.TypeArguments[0]) || IsEfTransaction(n.TypeArguments[0])));

        /// <summary>
        /// ATS's manual memory: a pointer (Ptr&lt;T&gt;), a view (PointsTo, ArrayView, ArrayHole) or a token (FreeGc) of
        /// scalars: a value, its ghost properties functions of it ($mem.Addr, $mem.Elems.Int32, ...).
        /// </summary>
        /// <summary>A sealed value (Sealed&lt;T&gt;): a reference, whose content is a function of it (it never changes), which only Unseal reads.</summary>
        public static bool IsSealedValue(ITypeSymbol t) =>
            SpecSymbols.IsCsVerifyType(t, "Sealed`1") && ((INamedTypeSymbol)t).TypeArguments[0] is var e && (IsTypeParameter(e) || InSubset(e)) &&
            TypeOf(e) is "int" or "bool" or "Ref" or "Box";

        /// <summary>A sealed value's content.</summary>
        public static KExpr SealedContent(KExpr v, ITypeSymbol type) => new KOp("$sealed." + TypeOf(((INamedTypeSymbol)type).TypeArguments[0]), v);

        public static bool IsMemValue(ITypeSymbol t) =>
            (IsMemView(t) || SpecSymbols.IsCsVerifyType(t, "Ptr`1") || SpecSymbols.IsCsVerifyType(t, "FreeGc`1")) && Scalar(((INamedTypeSymbol)t).TypeArguments[0]);

        /// <summary>A view of memory cells, which holds them while in hand.</summary>
        public static bool IsMemView(ITypeSymbol t) =>
            (SpecSymbols.IsCsVerifyType(t, "PointsTo`1") || SpecSymbols.IsCsVerifyType(t, "ArrayView`1") || SpecSymbols.IsCsVerifyType(t, "ArrayHole`1")) &&
            Scalar(((INamedTypeSymbol)t).TypeArguments[0]);

        /// <summary>A ghost sequence (Seq&lt;int&gt;; of a type parameter's values, their boxes): a Boogie map from index to value.</summary>
        public static bool IsSeqValue(ITypeSymbol t) => SpecSymbols.IsCsVerifyType(t, "Seq`1") && ((INamedTypeSymbol)t).TypeArguments[0] is var of && (IsBoxElement(of) || Boxes(of));

        /// <summary>A memory value's ghost property (Addr, Length, Index; Value and Elems of its kind of element).</summary>
        public static KExpr MemProp(string name, KExpr v, ITypeSymbol type) =>
            new KOp(name is "Value" or "Elems" ? $"$mem.{name}.{Kind(((INamedTypeSymbol)type).TypeArguments[0])}" : "$mem." + name, v);

        /// <summary>The memory's map of a view's kind of element: the row at null of that element map.</summary>
        public static string MemMap(ITypeSymbol type) => ElementMap(((INamedTypeSymbol)type).TypeArguments[0].SpecialType);

        /// <summary>The cells a view holds: [Addr, Addr + Length) (one for PointsTo), a hole's all but its index.</summary>
        public static List<KCells> MemCells(KExpr v, ITypeSymbol type, SyntaxNode at)
        {
            var addr = MemProp("Addr", v, type);
            if (SpecSymbols.IsCsVerifyType(type, "PointsTo`1"))
            {
                return new List<KCells> { MemoryCells(addr, Plus(addr, KLit.One), at) };
            }
            var end = Plus(addr, MemProp("Length", v, type));
            if (SpecSymbols.IsCsVerifyType(type, "ArrayView`1"))
            {
                return new List<KCells> { MemoryCells(addr, end, at) };
            }
            var hole = Plus(addr, MemProp("Index", v, type));
            return new List<KCells> { MemoryCells(addr, hole, at), MemoryCells(Plus(hole, KLit.One), end, at) };
        }

        private static KCells MemoryCells(KExpr lo, KExpr hi, SyntaxNode at) => new KCells
        {
            Arr = KLit.Null,
            Lo = lo,
            Hi = hi,
            At = at,
        };

        /// <summary>What a view says is what its cells hold (true while it's in hand: nobody else writes them).</summary>
        public static KExpr MemTie(KExpr v, ITypeSymbol type)
        {
            var map = new KVar(MemMap(type));
            var addr = MemProp("Addr", v, type);
            if (SpecSymbols.IsCsVerifyType(type, "PointsTo`1"))
            {
                return Eq(Sel(map, KLit.Null, addr), MemProp("Value", v, type));
            }
            var i = new KVar("m$i");
            KExpr range = AndAlso(Le(KLit.Zero, i), Lt(i, MemProp("Length", v, type)));
            KExpr body = Eq(Sel(map, KLit.Null, Plus(addr, i)), Sel(MemProp("Elems", v, type), i));
            // (a hole's: all but its index)
            if (SpecSymbols.IsCsVerifyType(type, "ArrayHole`1"))
            {
                body = Implies(Ne(i, MemProp("Index", v, type)), body);
            }
            return KQuant.ForAll("m$i", body, range: range);
        }

        /// <summary>A CancellationToken: a value nothing is known of (whether it's cancelled is a new answer at every read).</summary>
        public static bool IsToken(ITypeSymbol t) => t?.ToDisplayString() == "System.Threading.CancellationToken";

        /// <summary>The program's data types (closed hierarchies of positional records), for the run this thread is in.</summary>
        [System.ThreadStatic] public static DataTypes Data;
        [System.ThreadStatic] public static Compilation Compilation;

        /// <summary>A data record (Dafny's datatype): a value is its constructor applied to its fields; null too, as a reference.</summary>
        public static bool IsData(ITypeSymbol t) =>
            Data != null && t is INamedTypeSymbol n && Data.IsData(n) &&
            (!n.IsGenericType || n.TypeArguments.All(a => IsTypeParameter(a) || IsAnyValue(a)));

        /// <summary>A type parameter without constraints (but notnull, IEquatable&lt;T&gt;, IComparable&lt;T&gt;): its values are boxes (Box), as Dafny's are.</summary>
        public static bool IsTypeParameter(ITypeSymbol t) =>
            t is ITypeParameterSymbol tp && !tp.HasReferenceTypeConstraint && !tp.HasValueTypeConstraint && !tp.HasUnmanagedTypeConstraint &&
            // (notnull, IEquatable<T> and IComparable<T> only narrow what instantiates it: their members are its laws)
            tp.ConstraintTypes.All(c => SpecSymbols.IsLawInterface(c, "IEquatable", tp) || SpecSymbols.IsLawInterface(c, "IComparable", tp));

        /// <summary>
        /// A type parameter constrained to references (where T : class, or to interfaces and classes of the subset's): its
        /// values are references, as its instantiations must be.
        /// </summary>
        public static bool IsRefParameter(ITypeSymbol t)
        {
            if (!(t is ITypeParameterSymbol tp))
            {
                return false;
            }
            bool library = tp.ConstraintTypes.Length > 0 && tp.ConstraintTypes.All(c => c.TypeKind == TypeKind.Class && c.DeclaringSyntaxReferences.Length == 0 && IsLibraryObject(c));
            if (!(t is ITypeParameterSymbol) || tp.HasValueTypeConstraint || tp.HasUnmanagedTypeConstraint ||
                !(tp.HasReferenceTypeConstraint || tp.ConstraintTypes.Length > 0))
            {
                return false;
            }
            // (a constraint that names the parameter itself, T : IKey<T>: coinductive, met again while checked, it holds)
            if (library)
            {
                return true;
            }
            _constraintsSeen ??= new HashSet<ITypeParameterSymbol>(SymbolEqualityComparer.Default);
            if (!_constraintsSeen.Add(tp))
            {
                return true;
            }
            try
            {
                return tp.ConstraintTypes.All(c => IsInterface(c) || IsClass(c) || IsLibraryInterface(c) || IsLibraryObject(c));
            }
            finally
            {
                _constraintsSeen.Remove(tp);
            }
        }

        [System.ThreadStatic] private static HashSet<ITypeParameterSymbol> _constraintsSeen;

        /// <summary>A type parameter the subset has: unconstrained (boxes), or constrained to references.</summary>
        public static bool IsGenericParameter(ITypeSymbol t) => IsTypeParameter(t) || IsRefParameter(t);

        /// <summary>
        /// A type whose values box: any value's. A number and a bool as what it is (a decimal and a DateTime as the
        /// integers they are kept as), and what is a reference to the kernel, a struct's or a tuple's value among them.
        /// </summary>
        public static bool Boxes(ITypeSymbol a) =>
            a != null && !(a is ITypeParameterSymbol) && IsAnyValue(a);

        /// <summary>A type argument for a type parameter: any that boxes for an unconstrained one, a reference for a constrained one.</summary>
        public static bool Instantiates(ITypeParameterSymbol p, ITypeSymbol a) =>
            IsTypeParameter(p) ? IsGenericParameter(a) || Boxes(a) : IsRefParameter(p) && (IsRefParameter(a) || (IsRef(a) || IsException(a) || IsDelegate(a)) && !(a is ITypeParameterSymbol));

        /// <summary>A ghost value (Ghost&lt;T&gt;): erased, the value itself.</summary>
        public static bool IsGhost(ITypeSymbol t) => SpecSymbols.IsCsVerifyType(t, "Ghost`1");
        public static ITypeSymbol GhostOf(ITypeSymbol t) => ((INamedTypeSymbol)t).TypeArguments[0];

        /// <summary>A data type's names: its case's constructor function, a field's function.</summary>
        public static string CaseName(INamedTypeSymbol c) => "mk." + CaseKey(c);

        /// <summary>A data case's name in its functions' names.</summary>
        public static string CaseKey(INamedTypeSymbol c) => Ident(DataTypes.Def(c).ToDisplayString());

        /// <summary>The test of a data value's case, by its tag.</summary>
        public static string CaseTest(INamedTypeSymbol c) => "$is." + CaseKey(c);
        public static string FieldFunction(IPropertySymbol p) => "$d." + Ident(p.OriginalDefinition.ContainingType.OriginalDefinition.ToDisplayString() + "." + p.Name);

        /// <summary>
        /// A data type of whose values something is proved where they are built, and assumed after ($valid.T): with an
        /// invariant, its own or a base's, or (a base's) one of its cases', or with such a part, at any depth.
        /// </summary>
        public static bool HasInvariants(ITypeSymbol t) => HasInvariants(t, new HashSet<INamedTypeSymbol>(SymbolEqualityComparer.Default));

        private static bool HasInvariants(ITypeSymbol t, HashSet<INamedTypeSymbol> seen) => IsData(t) && seen.Add(DataTypes.Def(t)) &&
            (Data.KnownCases(DataTypes.Def(t)) ?? Enumerable.Empty<INamedTypeSymbol>()).Append(DataTypes.Def(t))
                .Any(c => DataTypes.Invariants(c).Any() || Data.Fields(c).Any(f => HasInvariants(f.Type, seen)));
        public static string ValidName(ITypeSymbol t) => "$valid." + Ident(DataTypes.Def(t).ToDisplayString());

        /// <summary>A data value is of this type: not null, and its tag one of the type's cases'.</summary>
        public static KExpr IsCase(KExpr v, ITypeSymbol type)
        {
            // (an open type's values: of any case, those the program has or others)
            if (Data.IsOpen(DataTypes.Def(type)))
            {
                return NotNull(v);
            }
            var tags = Data.Cases(DataTypes.Def(type)).Select(c => (KExpr)new KOp(CaseTest(c), v)).ToList();
            var any = tags.Count == 0 ? KLit.False : OrAny(tags);
            return AndAlso(NotNull(v), any);
        }

        /// <summary>
        /// An equality or an order of a type parameter's values (SpecSymbols.GenericLaw), as functions of their boxes:
        /// Equals of their classes of equals ($eqk), GetHashCode of the class, Compare by their ranks ($cmp).
        /// </summary>
        public static KExpr Law(string law, KExpr[] values, ITypeSymbol t)
        {
            var b = values.Select(x => IsTypeParameter(t) ? x : new KOp("$box.Ref", x)).ToArray();
            return law switch
            {
                "Equals" => Eq(new KOp("$eqk", b[0]), new KOp("$eqk", b[1])),
                "GetHashCode" => new KOp("$hash", new KOp("$eqk", b[0])),
                _ => new KOp("$cmp", b[0], b[1]),
            };
        }

        /// <summary>A value as a box (where generic code takes it), and back.</summary>
        public static KExpr Box(KExpr v, ITypeSymbol def, ITypeSymbol actual) =>
            IsTypeParameter(def) && !IsTypeParameter(actual) && actual != null ? new KOp("$box." + BoxKind(actual), v) : v;
        public static KExpr Unbox(KExpr v, ITypeSymbol def, ITypeSymbol actual) =>
            IsTypeParameter(def) && !IsTypeParameter(actual) && actual != null ? new KOp("$unbox." + UnboxKind(actual), v) : v;
        public static string BoxKind(ITypeSymbol t) => t.SpecialType == SpecialType.System_Boolean ? "bool" : IsInstant(t) ? "instant" : Scalar(t) || IsOpaqueElement(t) || IsDecimal(t) ? "int" : IsFloating(t) ? FloatType(t) : "Ref";

        /// <summary>
        /// What reads a box as a type's value: an integer type's own ($unbox.Int32), whose values are within the type's
        /// range whatever the box (a box of the type's value holds one, and the code that reads it knows no more).
        /// </summary>
        public static string UnboxKind(ITypeSymbol t) =>
            Ranged(t) is string ranged ? ranged : IsInstant(t) ? "instant" : IsOpaqueElement(t) ? "int" : IsFloating(t) ? FloatType(t) : KindNamed(Scalar(t) ? NameOf(Sp(t)) : "Ref").Unbox;

        /// <summary>The types that are kept as integers of a range and are no C# integers: their unboxes' names, and the ranges.</summary>
        public static readonly (string name, BigInteger lo, BigInteger hi)[] RangedUnboxes =
        {
            ("Decimal", -Lowering.DecimalMax, Lowering.DecimalMax), ("DateTime", 0, Lowering.MaxTicks), ("TimeSpan", long.MinValue, long.MaxValue),
        };
        /// <summary>The integers a type's values are within, as Boogie writes them; null of a type without a range.</summary>
        public static (string lo, string hi)? RangeWithin(ITypeSymbol t)
        {
            static string Text(BigInteger n) => n < 0 ? $"({n})" : n.ToString();
            return IsIntegral(t) ? (Text(Range(t).lo), Text(Range(t).hi))
                : RangedUnboxes.Where(r => r.name == Ranged(t)).Select(r => ((string, string)?)(Text(r.lo), Text(r.hi))).FirstOrDefault();
        }

        private static string Ranged(ITypeSymbol t) => IsDecimal(t) || t?.ToDisplayString() is "System.DateTime" or "System.TimeSpan" ? t.Name : null;

        /// <summary>A delegate of the subset's values: a Func or an Action, or a non-generic delegate type.</summary>
        public static bool IsDelegate(ITypeSymbol t) =>
            IsFunc(t) || t is INamedTypeSymbol { TypeKind: TypeKind.Delegate, Arity: 0 } d &&
            d.DelegateInvokeMethod is IMethodSymbol inv && inv.Parameters.All(p => p.RefKind == RefKind.None && DelegateValue(p.Type)) && (inv.ReturnsVoid || DelegateValue(inv.ReturnType));

        /// <summary>
        /// A class's type arguments: none, or a generic class's (Box&lt;T&gt;) whose type parameters are unconstrained (its
        /// values of T are boxes, as generic data's are), given values that box: scalars, references, its own parameters.
        /// </summary>
        private static bool GenericClassArguments(INamedTypeSymbol n)
        {
            if (n.Arity == 0)
            {
                return true;
            }
            // (coinductive: a type met again while it's checked, Kk : IKey<Kk>, is taken to be well formed)
            _argumentsSeen ??= new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
            if (!_argumentsSeen.Add(n))
            {
                return true;
            }
            try
            {
                return n.OriginalDefinition.TypeParameters.All(IsGenericParameter) &&
                       n.OriginalDefinition.TypeParameters.Zip(n.TypeArguments).All(x => Instantiates(x.First, x.Second));
            }
            finally
            {
                _argumentsSeen.Remove(n);
            }
        }

        [System.ThreadStatic] private static HashSet<ITypeSymbol> _argumentsSeen;

        /// <summary>A Func or an Action of the subset's values: a reference, which Spec.Pre and Spec.Post speak of.</summary>
        public static bool IsFunc(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Delegate } d && d.ContainingNamespace?.ToDisplayString() == "System" && d.Name is "Func" or "Action" or "Predicate" or "Comparison" or "Converter" &&
            // (a data value of a generic record too: a reference, whatever its type arguments)
            d.DelegateInvokeMethod is IMethodSymbol inv && inv.Parameters.All(p => p.RefKind == RefKind.None && DelegateValue(p.Type)) &&
            (inv.ReturnsVoid || DelegateValue(inv.ReturnType));

        /// <summary>
        /// What a delegate takes or gives: any value, or a type parameter's, a box: the delegate is then every
        /// instantiation's, seen through the parameter (FuncKey's Box; the printer's views say what it is of each).
        /// </summary>
        private static bool DelegateValue(ITypeSymbol t) => (IsTypeParameter(t) || IsAnyValue(t)) && !NestsBoxCollection(t) || IsSequence(t) && !NestsBoxCollection(t);

        /// <summary>A Func's or an Action's signature, as Boogie's types: its parameters', then its result's (or void).</summary>
        public static string FuncKey(ITypeSymbol t)
        {
            var inv = ((INamedTypeSymbol)t).DelegateInvokeMethod;
            var signature = new DelegateSignature
            {
                Params = inv.Parameters.Select(p => FunctionKey(p.Type)).ToArray(),
                Result = inv.ReturnsVoid ? null : FunctionKey(inv.ReturnType),
            };
            signature.Key = string.Join(".", signature.Params.Append(signature.Result ?? "void"));
            (_delegateSignatures ??= new Dictionary<string, DelegateSignature>()).TryAdd(signature.Key, signature);
            return signature.Key;
        }

        private static string FunctionKey(ITypeSymbol x) => IsTypeParameter(x) ? BoxKindName : TypeOf(x) == "Ref" ? "Ref" : Kind(x);

        /// <summary>A string: a value (its length, its characters), a Ref only so that null is one; never allocated.</summary>
        public static bool IsString(ITypeSymbol t) => t?.SpecialType == SpecialType.System_String;

        /// <summary>A ghost set of objects (Spec.Modifies, Spec.Reads): a [Ref]bool.</summary>
        public static bool IsObjSet(ITypeSymbol t) => SpecSymbols.IsCsVerifyType(t, "ObjSet");

        /// <summary>An exception: a reference of a type derived from System.Exception (its fields aren't the kernel's).</summary>
        public static bool IsException(ITypeSymbol t)
        {
            for (var c = t as INamedTypeSymbol; c != null; c = c.BaseType)
            {
                if (c.OriginalDefinition.ToDisplayString() == "System.Exception")
                {
                    return t is INamedTypeSymbol n && n.Arity == 0;
                }
            }
            return false;
        }

        /// <summary>An exception type's constant (Ty).</summary>
        public static string TypeConst(ITypeSymbol t) => "T#" + Ident(t.OriginalDefinition.ToDisplayString(Unannotated));

        /// <summary>
        /// A type as C# shows it, without the ? of a reference that may be null: string? and string are one type, and an
        /// anonymous type with a member of either is one type too, though its symbol where it is made and where a
        /// lambda takes it show the member differently.
        /// </summary>
        internal static readonly SymbolDisplayFormat Unannotated = SymbolDisplayFormat.CSharpErrorMessageFormat.WithMiscellaneousOptions(
            SymbolDisplayFormat.CSharpErrorMessageFormat.MiscellaneousOptions & ~SymbolDisplayMiscellaneousOptions.IncludeNullableReferenceTypeModifier);

        /// <summary>What may be null: a reference or a string.</summary>
        public static bool IsNullable(ITypeSymbol t) => IsGhost(t) ? IsNullable(GhostOf(t)) : IsRef(t) || IsString(t) || IsException(t) || IsDelegate(t) || IsData(t) || IsNullableValue(t) || IsEfFactory(t) || IsEfTransaction(t) || IsQueryHandle(t);

        /// <summary>An [Owned] class of the subset: its objects are written only by whoever holds their view.</summary>
        public static bool IsOwnedClass(ITypeSymbol t) => IsClass(t) && SpecSymbols.IsOwned(t);

        /// <summary>A view, Own&lt;C&gt; of an [Owned] class: its value is the object it owns (a Ref, never null).</summary>
        public static bool IsView(ITypeSymbol t) => SpecSymbols.IsOwnType(t) && IsOwnedClass(((INamedTypeSymbol)t).TypeArguments[0]);

        public static ITypeSymbol ViewOf(ITypeSymbol view) => ((INamedTypeSymbol)view).TypeArguments[0];

        /// <summary>A read share, Shared&lt;C&gt; of an [Owned] class: its value is the object (a Ref, never null).</summary>
        public static bool IsShare(ITypeSymbol t) => t != null && SpecSymbols.IsSharedType(t) && t is INamedTypeSymbol n && n.TypeArguments.Length == 1 && IsOwnedClass(n.TypeArguments[0]);

        /// <summary>A parameter that holds a read share: a Shared&lt;C&gt;, or a view lent read-only (in).</summary>
        /// <summary>An in parameter of a value (in int x): its value, which the callee can't change (a cell lent to a callee that may write it isn't translated).</summary>
        public static bool InValue(IParameterSymbol p) =>
            p.RefKind == RefKind.In && InSubset(p.Type) && !IsView(p.Type) && !IsShare(p.Type) && !IsPackage(p.Type) && !IsMemView(p.Type);

        public static bool HoldsShare(IParameterSymbol p) => IsShare(p.Type) && p.RefKind is RefKind.None or RefKind.In || IsView(p.Type) && p.RefKind == RefKind.In;

        /// <summary>A package: a [Linear] positional readonly record struct, which holds views (and anything else) together.</summary>
        public static bool IsPackage(ITypeSymbol t) => t != null && SpecSymbols.IsLinearPackage(t) && IsData(t);

        /// <summary>A package's views: its positional fields that are views.</summary>
        public static IEnumerable<IPropertySymbol> PackageViews(ITypeSymbol t) => Data.Fields((INamedTypeSymbol)t).Where(p => IsView(p.Type));

        /// <summary>A parameter that holds a whole view (by value or ref; out only gives one back).</summary>
        public static bool HoldsView(IParameterSymbol p) => IsView(p.Type) && p.RefKind is RefKind.None or RefKind.Ref;

        /// <summary>The fields a whole object of this type has: those a split hands out one by one.</summary>
        public static List<ISymbol> WholeFields(ITypeSymbol type) =>
            FieldEffects.FieldsOf(type).Where(x => FieldEffects.IsHeapField(x) && !x.IsStatic).Select(FieldEffects.Key).Distinct(SymbolEqualityComparer.Default).ToList();

        /// <summary>A field of an [Owned] class's objects: written only with the object's view.</summary>
        public static bool IsOwnedField(ISymbol field) => !field.IsStatic && SpecSymbols.IsOwned(field.ContainingType);

        /// <summary>A reference: an array or an object.</summary>
        /// <summary>A task type (Task, Task&lt;T&gt;, ValueTask, ValueTask&lt;T&gt;).</summary>
        public static bool IsTaskLike(ITypeSymbol t) =>
            t is INamedTypeSymbol n && n.ContainingNamespace?.ToDisplayString() == "System.Threading.Tasks" && n.Name is "Task" or "ValueTask";

        /// <summary>A method whose call is a task: an async one, or an abstract one (an interface's) that returns a task.</summary>
        public static bool IsTaskMethod(IMethodSymbol m) => (m.IsAsync || m.IsAbstract && m.DeclaringSyntaxReferences.Length > 0) && IsTaskLike(m.ReturnType);

        /// <summary>What a method gives back: an async one's task's result (null for none); else its return type (null for void).</summary>
        public static ITypeSymbol Returns(IMethodSymbol m) =>
            IsTaskMethod(m) || IsTaskLike(m.ReturnType) && AsyncStub?.Invoke(m.OriginalDefinition) == true ? ((INamedTypeSymbol)ReturnType(m)).TypeArguments.FirstOrDefault() : m.ReturnsVoid ? null : ReturnType(m);

        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<IMethodSymbol, ITypeSymbol> _lambdaReturns = new System.Runtime.CompilerServices.ConditionalWeakTable<IMethodSymbol, ITypeSymbol>();

        /// <summary>A method's return type; a lambda's, as the delegate type it is given to has it (one inferred says nothing of null itself).</summary>
        private static ITypeSymbol ReturnType(IMethodSymbol m) =>
            m.MethodKind != MethodKind.AnonymousFunction ? m.ReturnType : _lambdaReturns.GetValue(m, static l =>
                l.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is { } at && Compilation?.HoldsTree(at.SyntaxTree) == true &&
                Compilation.ModelOf(at.SyntaxTree).GetTypeInfo(at).ConvertedType is INamedTypeSymbol { DelegateInvokeMethod.ReturnType: { } given } && SymbolEqualityComparer.Default.Equals(given, l.ReturnType) ? given : l.ReturnType);

        /// <summary>A lock's object (readonly, of type object): no state of the kernel's.</summary>
        /// <summary>A field of an object that only the object's own construction writes: a readonly field, or an
        /// auto-property without a setter or with an init one (which an initializer of the new object calls). Not a
        /// member of what EF fills: it writes a row's values into an object it tracks, whatever the member's accessors.</summary>
        public static bool FixedOnceMade(ISymbol s) =>
            s is { IsStatic: false, ContainingType.IsReferenceType: true } &&
            (s is IFieldSymbol { IsReadOnly: true } || s is IPropertySymbol p && (p.SetMethod == null || p.SetMethod.IsInitOnly)) &&
            Ef?.Fills(s.ContainingType) != true;

        public static bool IsLockObject(ISymbol s) => s is IFieldSymbol { IsReadOnly: true } f && (f.Type.SpecialType == SpecialType.System_Object || IsSemaphore(f.Type) || IsLockPrimitive(f.Type));

        /// <summary>A lock of the library's other than a monitor's or a semaphore's: a reader-writer lock, a mutex, a spin lock, C# 13's Lock.</summary>
        public static bool IsLockPrimitive(ITypeSymbol t) => t?.ToDisplayString() is "System.Threading.ReaderWriterLockSlim" or "System.Threading.Mutex" or "System.Threading.SpinLock" or "System.Threading.Lock";

        public static bool IsSemaphore(ITypeSymbol t) => t?.ToDisplayString() == "System.Threading.SemaphoreSlim";

        /// <summary>What runs concurrently (the Engine's analysis: marked, or started alongside), for the run this thread is in.</summary>
        [System.ThreadStatic] public static StartedDelegates Started;

        /// <summary>The [Atomic] fields a method is the step of (it's proved transitive), for the run this thread is in.</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, IEnumerable<IFieldSymbol>> SteppedBy;

        /// <summary>Does an [Invariant] depend on this method (Engine.IsUnderInvariant)? For the run this thread is in.</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, bool> UnderInvariant;

        /// <summary>The flow graphs of the lambdas and local functions (their methods' give them), for the run this thread is in.</summary>
        [System.ThreadStatic] public static Dictionary<IMethodSymbol, Microsoft.CodeAnalysis.FlowAnalysis.ControlFlowGraph> NestedGraphs;

        /// <summary>The locks' levels and what code takes (LockLevels, the Engine's static analysis), for the run this thread is in.</summary>
        [System.ThreadStatic] public static LockLevels Levels;

        /// <summary>The Engine's judgments of a library call without a stub: may it write arrays (MayWriteHeap), fields (WritesFieldsAt)?</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, bool> MayWriteHeap;

        /// <summary>The effects analysis of a lambda: neither it nor what it calls writes a field, an array's element or a variable it captures.</summary>
        [System.ThreadStatic] public static System.Func<IAnonymousFunctionOperation, bool> ChangesNothing;

        /// <summary>A library member whose stub is async (Stream.ReadAsync's): awaited, its contract is of what its task gives.</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, bool> AsyncStub;

        /// <summary>The [Comprehensions] method that defines a library member (Bcl/Linq.cs), or null: what Lowering.Queries reads.</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, IMethodSymbol> QueryOf;

        /// <summary>Is a lambda one of this run's procedures (not a helper's under --only, which the run doesn't translate)?</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, bool> LambdaOfRun;
        [System.ThreadStatic] public static System.Func<Microsoft.CodeAnalysis.Operations.IInvocationOperation, bool> WritesFieldsAt;

        /// <summary>May code that isn't seen call a method: a library, through a delegate or an interface or base class of its own (Engine.CalledUnseen)?</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, bool> CalledUnseen;

        /// <summary>May enumerating this sequence, in the method of this contract, write (StaticChecks.WritesAsEnumerated)?</summary>
        [System.ThreadStatic] public static System.Func<Contract, IOperation, bool> WritesAsEnumerated;

        /// <summary>Which collections a sequence may read as it is enumerated, and which never leave their class.</summary>
        [System.ThreadStatic] public static EnumeratedCollections Enumerated;

        /// <summary>May a library member run the program's code (what it is handed, its receiver)? A stub's call changes what it says, and, where it may, anything.</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, bool> RunsUserCode;
        /// <summary>The program's methods that override or implement a member (the Engine's).</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, IEnumerable<IMethodSymbol>> OverridesOf;
        /// <summary>The program's Entity Framework model (the Engine's), where it references EF Core.</summary>
        [System.ThreadStatic] public static EfModel Ef;

        /// <summary>A query, before it runs: a DbSet, an IQueryable (a reference, read where the query runs).</summary>
        public static bool IsQueryHandle(ITypeSymbol t) =>
            Ef != null && t is INamedTypeSymbol n && n.Arity == 1 &&
            (n.Name == "DbSet" && n.ContainingNamespace?.ToDisplayString() == "Microsoft.EntityFrameworkCore" ||
             n.Name is "IQueryable" or "IOrderedQueryable" && n.ContainingNamespace?.ToDisplayString() == "System.Linq") || IsIncluding(t);

        /// <summary>A query with an Include last, which ThenInclude continues: of the rows of its first type argument.</summary>
        public static bool IsIncluding(ITypeSymbol t) =>
            Ef != null && t is INamedTypeSymbol { Name: "IIncludableQueryable", Arity: 2 } n && n.ContainingNamespace?.ToDisplayString() == "Microsoft.EntityFrameworkCore.Query";

        /// <summary>
        /// A value of the library's the kernel keeps but doesn't compute with (DateTime, a Guid): an int, its ticks' or its
        /// bits' stand-in, which a field holds, a parameter takes, a call gives, and an EF concurrency token is compared by;
        /// its operators and members are the library's (not translated yet, but what calls give it, and a Guid's ==).
        /// </summary>
        public static bool IsOpaqueValue(ITypeSymbol t) =>
            t?.ToDisplayString() is "System.DateTime" or "System.TimeSpan" or "System.DateOnly" or "System.TimeOnly" or "System.Threading.Tasks.ValueTask" or "System.Guid" or "System.DateTimeOffset";

        /// <summary>A Guid: an id, of which == is all there is (an int each, one per value).</summary>
        public static bool IsOpaqueId(ITypeSymbol t) => t?.ToDisplayString() == "System.Guid";

        /// <summary>
        /// Is a value of this type equal (Equals) to exactly those that are one value to the kernel? By the type's
        /// structure: a number's, a date's, an id's, a reference's compared as one; a nullable, a tuple, a record or a
        /// record struct of such. Not a string (its content), a float (the zeros), what may have an Equals of its own.
        /// </summary>
        public static bool ValueIsEquality(ITypeSymbol t, HashSet<string> seen = null) =>
            t != null && !(t is ITypeParameterSymbol) && (
            Scalar(t) || IsDecimal(t) || IsOpaqueElement(t) || IsArray(t) || IsMultiArray(t) || IsCollection(t) || IsGivenTask(t) ||
            IsNullableValue(t) && ValueIsEquality(Underlying(t), seen) ||
            t.IsValueType && IsTuple(t) && PartsOf(t).All(p => ValueIsEquality(p, seen)) ||
            IsStruct(t) && (HasStructEquality(t, seen) || HasDefaultEquality(t) && StructFields((INamedTypeSymbol)t).All(f => Scalar(f.Type))) ||
            IsData(t) && Data.HasValueEquality((INamedTypeSymbol)t, seen) ||
            (IsClass(t) || t.TypeKind == TypeKind.Interface && t.DeclaringSyntaxReferences.Length > 0) && !CustomEquality(t));

        /// <summary>
        /// Is a value of this type made of parts: a tuple or a struct, a nullable of one, or a record with such a field? Two
        /// of equal parts are one value, which the kernel isn't told of them (no axiom says each is what its parts make), so
        /// they are compared part by part.
        /// </summary>
        public static bool HasParts(ITypeSymbol t, HashSet<string> seen = null)
        {
            if (t == null || IsBoxElement(t))
            {
                return false;
            }
            if (IsNullableValue(t))
            {
                return HasParts(Underlying(t), seen);
            }
            if (t.IsValueType && IsTuple(t) || IsStruct(t))
            {
                return true;
            }
            seen ??= new HashSet<string>();
            return IsData(t) && seen.Add(t.ToDisplayString()) && Data.KnownCases(DataTypes.Def((INamedTypeSymbol)t)).Any(c => Data.Fields(c).Any(f => HasParts(f.Type, seen)));
        }

        /// <summary>A struct that is no record and writes no Equals: ValueType's, of its fields (or of their bits: a float's, a decimal's scale).</summary>
        private static bool HasDefaultEquality(ITypeSymbol t) => t is INamedTypeSymbol { IsRecord: false } n && !WritesEquals(n);

        private static bool WritesEquals(INamedTypeSymbol n) => n.GetMembers("Equals").OfType<IMethodSymbol>().Any(m => !m.IsImplicitlyDeclared && m.Parameters.Length == 1);

        /// <summary>
        /// A record struct of the subset whose synthesized == is its representation's: each field compared as its value
        /// (scalars, DateTime's ticks, Guids, data of value equality, such record structs), the struct one value of them.
        /// </summary>
        public static bool HasStructEquality(ITypeSymbol t, HashSet<string> seen = null) =>
            t is INamedTypeSymbol { IsRecord: true, TypeKind: TypeKind.Struct } n && IsStruct(n) &&
            !n.GetMembers("Equals").OfType<IMethodSymbol>().Any(m => !m.IsImplicitlyDeclared && m.Parameters.Length == 1 && SymbolEqualityComparer.Default.Equals(m.Parameters[0].Type, n)) &&
            StructFields(n).All(f => ValueIsEquality(f.Type, seen));

        /// <summary>A DateTime or a TimeSpan: the int the kernel keeps is its Ticks, which its ==, &lt; and the rest compare.</summary>
        public static bool IsOpaqueTicks(ITypeSymbol t) => t?.ToDisplayString() is "System.DateTime" or "System.TimeSpan" or "System.DateOnly" or "System.TimeOnly";

        /// <summary>An EF context factory (IDbContextFactory&lt;C&gt;, of a context of the program's): a reference, whose CreateDbContext Lowering.EfTracker reads.</summary>
        public static bool IsEfFactory(ITypeSymbol t) =>
            Ef != null && t is INamedTypeSymbol { Name: "IDbContextFactory", Arity: 1 } n && n.ContainingNamespace?.ToDisplayString() == "Microsoft.EntityFrameworkCore" && IsContext(n.TypeArguments[0]);

        /// <summary>An EF transaction (IDbContextTransaction): a reference, whose operations Lowering.EfTracker reads.</summary>
        public static bool IsEfTransaction(ITypeSymbol t) =>
            Ef != null && t is INamedTypeSymbol { Name: "IDbContextTransaction" } n && n.ContainingNamespace?.ToDisplayString() == "Microsoft.EntityFrameworkCore.Storage";

        /// <summary>A context of the program's: a class derived from DbContext.</summary>
        public static bool IsContext(ITypeSymbol t) => Ef != null && t?.DeclaringSyntaxReferences.Length > 0 && Ef.IsContextType(t);
        /// <summary>The Engine's effects of a library member with a stub: the fields it writes, reads, and whether it may use arrays.</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, IEnumerable<ISymbol>> FieldWrites, FieldReads;
        [System.ThreadStatic] public static System.Func<IMethodSymbol, bool> MayTouchArrays;
        /// <summary>When a type is initialized, and by what code.</summary>
        [System.ThreadStatic] public static StaticInitialization Statics;
        /// <summary>What code does to the program's fields.</summary>
        [System.ThreadStatic] public static FieldEffects Fields;
        /// <summary>CsVerify's effects analysis of a method: the fields it (or what it calls) writes, and whether it may write any.</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, (IEnumerable<ISymbol> fields, bool all)> FieldEffectsOf;
        /// <summary>The same, less what the members the kernel has a model of (those the predicate holds of) write.</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, System.Func<IMethodSymbol, bool>, bool, (IEnumerable<ISymbol> fields, bool all)> FieldEffectsBut;
        /// <summary>May a value of this type's ToString change something of the program's (the Engine's effects analysis)?</summary>
        /// <summary>The members a body runs, those it doesn't name among them (FieldEffects.Calls).</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, IEnumerable<IMethodSymbol>> CallsOf;

        [System.ThreadStatic] public static System.Func<ITypeSymbol, bool> StringOfWrites, HandsOver, LibraryRuns;

        /// <summary>A function of the state, which takes every map of it (BoogieTranslator.TakesState).</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, bool> WholeStateFunction;

        /// <summary>May a member's value depend on state in no object of the program's (FieldEffects.ReadsOutsideObjects), and all it runs of the program's.</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, bool> ReadsOutsideObjects;

        /// <summary>May a member's value depend on a static field, a readonly one's too (which its type's initialization sets)?</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, bool> ReadsStatics;
        [System.ThreadStatic] public static System.Func<IMethodSymbol, IReadOnlyList<IMethodSymbol>> RunsOf;
        /// <summary>The semantic model of a tree of the program's (the Engine's, made once).</summary>
        [System.ThreadStatic] public static System.Func<SyntaxTree, SemanticModel> TreeModel;
        /// <summary>The fields of the new object a constructor sets (which FieldEffectsOf leaves out).</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, IEnumerable<ISymbol>> SelfWritesOf;

        /// <summary>An object of a library class the program has no model of (Random, TextWriter): a reference, whose members are library calls.</summary>
        public static bool IsLibraryObject(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Class } n && n.DeclaringSyntaxReferences.Length == 0 && n.SpecialType == SpecialType.None &&
            n.ContainingNamespace?.ToDisplayString() is string ns && ns != SpecSymbols.Namespace && !ns.StartsWith("CsVerify") && !ModeledOtherwise(n);

        /// <summary>The stub that gives a library's member its contract, and whether a library's struct has a stub class (ContractStubs').</summary>
        [System.ThreadStatic] public static System.Func<IMethodSymbol, IMethodSymbol> StubOf;
        [System.ThreadStatic] public static System.Func<INamedTypeSymbol, bool> StubbedStruct;

        /// <summary>
        /// A struct of a library's that the program has a stub class for, or one not generic: a value of which the kernel
        /// knows what the stubs say, if anything (EventId, TransactionOptions). Its members are the library's, whose stubs are functions of the value (its models), of it and the state
        /// (a [Pure] member, as it may hold an object's reference), or calls, which give a new value where @this is by ref.
        /// </summary>
        public static bool IsLibraryStruct(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Struct } n && n.DeclaringSyntaxReferences.Length == 0 && (StubbedStruct?.Invoke(n) == true || UnstubbedStruct(n)) &&
            !IsOpaqueValue(n) && !IsToken(n) && !IsPair(n) && !IsMemValue(n) && !IsGivenTask(n) && !IsCollection(n) && n.ContainingNamespace?.ToDisplayString().StartsWith("CsVerify") != true &&
            n.OriginalDefinition.TypeParameters.Zip(n.TypeArguments).All(x => Instantiates(x.First, x.Second) || IsQuiet(x.Second));

        /// <summary>A library's struct on its own: not a number or another of C#'s own, not generic, not on the stack alone, not an enumerator or an awaiter.</summary>
        private static bool UnstubbedStruct(INamedTypeSymbol n) =>
            n.SpecialType == SpecialType.None && n.Arity == 0 && n.ContainingType == null && !n.IsRefLikeType && !n.IsTupleType && !Scalar(n) && !IsFloating(n) && !IsDecimal(n) &&
            n.ContainingNamespace?.ToDisplayString() is not ("System.Threading" or "System.Threading.Tasks" or "System.Runtime.CompilerServices");

        /// <summary>
        /// The constructor of a library object, called for the object it makes by its stub's contract: a procedure that
        /// gives a new object, as a collection's constructor is (and not one run on an object made before it). A
        /// library struct's likewise, but that what it gives is a value, not new.
        /// </summary>
        public static bool MakesLibraryObject(IMethodSymbol m) =>
            m.MethodKind == MethodKind.Constructor && !m.IsStatic && m.DeclaringSyntaxReferences.Length == 0 && (IsLibraryObject(m.ContainingType) || IsLibraryStruct(m.ContainingType));

        /// <summary>
        /// A library's interface, not generic, the kernel has no model of (IServiceProvider, an interface of a referenced
        /// project): a reference, whose members are library calls that may run the program's code (its implementations).
        /// </summary>
        public static bool IsLibraryInterface(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Interface } n && n.DeclaringSyntaxReferences.Length == 0 &&
            n.ContainingNamespace?.ToDisplayString() is string ns && !ns.StartsWith("CsVerify") && !ns.StartsWith("System.Collections") && !ns.StartsWith("System.Linq") &&
            // (a generic one of a library outside System, ILogger<T>: its type arguments say nothing of what it is)
            (!n.IsGenericType || ns != "System" && !ns.StartsWith("System.") && !ns.StartsWith("Microsoft.EntityFrameworkCore")) &&
            !IsEfTransaction(n) || IsDictionaryInterface(t);

        /// <summary>
        /// IReadOnlyDictionary, or IDictionary, of the subset's keys and values. A call on an IDictionary may change what
        /// is behind it, a dictionary the kernel models: it may write anything (FieldEffects.HandsOver).
        /// </summary>
        public static bool IsDictionaryInterface(ITypeSymbol t) =>
            IsReadOnlyDictionary(t) ||
            t is INamedTypeSymbol { TypeKind: TypeKind.Interface, Arity: 2, Name: "IDictionary" } d && d.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic" &&
            d.TypeArguments.All(InSubset);

        /// <summary>
        /// IReadOnlyDictionary of the subset's keys and values: a reference to something that maps keys, which its members
        /// read and none of them changes. What it maps isn't modeled behind the interface: its members are library calls.
        /// </summary>
        public static bool IsReadOnlyDictionary(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Interface, Arity: 2, Name: "IReadOnlyDictionary" } d && d.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic" &&
            d.TypeArguments.All(InSubset);

        /// <summary>
        /// A member of an object whose state the kernel has no model of (a library object, a library's interface): where
        /// its contract is [Pure], a function of its receiver, its arguments and the state (as Dafny's function without
        /// a body is of the heap).
        /// </summary>
        public static bool ReadsState(IMethodSymbol m) =>
            m != null && !m.IsStatic && !m.IsGenericMethod && m.DeclaringSyntaxReferences.Length == 0 && m.MethodKind is MethodKind.Ordinary or MethodKind.PropertyGet &&
            m.ContainingType is INamedTypeSymbol t && (t.TypeKind == TypeKind.Interface && t.DeclaringSyntaxReferences.Length == 0 || IsLibraryObject(t) || IsLibraryStruct(t)) &&
            !IfcReads(m.AssociatedSymbol as IPropertySymbol);

        /// <summary>
        /// A library member that is one procedure or function per construction of its type (not one for all its type's
        /// arguments): a collection's, and one that reads the state, whose contract names that type's state functions.
        /// </summary>
        public static bool PerConstruction(IMethodSymbol m) => IsCollection(m.ContainingType) || ReadsState(m) || IsQuiet(m);

        /// <summary>
        /// A library's member with type parameters, its class's or its own (Lazy&lt;T&gt;'s Value, Volatile.Read&lt;T&gt;):
        /// one procedure for all their arguments, their values boxes, as a generic member of the program's is. Not an
        /// interface's, one object of which may implement it for several arguments, each its own way.
        /// </summary>
        public static bool IsGenericLibraryMember(IMethodSymbol m) =>
            m != null && m.DeclaringSyntaxReferences.Length == 0 &&
            (m.IsGenericMethod || m.ContainingType is INamedTypeSymbol { IsGenericType: true, TypeKind: not TypeKind.Interface } t && !IsCollection(t));

        /// <summary>
        /// Type parameters whose values run no code of the program's (an int's, a string's): they stand for the type
        /// arguments of a generic library member called with such ones (Quiet).
        /// </summary>
        private static readonly INamedTypeSymbol QuietParameters = Microsoft.CodeAnalysis.CSharp.CSharpCompilation.Create("CsVerify.Quiet", new[]
        {
            Microsoft.CodeAnalysis.CSharp.CSharpSyntaxTree.ParseText("class Quiet<" + string.Join(", ", Enumerable.Range(0, 16).Select(k => "Quiet" + k)) + "> { }"),
        }).GetTypeByMetadataName("Quiet`16");

        /// <summary>Is a type parameter one of those that stand for types which run no code of the program's?</summary>
        public static bool IsQuiet(ITypeSymbol t) => t is ITypeParameterSymbol p && SymbolEqualityComparer.Default.Equals(p.ContainingSymbol, QuietParameters);

        /// <summary>Is a member a generic library one, of the parameters that stand for types which run no code of the program's?</summary>
        public static bool IsQuiet(IMethodSymbol m) => m.TypeArguments.Any(IsQuiet) || m.ContainingType?.TypeArguments.Any(IsQuiet) == true;

        /// <summary>
        /// A generic library member as called here, where what it is given runs no code of the program's: the member of
        /// the parameters that stand for such types, a procedure of its own, which may change only what its stub says
        /// (the definition's, whose T may be anything, may change anything). Null where it isn't so, or isn't known.
        /// </summary>
        public static IMethodSymbol Quiet(IMethodSymbol m)
        {
            var definition = m.OriginalDefinition;
            var type = definition.ContainingType;
            if (RunsUserCode == null || MayWriteHeap == null || RunsUserCode(m) || type.ContainingType is { IsGenericType: true } || TypeParametersOf(m).Length > 16 || !TypeParametersOf(m).All(IsTypeParameter))
            {
                return null;
            }
            var of = type.TypeParameters.Length == 0 ? type : type.Construct(QuietParameters.TypeParameters.Take(type.TypeParameters.Length).ToArray<ITypeSymbol>());
            var quiet = of.GetMembers(m.Name).OfType<IMethodSymbol>().First(x => SymbolEqualityComparer.Default.Equals(x.OriginalDefinition, definition));
            if (definition.TypeParameters.Length > 0)
            {
                quiet = quiet.Construct(QuietParameters.TypeParameters.Skip(type.TypeParameters.Length).Take(definition.TypeParameters.Length).ToArray<ITypeSymbol>());
            }
            return MayWriteHeap(m) == MayWriteHeap(quiet) && !RunsUserCode(quiet) ? quiet : null;
        }

        /// <summary>
        /// A state function of a generic library class's object, as one function for all its type's arguments whose values
        /// box (the object, which it is given, is of one of them); of any other argument (a double), one of its own.
        /// </summary>
        public static IMethodSymbol OfAnyArguments(IMethodSymbol m)
        {
            if (!(m.ContainingType is INamedTypeSymbol { IsGenericType: true, TypeKind: not TypeKind.Interface } t) || !(IsLibraryObject(t) || IsLibraryStruct(t)))
            {
                return m;
            }
            var definition = t.OriginalDefinition;
            var args = definition.TypeParameters.Zip(t.TypeArguments, (p, a) => Instantiates(p, a) || IsQuiet(a) ? p : a).ToArray();
            return args.All(a => a is ITypeParameterSymbol p && SymbolEqualityComparer.Default.Equals(p.ContainingSymbol, definition))
                ? m.OriginalDefinition
                : definition.Construct(args).GetMembers(m.Name).OfType<IMethodSymbol>().First(x => SymbolEqualityComparer.Default.Equals(x.OriginalDefinition, m.OriginalDefinition));
        }

        /// <summary>Does a type have a type parameter in it (List&lt;T&gt;, T[], (T, int))?</summary>
        public static bool HasTypeParameter(ITypeSymbol t) =>
            t switch
            {
                ITypeParameterSymbol => true,
                IArrayTypeSymbol a => HasTypeParameter(a.ElementType),
                INamedTypeSymbol n => n.TypeArguments.Any(HasTypeParameter) || HasTypeParameter(n.ContainingType),
                _ => false,
            };

        /// <summary>
        /// The type arguments a generic library function without a receiver is called with, an integer each, which it is a
        /// function of too: a Has&lt;int&gt;() says nothing of a Has&lt;string&gt;(). In generic code a type parameter's is not
        /// known: a number of which nothing is said ($openType), which what is proved of the code is then proved for.
        /// It is another at each instantiation, so only what stays in the code may speak of it (openTypes), not what
        /// its callers read (its contract, a function's definition): there, NotTranslated.
        /// </summary>
        public static KExpr[] TypeTags(IMethodSymbol m, bool openTypes = false) =>
            TypeParametersOf(m).Length == 0 || !m.IsStatic ? new KExpr[0]
            : (m.ContainingType.TypeArguments.Concat(m.TypeArguments)).Select(a => !HasTypeParameter(a) ? Tag(TypeKey(a))
                : openTypes ? new KOp("$openType", Tag(string.Join("|", OpenIn(a).Select(p => p.ContainingSymbol.GetDocumentationCommentId() ?? p.ContainingSymbol.ToDisplayString()).Distinct()) + "|" + TypeKey(a)))
                : throw new NotTranslated($"a call of '{m.Name}', a [Pure] generic member of a library's, with a type parameter ({a.ToDisplayString()}) as its type argument, but in the code of a method that is not [Pure] and what it asserts")).ToArray();

        /// <summary>
        /// May a [Pure] generic member of the program's give one value for a type argument and another for another, of the
        /// same boxes? Its function is one for all of them, so what it gives is then no function of its arguments: it
        /// asks what T is (typeof(T), x is int), or calls what does (a library's Has&lt;T&gt;(), a member such as this);
        /// or its T is in no parameter's type, and it is [Trusted] or makes a value of it.
        /// </summary>
        public static bool AsksItsType(IMethodSymbol m, bool trusted)
        {
            m = m.OriginalDefinition;
            var own = TypeParametersOf(m);
            if (own.Length == 0 || m.DeclaringSyntaxReferences.Length == 0)
            {
                return false;
            }
            var known = m.Parameters.SelectMany(p => OpenIn(p.Type)).Concat(m.IsStatic ? new ITypeParameterSymbol[0] : m.ContainingType.TypeParameters).ToHashSet<ISymbol>(SymbolEqualityComparer.Default);
            bool given = own.All(known.Contains);
            if (trusted && !given)
            {
                return true;
            }
            _asked ??= new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            if (!_asked.Add(m))
            {
                return false;
            }
            try
            {
                foreach (var node in m.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).Select(d => d is Microsoft.CodeAnalysis.CSharp.Syntax.ArrowExpressionClauseSyntax or Microsoft.CodeAnalysis.CSharp.Syntax.BaseMethodDeclarationSyntax or Microsoft.CodeAnalysis.CSharp.Syntax.AccessorDeclarationSyntax ? d : d.Parent ?? d).SelectMany(d => d.DescendantNodes()))
                {
                    if (!(node is Microsoft.CodeAnalysis.CSharp.Syntax.ExpressionSyntax or Microsoft.CodeAnalysis.CSharp.Syntax.PatternSyntax))
                    {
                        continue;
                    }
                    var model = Compilation.ModelOf(node.SyntaxTree);
                    switch (model.GetOperation(node))
                    {
                        case Microsoft.CodeAnalysis.Operations.ITypeOfOperation t when HasTypeParameter(t.TypeOperand):
                        case Microsoft.CodeAnalysis.Operations.IIsTypeOperation i when AsksOf(i.ValueOperand, i.TypeOperand):
                        case Microsoft.CodeAnalysis.Operations.IPatternOperation { InputType: ITypeParameterSymbol } and not Microsoft.CodeAnalysis.Operations.IConstantPatternOperation:
                        case Microsoft.CodeAnalysis.Operations.IDeclarationPatternOperation { MatchedType: { } matched, InputType: { } input } when Opens(matched, input):
                        case Microsoft.CodeAnalysis.Operations.ITypePatternOperation { MatchedType: var type, InputType: var from } when Opens(type, from):
                        case Microsoft.CodeAnalysis.Operations.IDefaultValueOperation d when !given && HasTypeParameter(d.Type):
                        case Microsoft.CodeAnalysis.Operations.IInvocationOperation { TargetMethod: var called } when Asks(called):
                        case Microsoft.CodeAnalysis.Operations.IPropertyReferenceOperation { Property.GetMethod: { } getter } when Asks(getter):
                            return true;
                    }
                }
                return false;
            }
            finally
            {
                _asked.Remove(m);
            }

            // (a T's value of a type, or a value of a type with a T that its own doesn't have: o is List<T>. Not which case
            // of an Option<T> a value of one is)
            static bool AsksOf(IOperation value, ITypeSymbol type) =>
                (value is Microsoft.CodeAnalysis.Operations.IConversionOperation { IsImplicit: true } c ? c.Operand : value).Type is var of && (of is ITypeParameterSymbol || Opens(type, of));

            static bool Opens(ITypeSymbol type, ITypeSymbol from) => OpenIn(type).Any(p => from == null || !OpenIn(from).Contains(p, SymbolEqualityComparer.Default));

            static bool Asks(IMethodSymbol called) =>
                called.IsStatic && called.ContainingType.TypeArguments.Concat(called.TypeArguments).Any(HasTypeParameter) &&
                (called.DeclaringSyntaxReferences.Length == 0 ? !SpecSymbols.IsSpecClass(called.ContainingType) && called.ContainingNamespace?.ToDisplayString().StartsWith("CsVerify") != true && StubOf?.Invoke(called) != null
                    : AsksItsType(called, SpecSymbols.IsTrusted(called.OriginalDefinition)));
        }

        [System.ThreadStatic] private static HashSet<ISymbol> _asked;

        private static string TypeKey(ITypeSymbol a) => a.WithNullableAnnotation(NullableAnnotation.NotAnnotated).ToDisplayString(SymbolDisplayFormat.FullyQualifiedFormat) + "," + a.ContainingAssembly?.Name;

        /// <summary>A name as a number of its own.</summary>
        private static KExpr Tag(string name) => Number(new BigInteger(System.Security.Cryptography.SHA256.HashData(Encoding.UTF8.GetBytes(name)).Take(15).Append((byte)0).ToArray()));

        private static IEnumerable<ITypeParameterSymbol> OpenIn(ITypeSymbol t) => t switch
        {
            ITypeParameterSymbol p => new[] { p },
            IArrayTypeSymbol a => OpenIn(a.ElementType),
            INamedTypeSymbol n => n.TypeArguments.SelectMany(OpenIn).Concat(n.ContainingType == null ? Enumerable.Empty<ITypeParameterSymbol>() : OpenIn(n.ContainingType)),
            _ => Enumerable.Empty<ITypeParameterSymbol>(),
        };

        /// <summary>A library struct's default value: one of its own, of which nothing is known but that it is a value (never null).</summary>
        public static KExpr LibraryStructDefault(ITypeSymbol t) => new KOp("$defaultOf", Tag(TypeKey(t.OriginalDefinition)));

        /// <summary>A static library member's type parameters, its class's and its own.</summary>
        public static ITypeParameterSymbol[] TypeParametersOf(IMethodSymbol m) =>
            m.OriginalDefinition.ContainingType.TypeParameters.Concat(m.OriginalDefinition.TypeParameters).ToArray();

        /// <summary>A collection interface's Count or element: the kernel has a model of these (IfcRead).</summary>
        public static bool IfcReads(IPropertySymbol p) =>
            p != null && IsCollectionInterface(p.ContainingType) && (p.Name == "Count" && p.Parameters.Length == 0 || p.IsIndexer && p.Parameters.Length == 1);

        /// <summary>A library class the kernel models another way: a collection (or a generic one of System.Collections.Generic), an exception, a delegate, a string, a task, a semaphore.</summary>
        private static bool ModeledOtherwise(INamedTypeSymbol n) =>
            IsCollection(n) || IsException(n) || IsDelegate(n) || IsString(n) || IsGivenTask(n) || IsTaskLike(n) || IsSemaphore(n) || CollectionKind(n) != null ||
            n.IsGenericType && n.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic";

        /// <summary>The program has ownership trees ([Owns] fields): each object's tree root is the ghost map $root.</summary>
        [System.ThreadStatic] public static bool Trees;

        /// <summary>
        /// The program makes Guids (it names Guid.NewGuid), for the run this thread is in. A Guid is then allocated as
        /// an object is: its id is one ($guid.obj), allocated where there is such a Guid, and Guid.NewGuid allocates
        /// a new one's. So a new Guid is none there was (Spec.Fresh of it), as a new object is none.
        /// </summary>
        [System.ThreadStatic] public static bool FreshGuids;

        public const string GuidObject = "$guid.obj";

        /// <summary>A Guid in hand is one there is: Guid.Empty, or one whose object is allocated.</summary>
        public static KExpr GuidThere(KExpr g) => OrElse(Eq(g, KLit.Zero), Sel(AllocMap, new KOp(GuidObject, g)));

        /// <summary>
        /// Each Guid a value of the type holds is one there is (GuidThere): a Guid, a nullable one that has a value,
        /// those in a struct's fields or a tuple's items at any depth. An object such a part is, is null or allocated.
        /// </summary>
        public static IEnumerable<KExpr> GuidsThere(KExpr v, ITypeSymbol t, int depth = 0)
        {
            if (IsOpaqueId(t))
            {
                yield return GuidThere(v);
            }
            else if (IsNullableValue(t) && IsOpaqueId(Underlying(t)))
            {
                yield return Implies(NotNull(v), GuidThere(NullableValue(v, t)));
            }
            else if (depth > 0 && IsRef(t))
            {
                yield return OrElse(Eq(v, KLit.Null), Sel(AllocMap, v));
            }
            else if (depth <= 8 && (IsStruct(t) || IsTuple(t)))
            {
                var parts = PartsOf(t);
                for (int k = 0; k < parts.Count; k++)
                {
                    foreach (var inner in GuidsThere(TupleItem(v, t, k), parts[k], depth + 1))
                    {
                        yield return inner;
                    }
                }
            }
        }

        /// <summary>The locks of the program (LockGuards: what guards what, the locks' invariants), for the run this thread is in.</summary>
        [System.ThreadStatic] public static LockGuards Locks;

        /// <summary>System.Array: an array, whose elements' type isn't known here. It is an object, of which nothing is known but that it is one.</summary>
        public static bool IsSomeArray(ITypeSymbol t) => t?.SpecialType == SpecialType.System_Array;

        /// <summary>An IEnumerable&lt;T&gt; of a type parameter whose values are references.</summary>
        public static bool IsSequenceOfParameter(ITypeSymbol t) =>
            t is INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Collections_Generic_IEnumerable_T } n && IsRefParameter(n.TypeArguments[0]);

        /// <summary>An array of such a type parameter.</summary>
        public static bool IsArrayOfParameter(ITypeSymbol t) => t is IArrayTypeSymbol { IsSZArray: true } a && IsRefParameter(a.ElementType);

        public static bool IsRef(ITypeSymbol t) => t is IDynamicTypeSymbol || IsArray(t) || IsMultiArray(t) || IsClass(t) || IsSealedValue(t) || IsInterface(t) || IsRefParameter(t) || IsCollection(t) || IsCollectionInterface(t) || IsLibraryObject(t) || IsLibraryInterface(t) || IsSequence(t) || IsGenericCollection(t) || t?.SpecialType is SpecialType.System_Object or SpecialType.System_Array;

        /// <summary>
        /// An array, a sequence or a collection interface of a type parameter (a params T[], an IReadOnlyList&lt;T&gt;
        /// field of a generic record): a reference. Generic code reads its elements as boxes (IsBoxCollection); where
        /// T is known, the caller's type reads it.
        /// </summary>
        public static bool IsGenericCollection(ITypeSymbol t) =>
            t is IArrayTypeSymbol { IsSZArray: true, ElementType: ITypeParameterSymbol } ||
            t is INamedTypeSymbol { TypeKind: TypeKind.Interface, Arity: 1 } n && n.TypeArguments[0] is ITypeParameterSymbol && n.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic" &&
            n.Name is "IList" or "IReadOnlyList" or "ICollection" or "IReadOnlyCollection" or "IEnumerable";

        /// <summary>
        /// An IEnumerable&lt;T&gt; of the subset's values: a reference, nothing known of what it gives where it isn't a LINQ
        /// query read where it's made (Lowering.Linq), so that what a lambda gives a SelectMany, or a group, can be one.
        /// A sort's IOrderedEnumerable&lt;T&gt; is one: an IEnumerable&lt;T&gt; that a ThenBy can sort on.
        /// </summary>
        public static bool IsSequence(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Interface, Arity: 1 } n &&
            (n.Name == "IEnumerable" && n.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic" ||
             n.Name == "IOrderedEnumerable" && n.ContainingNamespace?.ToDisplayString() == "System.Linq") &&
            // (a reference, of whatever values of the subset: nothing is read of them but by a query, which reads each as its type's)
            (IsAnyValue(n.TypeArguments[0]) && !(n.TypeArguments[0] is ITypeParameterSymbol) || IsBoxElement(n.TypeArguments[0]));

        /// <summary>
        /// A collection's interface (IList, IReadOnlyList, ICollection, IReadOnlyCollection) of the subset's values, or of
        /// data values, as a List's may be (never compared: Lowering refuses Contains, IndexOf and Remove of them).
        /// </summary>
        public static bool IsCollectionInterface(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Interface, Arity: 1 } n && n.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic" &&
            n.Name is "IList" or "IReadOnlyList" or "ICollection" or "IReadOnlyCollection" or "IReadOnlySet" or "ISet" &&
            (IsAnyValue(n.TypeArguments[0]) && !(n.TypeArguments[0] is ITypeParameterSymbol) ||
             // (of a method's type parameter: generic code reads it as boxes, by what the object is)
             IsBoxElement(n.TypeArguments[0]) && n.Name is "IList" or "IReadOnlyList" or "ICollection" or "IReadOnlyCollection");

        /// <summary>
        /// A Guid, a DateTime or a TimeSpan in a collection: the integer the kernel keeps for it (an id, its ticks), which
        /// the collection compares as it is. Its kind is Value: an integer of no C# integer type's range.
        /// </summary>
        public static bool IsOpaqueElement(ITypeSymbol t) => IsOpaqueId(t) || IsOpaqueTicks(t);

        /// <summary>
        /// A DateTimeOffset: an integer the kernel keeps for it, of which it knows no more. Two that are equal (one instant)
        /// may differ in their offset, so what == and Equals say of two isn't what their integers say.
        /// </summary>
        public static bool IsInstant(ITypeSymbol t) => t?.ToDisplayString() == "System.DateTimeOffset";

        /// <summary>
        /// A record struct a collection may compare (a dictionary's key, a set's member, a typed id): its synthesized
        /// equality is its value's, and a struct's value is one reference, so the collection compares it as it is.
        /// </summary>
        public static bool IsComparedStruct(ITypeSymbol t) => IsStruct(t) && ValueIsEquality(t);

        /// <summary>The program's own classes or structs that implement a collection interface: then a read through it is unknown at each read.</summary>
        public static bool ImplementedHere(INamedTypeSymbol ifc)
        {
            if (Compilation == null)
            {
                return true;
            }
            if (!_implemented.TryGetValue(Compilation, out var set))
            {
                set = new HashSet<string>();
                CollectImplemented(Compilation.Assembly.GlobalNamespace, set);
                _implemented.Add(Compilation, set);
            }
            return set.Contains(ifc.OriginalDefinition.ToDisplayString());
        }

        private static void CollectImplemented(INamespaceOrTypeSymbol ns, HashSet<string> set)
        {
            foreach (var m in ns.GetMembers())
            {
                if (m is INamespaceSymbol sub)
                {
                    CollectImplemented(sub, set);
                }
                else if (m is INamedTypeSymbol nt && nt.DeclaringSyntaxReferences.Length > 0)
                {
                    foreach (var i in nt.AllInterfaces)
                    {
                        set.Add(i.OriginalDefinition.ToDisplayString());
                    }
                    CollectImplemented(nt, set);
                }
            }
        }
        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Compilation, HashSet<string>> _implemented = new System.Runtime.CompilerServices.ConditionalWeakTable<Compilation, HashSet<string>>();

        /// <summary>A collection interface's Count or element, as an expression: an array's, a modeled collection's (Size, Items), or the state's.</summary>
        public static KExpr IfcRead(KExpr x, KExpr index, ITypeSymbol element)
        {
            var list = (INamedTypeSymbol)Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(element);
            var kind = Kind(element);
            if (index == null)
            {
                return Ite(new KOp("$arr", x), Length(x), Ite(new KOp("$coll", x), Sel(SizeMap, x), new KOp("$ocount", x, new KOp("$state"))));
            }
            var other = Ite(new KOp("$seq", x), FromItem(Sel(ModelOf("Items", list).Name, x, index), element), new KOp("$oitem." + kind, x, index, new KOp("$state")));
            // (an array of Guids has no element map: what it holds is the state's, as any other object's)
            return IsOpaqueKind(kind) && !BoxStored(element) ? other : Ite(new KOp("$arr", x), FromItem(Sel(Elements((IArrayTypeSymbol)Compilation.CreateArrayTypeSymbol(element)), x, index), element), other);
        }

        /// <summary>The BCL collections whose contents CsVerify.Bcl's models are (their stub contracts speak of them).</summary>
        private static readonly string[] Collections =
        {
            "System.Collections.Generic.List<T>", "System.Collections.Generic.Dictionary<TKey, TValue>",
            "System.Collections.Generic.HashSet<T>", "System.Collections.Generic.Stack<T>", "System.Collections.Generic.Queue<T>",
        };

        /// <summary>The modeled collections' definitions.</summary>
        public static IEnumerable<INamedTypeSymbol> ModeledCollections() =>
            Collections.Select(c => Compilation?.GetTypeByMetadataName(c.Substring(0, c.IndexOf('<')) + "`" + (c.Count(x => x == ',') + 1))).Where(t => t != null);

        /// <summary>The collection's kind: List, Dictionary, HashSet, Stack, Queue (null: not one).</summary>
        public static string CollectionKind(ITypeSymbol t) =>
            t is INamedTypeSymbol n && n.IsGenericType && Collections.Contains(n.OriginalDefinition.ToDisplayString()) ? n.Name :
            // (a builder, its length its model; a writer, of no model: their members' stubs as a list's are)
            t is INamedTypeSymbol { IsGenericType: false } b && b.ToDisplayString() is "System.Text.StringBuilder" or "System.IO.TextWriter" ? b.Name : null;

        /// <summary>
        /// What an object of a type is behind a collection interface: an array ("$arr"); a modeled collection whose Items
        /// are its elements in the order they are enumerated ("$seq", a list, a queue); one that enumerates its elements
        /// otherwise ("$coll": a stack, a set, a dictionary), of which its Count is known, and its elements are the state's;
        /// null of another.
        /// </summary>
        public static string KindBehind(ITypeSymbol t) => IsArray(t) ? "$arr" : !IsCollection(t) ? null : CollectionKind(t) is "List" or "Queue" ? "$seq" : "$coll";

        /// <summary>That an object is of its type's kind behind an interface, and of no other.</summary>
        public static KExpr OfKind(KExpr x, ITypeSymbol t) => KindBehind(t) is "$coll" ? AndAlso(new KOp("$coll", x), Not(new KOp("$seq", x))) : new KOp(KindBehind(t), x);

        /// <summary>A class no array and no modeled collection is an instance of: it derives from none of them, and none of them from it.</summary>
        public static bool IsNoCollection(ITypeSymbol t)
        {
            static IEnumerable<ITypeSymbol> Bases(ITypeSymbol of)
            {
                for (var b = of; b != null; b = b.BaseType)
                {
                    yield return b.OriginalDefinition;
                }
            }
            var modeled = ModeledCollections().Concat(new[] { "System.Text.StringBuilder", "System.IO.TextWriter", "System.Array" }.Select(n => Compilation?.GetTypeByMetadataName(n)).Where(c => c != null));
            return t.TypeKind == TypeKind.Class && !Bases(t).Any(b => CollectionKind(b) != null) &&
                !modeled.SelectMany(Bases).Contains(t.OriginalDefinition, SymbolEqualityComparer.Default);
        }

        /// <summary>
        /// A collection of any values: an object, its contents its models. A dictionary's keys and a set's members are
        /// compared as their type's Equals does (Keyed).
        /// </summary>
        public static bool IsCollection(ITypeSymbol t) =>
            CollectionKind(t) is string kind && ((INamedTypeSymbol)t).TypeArguments.Select((a, i) =>
                // (a type parameter's values: boxes, a key's compared as the parameter's Equals compares them)
                IsBoxElement(a) || IsAnyValue(a)).All(x => x);

        /// <summary>A collection's key (a dictionary's key, a set's member) as its models index it: a string marked as a key ($keyed), so that two of one content are one.</summary>
        public static KExpr Keyed(KExpr k, ITypeSymbol t) =>
            IsString(t) ? new KOp("$keyed", k)
            // (a reference kept as a box: compared as it is, which the type says of it here; generic code compares its box)
            : ValueIsEquality(t) ? BoxStored(t) && SharedKind(t) == "Ref" ? new KOp("$refkey", k) : k
            : IsFloating(t) ? Ite(new KOp("$fp.isZero" + FloatSize(t), k), KernelTerms.Of(MathTypes.FloatLiteral(0.0, t)), k)
            : IsInstant(t) ? new KOp("$eqi", k)
            : IsByParts(t) ? new KOp(EqualityClass(t), k)
            : new KOp("$eqc", k);

        /// <summary>A value whose Equals is its parts': a tuple, a record struct with no Equals written, a nullable of one or of any other value.</summary>
        private static bool IsByParts(ITypeSymbol t) =>
            t.IsValueType && IsTuple(t) || IsStruct(t) && ((INamedTypeSymbol)t).IsRecord && !WritesEquals((INamedTypeSymbol)t) || IsNullableValue(t);

        /// <summary>A value of parts' class of equals, as a function of it ($eqt.T): the value of its parts' classes.</summary>
        private static string EqualityClass(ITypeSymbol t)
        {
            var name = "$eqt." + Ident(t.ToDisplayString());
            if (FunctionOf(name) == null)
            {
                var x = new KVar("x");
                // (declared before its body is made, which may name it: no type of these is in itself but through a reference)
                Declared(new TypeFunction
                {
                    Name = name,
                    Kind = FunctionKind.EqualityClass,
                    Params = new[] { "Ref" },
                    Result = "Ref",
                    Of = t,
                    Body = IsNullableValue(t) ? Ite(IsNull(x), KLit.Null, NullableOf(Keyed(NullableValue(x, t), Underlying(t)), t))
                        : MakeTuple(t, PartsOf(t).Select((p, k) => IsBoxElement(p) ? new KOp("$eqk", TupleItem(x, t, k)) : Keyed(TupleItem(x, t, k), p)).ToList()),
                });
            }
            return name;
        }

        /// <summary>
        /// A key as a dictionary's or a set's storage has it: a type parameter's value is its class of equals ($eqk, what
        /// the parameter's Equals compares); a value of a kind kept as boxes is its box, as Dafny's sets and maps have
        /// their elements, and the box of an integer, of a string or of an object compared by reference is its own class.
        /// </summary>
        public static KExpr Key(KExpr k, ITypeSymbol t) => IsBoxElement(t) ? new KOp("$eqk", k) : ToItem(Keyed(k, t), t);

        /// <summary>The Boogie type a collection's storage has a key or a value of this type at.</summary>
        public static string StoredType(ITypeSymbol t) => BoxStored(t) ? "Box" : BoogieOf(Kind(t));

        /// <summary>
        /// A class of the program's with an Equals of its own: which of its objects that says are equal isn't known, but it
        /// is an equivalence ($eqc, an object's class of equals), as a dictionary or a set takes it to be. So of a type
        /// whose object may be of one that has: a base class or an interface of such a class, of a record or of a struct;
        /// an object; a library's class or interface, which says nothing of its Equals (a Uri's compares what it is of).
        /// </summary>
        public static bool CustomEquality(ITypeSymbol t) =>
            t != null && (ProgramEquality(t) || t.SpecialType == SpecialType.System_Object || t is IDynamicTypeSymbol || IsLibraryObject(t) || IsLibraryInterface(t) || t.TypeKind == TypeKind.Interface && t.DeclaringSyntaxReferences.Length == 0);

        /// <summary>Is an object of this type maybe one of a type of the program's that has an Equals of its own (or a value's: a record's, a struct's)?</summary>
        public static bool ProgramEquality(ITypeSymbol t) =>
            HasOwnEquals(t) || IsNullableValue(t) && ProgramEquality(Underlying(t)) || (IsTuple(t) || IsStruct(t) || IsPair(t)) && PartsCompared(t).Any(ProgramEquality) ||
            IsStruct(t) && WritesEquals((INamedTypeSymbol)t) || IsData(t) && !Data.HasValueEquality((INamedTypeSymbol)t) || (IsClass(t) && !t.IsSealed || t?.TypeKind == TypeKind.Interface || t?.SpecialType == SpecialType.System_Object) && EqualsBelow?.Invoke(t) == true;

        private static IEnumerable<ITypeSymbol> PartsCompared(ITypeSymbol t) => IsPair(t) ? ((INamedTypeSymbol)t).TypeArguments : PartsOf(t);

        /// <summary>Has a type of the program's below this one an Equals of its own, or is it a record or a struct?</summary>
        [System.ThreadStatic] public static System.Func<ITypeSymbol, bool> EqualsBelow;

        /// <summary>What EqualsBelow asks of each type of the program's.</summary>
        public static bool ComparesItself(INamedTypeSymbol s) => s.IsRecord || s.TypeKind == TypeKind.Struct || HasOwnEquals(s);

        private static bool HasOwnEquals(ITypeSymbol t)
        {
            if (!(t is INamedTypeSymbol n) || !IsClass(n))
            {
                return false;
            }
            for (var s = n; s != null && s.SpecialType != SpecialType.System_Object; s = s.BaseType)
            {
                if (s.GetMembers("Equals").OfType<IMethodSymbol>().Any(m => m.IsOverride && m.Parameters.Length == 1 && m.Parameters[0].Type.SpecialType == SpecialType.System_Object) ||
                    s.Interfaces.Any(i => EquatableOf(s, i)))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>Two values equal as Equals has it, by the type's structure; where that isn't known, of one class of equals (null only to null).</summary>
        public static KExpr EqualAs(KExpr a, KExpr b, ITypeSymbol t)
        {
            KExpr Class(string of) => OrElse(Eq(a, b), Eq(new KOp(of, a), new KOp(of, b)));
            if (IsString(t))
            {
                return new KOp("streq", a, b);
            }
            if (IsBoxElement(t))
            {
                return Eq(new KOp("$eqk", a), new KOp("$eqk", b));
            }
            if (ValueIsEquality(t) && !(HasParts(t) && !IsData(t)))
            {
                return Eq(a, b);
            }
            // (a float's, as double.Equals has it: == but that NaN equals NaN, so equal but for a zero's sign. Said as
            // the same magnitude, and the same value or a zero: that is the same relation, and one the solver decides
            // from the values' equality, where "== or both NaN" has it compare two values it knows nothing of)
            if (IsFloating(t))
            {
                var n = FloatSize(t);
                return AndAlso(Eq(new KOp("$fp.abs" + n, a), new KOp("$fp.abs" + n, b)), OrElse(Eq(a, b), new KOp("$fp.isZero" + n, a)));
            }
            if (IsInstant(t))
            {
                return Class("$eqi");
            }
            if (IsNullableValue(t))
            {
                return OrElse(AndAlso(IsNull(a), IsNull(b)), AndAlso(AndAlso(NotNull(a), NotNull(b)), EqualAs(NullableValue(a, t), NullableValue(b, t), Underlying(t))));
            }
            if (IsTuple(t) || IsByParts(t) || IsStruct(t) && ValueIsEquality(t))
            {
                var parts = PartsOf(t);
                return KOp.AndAll(parts.Select((p, k) => EqualAs(TupleItem(a, t, k), TupleItem(b, t, k), p)).DefaultIfEmpty(KLit.True).ToArray());
            }
            return OrElse(Eq(a, b), AndAlso(AndAlso(NotNull(a), NotNull(b)), Eq(new KOp("$eqc", a), new KOp("$eqc", b))));
        }

        public static bool IsList(ITypeSymbol t) => CollectionKind(t) == "List" && IsCollection(t);

        /// <summary>A dictionary's pair (a foreach's): a value whose Key and Value are functions of it.</summary>
        public static bool IsPair(ITypeSymbol t) =>
            t is INamedTypeSymbol { Arity: 2 } n && n.OriginalDefinition.ToDisplayString() == "System.Collections.Generic.KeyValuePair<TKey, TValue>" &&
            n.TypeArguments.All(a => IsAnyValue(a) || IsBoxElement(a));

        /// <summary>A pair's Key (0) or Value (1), as a function of it.</summary>
        public static string PairPart(ITypeSymbol pair, int k) => (k == 0 ? "$kvp.Key." : "$kvp.Value.") + Kind(((INamedTypeSymbol)pair).TypeArguments[k]);

        /// <summary>
        /// A value's kind, as Boogie keeps it: an integer type's name, Boolean, Guid (its id), Value (a DateTime's
        /// integer), Box (a type parameter's), or Ref.
        /// </summary>
        public static string Kind(ITypeSymbol t) => Scalar(t) ? NameOf(Sp(t)) : IsFloating(t) ? NameOf(Sp(t)) : IsDecimal(t) ? DecimalKind : IsInstant(t) ? InstantKind : IsOpaqueId(t) ? GuidKind : IsOpaqueElement(t) ? OpaqueKind : IsTypeParameter(t) ? BoxKindName : "Ref";

        public const string BoxKindName = "Box";

        /// <summary>
        /// A type parameter, as a collection's element: generic code reads and writes a list's items and an array's
        /// cells as boxes (BoxItems). A method's collection is one it was given, made, or got from another generic
        /// method (Lowering's calls hand the caller's view over and take it back); a class's may be one that code
        /// which knows T holds too, so that code keeps its elements as boxes as well (SharedKinds).
        /// </summary>
        public static bool IsBoxElement(ITypeSymbol t) => t is ITypeParameterSymbol && IsTypeParameter(t);

        /// <summary>
        /// The kinds of element (Int32, Boolean, Ref) whose collections are kept as boxes by the code that knows the
        /// element type too, for the run this thread is in: those a generic type that reads or writes a collection of
        /// its own type parameter is constructed with (SharedItems). One storage for both, as Dafny has for all.
        /// </summary>
        [System.ThreadStatic] public static HashSet<string> SharedKinds;

        /// <summary>
        /// An element type's kind, as SharedKinds names it: an integer type's, Boolean, or Ref (a type parameter
        /// constrained to references is one of those). Null of a type parameter whose values are boxes, and of a kind
        /// no type parameter is given.
        /// </summary>
        public static string SharedKind(ITypeSymbol element) =>
            element == null || IsBoxElement(element) ? null : Kind(element);

        /// <summary>
        /// A kind whose arrays have no map of their own cells: they are kept as boxes, in every program that has one
        /// (SharedItems), as a decimal's or a DateTime's lists are then.
        /// </summary>
        public static bool ArraysAreBoxes(ITypeSymbol element) => IsDecimal(element) || IsOpaqueElement(element) || IsInstant(element);

        /// <summary>Is a collection of this element type kept as boxes: of a type parameter's values, or of a shared kind's?</summary>
        public static bool BoxStored(ITypeSymbol element) =>
            IsBoxElement(element) || SharedKinds != null && SharedKind(element) is string kind && SharedKinds.Contains(kind);

        /// <summary>What a collection's storage holds, as its element type's value: unboxed where the code knows the type.</summary>
        public static KExpr FromItem(KExpr stored, ITypeSymbol element) =>
            BoxStored(element) && !IsBoxElement(element) ? new KOp("$unbox." + UnboxKind(element), stored) : stored;

        /// <summary>A value of an element type as the collection's storage holds it.</summary>
        public static KExpr ToItem(KExpr value, ITypeSymbol element) =>
            BoxStored(element) && !IsBoxElement(element) ? new KOp("$box." + BoxKind(element), value) : value;

        /// <summary>
        /// The element kind of a collection object kept as boxes ($ek), by the type the code has it at: an array's or
        /// a modeled collection's of an element type it knows. Every such collection is in one storage, so the
        /// collections of two kinds are told apart as objects of two types are: by what they are. Null where the
        /// type says no more than a collection (of a type parameter's values, behind an interface, not kept as boxes).
        /// </summary>
        public static int? ElementKind(ITypeSymbol t) =>
            CollectionShape(t) is var (elements, sort) && !elements.Any(IsBoxElement) && elements.Any(BoxStored) ? KindTag(sort, elements.Select(KindNumber)) : (int?)null;

        /// <summary>
        /// An array's or a modeled collection's element types (a dictionary's key and value) and what it is (0: an
        /// array, then List, Stack, Queue, HashSet, Dictionary); null of any other type.
        /// </summary>
        public static (ITypeSymbol[] elements, int sort)? CollectionShape(ITypeSymbol t) =>
            t is IArrayTypeSymbol { IsSZArray: true } a && IsArray(t) ? (new[] { a.ElementType }, 0)
            : t is INamedTypeSymbol n && IsCollection(n) && System.Array.IndexOf(new[] { "List", "Stack", "Queue", "HashSet", "Dictionary" }, CollectionKind(n)) is int k && k >= 0 ? (n.TypeArguments.ToArray(), 1 + k)
            : ((ITypeSymbol[], int)?)null;

        /// <summary>A collection's tag: what it is, then each element type's kind (two digits each).</summary>
        public static int KindTag(int sort, IEnumerable<int> kinds) => kinds.Aggregate(sort, (tag, kind) => tag * 100 + kind);

        /// <summary>A type's kind as a number: an integer type's or bool's own, 0 of any reference.</summary>
        public static int KindNumber(ITypeSymbol t) => Scalar(t) || IsFloating(t) || IsDecimal(t) ? (int)Sp(t) : IsInstant(t) ? 91 : IsOpaqueId(t) ? 92 : IsOpaqueElement(t) ? 93 : 0;

        /// <summary>
        /// The kind of a generic class's type argument, of an object of the class ($targ.C.k, a function of the
        /// object): what a field declared as a collection of the class's T holds is a collection of that kind
        /// (the field's map says so), and the code that has the object at a type (Bag&lt;int&gt;) knows the kind.
        /// </summary>
        public static string TypeArgumentKind(ITypeParameterSymbol p) => Declared(new TypeFunction
        {
            Name = "$targ." + Ident(((INamedTypeSymbol)p.ContainingSymbol).OriginalDefinition.ToDisplayString()) + "." + p.Ordinal,
            Kind = FunctionKind.TypeArgument,
        });

        /// <summary>A list's item at an index, as its element type's value.</summary>
        public static KExpr ListItem(INamedTypeSymbol list, KExpr of, KExpr index) => FromItem(Sel(ModelOf("Items", list).Name, of, index), list.TypeArguments[0]);

        /// <summary>A collection's whole row as its element type's values ($unrow: each one unboxed).</summary>
        public static KExpr FromRow(KExpr stored, ITypeSymbol element) =>
            BoxStored(element) && !IsBoxElement(element) ? new KOp("$unrow." + UnboxKind(element), stored) : stored;

        public const string OpaqueKind = "Value";

        /// <summary>A Guid's kind: its id, an int of no range, in maps of its own (so that what they hold are Guids, GuidThere).</summary>
        public const string GuidKind = "Guid";

        /// <summary>A decimal's kind, and a DateTimeOffset's (IsInstant).</summary>
        public const string DecimalKind = "Decimal", InstantKind = "Instant";

        /// <summary>A kind of integers that are no C# integers (an id, ticks, a decimal): an array of them has no element map, its cells are boxes (ArraysAreBoxes).</summary>
        public static bool IsOpaqueKind(string kind) => kind is OpaqueKind or GuidKind or DecimalKind or InstantKind;

        /// <summary>A kind's Boogie type.</summary>
        public static string BoogieOf(string kind) => KindNamed(kind).Type;

        /// <summary>What a map of the heap is of: what is allocated, a tree's roots, arrays' cells, a field, a collection's model, EF's tracker, a shared variable (Closures).</summary>
        public enum MapKind { Allocated, Root, Elements, Field, Model, Tracker, Heap, Cell }

        /// <summary>
        /// A map of the heap, a global of the program: what it is of, the types of its indices after the object, its
        /// values' type, and their kind where that has a range (else null). Declared where its name is made, once a
        /// run (Declared), and found by its name (MapOf).
        /// </summary>
        public sealed class HeapMap
        {
            public string Name, Range;
            /// <summary>The kind of its key, where its rows are by a collection's values (a set's members, a dictionary's keys).</summary>
            public string KeyKind;
            public MapKind Kind;
            public string[] Keys = new string[0];
            /// <summary>A field's symbol, or a shared variable's.</summary>
            public ISymbol Field;
            private string _value;

            public string Value
            {
                get => _value ??= TypeOf(FieldType(Field));
                set => _value = value;
            }

            /// <summary>An object's row: its indices to its values.</summary>
            public string Row => Kind == MapKind.Heap ? HeapRow : string.Concat(Keys.Select(k => $"[{k}]")) + Value;

            public string Type => Kind == MapKind.Heap ? HeapType : "[Ref]" + Row;

            /// <summary>The index of its rows where they hold references or boxes, one index each (null of any other map).</summary>
            public string HeldKey => Keys.Length == 1 && Value is "Ref" or "Box" && Keys[0] is "int" or "Ref" or "bool" or "Box" ? Keys[0] : null;
        }

        public const string AllocMap = "$Alloc", RootMap = "$root";

        /// <summary>
        /// The heap, Dafny's: one variable, [Ref][Field]Box, an object's fields to their values, boxed. A field is a
        /// constant of type Field; its value at an object is read($Heap, o, f), unboxed, and written by update. A
        /// procedure that writes any field modifies $Heap, and its frame says which fields of which objects.
        /// </summary>
        public const string HeapVar = "$Heap", HeapType = "Heap", HeapRow = "$Row";

        /// <summary>A field's values in a heap that a term names (another state's), as a map: of the heap and the field's name.</summary>
        public const string FieldIn = "$fieldIn";
        /// <summary>
        /// Fields are in the heap what they were in an earlier one (a heap kept in a local), at the objects of a set
        /// (true: at every object): the earlier heap, the set, then the fields. Dafny's frame condition, as a term.
        /// </summary>
        public const string HeapKept = "$heapKept";
        /// <summary>Fields of one object are in the heap what they were in an earlier one: the earlier heap, the object, then the fields.</summary>
        public const string ObjectKept = "$objectKept";

        /// <summary>A map whose values are in the heap: a field's.</summary>
        public static bool InHeap(string name) => MapOf(name) is { Kind: MapKind.Field };

        /// <summary>These maps as the program's variables: the heap once for the fields in it, the others themselves.</summary>
        public static IEnumerable<string> Variables(IEnumerable<string> maps)
        {
            var all = maps.ToList();
            return (all.Any(m => InHeap(m) || m == HeapVar) ? new[] { HeapVar } : new string[0]).Concat(all.Where(m => !InHeap(m) && m != HeapVar));
        }

        /// <summary>A copy of a map kept under a prefix (a call's, a loop's): the variable it is in, and its type. A field's is the heap's copy.</summary>
        public static (string name, string type) Kept(string prefix, string map) =>
            InHeap(map) || map == HeapVar ? (prefix + HeapVar, HeapType) : (prefix + map, MapOf(map).Type);

        [System.ThreadStatic] private static Dictionary<string, (string prefix, string map)> _copies;

        /// <summary>The name a term reads a map's kept copy by: a variable's, as the map's is.</summary>
        public static string Copy(string prefix, string map)
        {
            (_copies ??= new Dictionary<string, (string, string)>(System.StringComparer.Ordinal))[prefix + map] = (prefix, map);
            return prefix + map;
        }

        /// <summary>The map a name is a kept copy of, and the copy's prefix; null of any other name.</summary>
        public static (string prefix, string map)? CopyOf(string name) => _copies != null && _copies.TryGetValue(name, out var c) ? c : ((string, string)?)null;
        public const string SizeMap = "$F.$M.Size", VersionMap = "$F.$M.Version", LengthMap = "$F.$M.Length";
        public const string TrackerState = "$F.$ef.State", TrackerUnsaved = "$F.$ef.Unsaved", TrackerInTx = "$F.$ef.InTx";

        /// <summary>
        /// The state the kernel has no model of, of each library object: what a library's [Pure] member reads of one
        /// (ReadsState) is a function of this and the rest of the state. A library member that isn't [Pure] may change
        /// that of the objects it is handed. Not a part of the state that the collections read through interfaces are of.
        /// </summary>
        public const string HiddenMap = "$F.$M.Hidden";

        /// <summary>
        /// The same of each of a library's collections that the kernel has no model of, which a collection interface may
        /// be: a part of the state, which such an interface is read of.
        /// </summary>
        public const string UnmodeledMap = "$F.$M.Unmodeled";

        /// <summary>
        /// What a library keeps in its own objects. No frame is of it: a method whose Spec.Modifies is empty may still
        /// append to a log, so no caller may take it to be as it was.
        /// </summary>
        public static bool IsLibraryState(string map) => map is HiddenMap or UnmodeledMap;

        /// <summary>The names of the models stubs declare ([Model] functions of a library object that is no collection, UserModel).</summary>
        public const string UserModelPrefix = "$F.$M.User.";

        /// <summary>A value whose state the kernel has no model of: a library object, a library's interface.</summary>
        public static bool HasHiddenState(ITypeSymbol t) =>
            t != null && (IsLibraryObject(t) || IsLibraryStruct(t) || t.TypeKind == TypeKind.Interface && t.DeclaringSyntaxReferences.Length == 0);

        /// <summary>In a set of maps written: any of a collection's models.</summary>
        public const string AnyModel = "$M.";

        [System.ThreadStatic] private static Dictionary<string, HeapMap> _heapMaps;

        /// <summary>The maps every program may have: their names are constants.</summary>
        private static Dictionary<string, HeapMap> NoMapsYet() => new[]
        {
            new HeapMap { Name = AllocMap, Kind = MapKind.Allocated, Value = "bool" },
            new HeapMap { Name = RootMap, Kind = MapKind.Root, Value = "Ref" },
            new HeapMap { Name = HeapVar, Kind = MapKind.Heap, Keys = new[] { "Field" }, Value = "Box" },
            new HeapMap { Name = SizeMap, Kind = MapKind.Model, Value = "int" },
            new HeapMap { Name = LengthMap, Kind = MapKind.Model, Value = "int" },
            new HeapMap { Name = VersionMap, Kind = MapKind.Model, Value = "int" },
            new HeapMap { Name = HiddenMap, Kind = MapKind.Model, Value = "int" },
            new HeapMap { Name = UnmodeledMap, Kind = MapKind.Model, Value = "int" },
            new HeapMap { Name = BoxItems, Kind = MapKind.Model, Keys = new[] { "int" }, Value = "Box", Range = BoxKindName },
            new HeapMap { Name = TrackerState, Kind = MapKind.Tracker, Keys = new[] { "Ref" }, Value = "int" },
            new HeapMap { Name = TrackerUnsaved, Kind = MapKind.Tracker, Value = "bool" },
            new HeapMap { Name = TrackerInTx, Kind = MapKind.Tracker, Value = "bool" },
        }.ToDictionary(m => m.Name);

        /// <summary>A run starts: no map but those every program may have.</summary>
        public static void ForgetHeapMaps()
        {
            _heapMaps = NoMapsYet();
            _copies = null;
            _typeFunctions = null;
            _delegateSignatures = null;
        }

        /// <summary>The heap's map of this name (null: the name of something else, a local's).</summary>
        public static HeapMap MapOf(string name) => name != null && (_heapMaps ??= NoMapsYet()).TryGetValue(name, out var m) ? m : null;

        /// <summary>The map of this name, declared by this where none was.</summary>
        private static HeapMap Declared(HeapMap map)
        {
            if ((_heapMaps ??= NoMapsYet()).TryGetValue(map.Name, out var before))
            {
                return before;
            }
            _heapMaps.Add(map.Name, map);
            return map;
        }

        /// <summary>The names of the program's maps of a kind, those declared while each is asked about too.</summary>
        public static List<string> AllMaps(System.Func<string, bool> of)
        {
            var maps = _heapMaps ??= NoMapsYet();
            var found = new List<string>();
            for (int asked = 0; asked < maps.Count;)
            {
                foreach (var name in maps.Keys.Skip(asked).ToList())
                {
                    asked++;
                    if (of(name))
                    {
                        found.Add(name);
                    }
                }
            }
            return found;
        }

        /// <summary>A map of the heap, of any kind.</summary>
        public static bool IsHeapMap(string name) => MapOf(name) != null;

        /// <summary>A map from an object to its value or its row: a field's, a model's, the tracker's.</summary>
        public static bool IsObjectMap(string name) => MapOf(name) is { Kind: MapKind.Field or MapKind.Model or MapKind.Tracker or MapKind.Heap or MapKind.Cell };

        /// <summary>A map of arrays' cells.</summary>
        public static bool IsElementMap(string name) => MapOf(name) is { Kind: MapKind.Elements };

        /// <summary>A map an object's state is in: its fields' and models', its cells'.</summary>
        public static bool IsObjectState(string name) => IsObjectMap(name) || IsElementMap(name);

        /// <summary>A collection's model, or a stub's.</summary>
        public static bool IsModelMap(string name) => MapOf(name) is { Kind: MapKind.Model };

        /// <summary>A collection's model by name (Size, Version, Items, Members, Domain, Entries), for its type's kinds.</summary>
        public static HeapMap ModelOf(string model, INamedTypeSymbol collection)
        {
            // (elements, keys and values kept as boxes: of a type parameter, of a shared kind)
            var args = collection.TypeArguments.Select(a => BoxStored(a) ? BoxKindName : Kind(a)).ToArray();
            HeapMap Model(string name, string value, string key = null, string range = null, string keyKind = null) => Declared(new HeapMap
            {
                Name = name,
                Kind = MapKind.Model,
                Keys = key == null ? new string[0] : new[] { key },
                Value = value,
                Range = range,
                KeyKind = keyKind,
            });
            return model switch
            {
                // (a builder's length: a map of its own, so that no list is thought to be one)
                "Size" when CollectionKind(collection) == "StringBuilder" => MapOf(LengthMap),
                "Size" => MapOf(SizeMap),
                "Version" => MapOf(VersionMap),
                "Items" => Model("$F.$M.Items." + args[0], BoogieOf(args[0]), "int", args[0]),
                "Members" => Model("$F.$M.Members." + args[0], "bool", BoogieOf(args[0]), keyKind: args[0]),
                "Domain" => Model("$F.$M.Domain." + args[0], "bool", BoogieOf(args[0]), keyKind: args[0]),
                "Entries" => Model($"$F.$M.Entries.{args[0]}.{args[1]}", BoogieOf(args[1]), BoogieOf(args[0]), args[1], args[0]),
                _ => null,
            };
        }

        /// <summary>All of a collection's models (what a member that changes it may change).</summary>
        /// <summary>
        /// A model with type parameters ([Model] static T Held&lt;T&gt;(this Box&lt;T&gt; b)) that the kernel keeps in one map for
        /// all their arguments, as boxes where a value is of a type parameter's: they are exactly the arguments of its
        /// object's type (a class's: an object is of one construction of it), so the object says what they are; and no
        /// argument of it is made of one another way (a List&lt;T&gt;), nor its value, but as a Seq&lt;T&gt;, a row of boxes.
        /// </summary>
        public static bool IsGenericModel(IMethodSymbol m)
        {
            var d = m.OriginalDefinition;
            bool Kept(ITypeSymbol t) => t is ITypeParameterSymbol ? IsGenericParameter(t) : !HasTypeParameter(t);
            // (or a sequence of one: a row of boxes, which code that knows the type reads as its values)
            bool Row(ITypeSymbol t) => SpecSymbols.IsCsVerifyType(t, "Seq`1") && IsBoxElement(((INamedTypeSymbol)t).TypeArguments[0]);
            return d.Parameters[0].Type is INamedTypeSymbol { IsGenericType: true, TypeKind: TypeKind.Class or TypeKind.Struct } of && of.TypeArguments.Length == d.TypeParameters.Length &&
                   of.TypeArguments.All(a => a is ITypeParameterSymbol p && SymbolEqualityComparer.Default.Equals(p.ContainingSymbol, d)) &&
                   of.TypeArguments.Distinct<ITypeSymbol>(SymbolEqualityComparer.Default).Count() == d.TypeParameters.Length &&
                   (Kept(d.ReturnType) || Row(d.ReturnType)) && d.Parameters.Skip(1).All(p => Kept(p.Type)) &&
                   d.TypeParameters.Zip(m.TypeArguments).All(x => Instantiates(x.First, x.Second));
        }

        /// <summary>
        /// A model of a library's struct ([Model] static int X(this Point p)): a function of its value (and its other
        /// arguments), which no call changes, as a value doesn't.
        /// </summary>
        public static string ValueModel(IMethodSymbol m) => "$model." + Ident(m.ContainingType.ToDisplayString() + "." + m.Name + (m.Arity > 0 ? "`" + m.Arity : ""));

        /// <summary>A model a stub declares ([Model] static R M(T o, int i, ...)): a map of objects (and its other arguments) to its values.</summary>
        public static HeapMap UserModel(IMethodSymbol m)
        {
            var keys = m.Parameters.Skip(1).Select(p => TypeOf(p.Type)).ToArray();
            var kind = Scalar(m.ReturnType) ? NameOf(Sp(m.ReturnType)) : null;
            return Declared(new HeapMap
            {
                Name = UserModelPrefix + Ident(m.ContainingType.ToDisplayString() + "." + m.Name + (m.Arity > 0 ? "`" + m.Arity : "")),
                Kind = MapKind.Model,
                Keys = keys,
                Value = TypeOf(m.ReturnType),
                Range = keys.Length == 0 ? null : kind,
            });
        }

        public static IEnumerable<HeapMap> ModelsOf(INamedTypeSymbol collection) =>
            (CollectionKind(collection) switch
            {
                "Dictionary" => new[] { "Size", "Version", "Domain", "Entries" },
                "HashSet" => new[] { "Size", "Version", "Members" },
                "StringBuilder" => new[] { "Size" },
                "TextWriter" => new string[0],
                _ => new[] { "Size", "Version", "Items" },
            }).Select(x => ModelOf(x, collection));

        /// <summary>
        /// A class of the library's a class of the program's may derive from (Collection&lt;T&gt;, say): its state is the
        /// library's; a call of its members on the object may run the program's overrides of them (Lowering's library calls
        /// forget everything where it does). Not the collections the kernel models, an exception, a task, a context, an entity.
        /// </summary>
        public static bool IsLibraryBase(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Class, IsSealed: false, IsStatic: false } b && b.DeclaringSyntaxReferences.Length == 0 && b.SpecialType == SpecialType.None &&
            b.ContainingNamespace?.ToDisplayString() is string ns && !ns.StartsWith("CsVerify") && !IsCollection(b) && CollectionKind(b) == null && !IsException(b) &&
            !IsTaskLike(b) && Ef?.IsContextType(b) != true && !MetadataEntities.IsEntity(b) && !IsSemaphore(b) && !IsDelegate(b);

        /// <summary>A library base that isn't the framework's: what its constructor does, its spec assembly says.</summary>
        public static bool IsReferencedBase(ITypeSymbol t) =>
            IsLibraryBase(t) && t.ContainingNamespace.ToDisplayString() is string ns && ns != "System" && !ns.StartsWith("System.");

        /// <summary>The library's exception class (System.Exception and those derived from it), a base of a program's exception class.</summary>
        public static bool IsLibraryException(ITypeSymbol t) => t is INamedTypeSymbol { TypeKind: TypeKind.Class } b && b.DeclaringSyntaxReferences.Length == 0 && IsException(b);

        /// <summary>Does this class of the program's derive from one of the library's?</summary>
        public static bool DerivesFromLibrary(ITypeSymbol t)
        {
            for (var s = t; s != null && s.SpecialType != SpecialType.System_Object; s = s.BaseType)
            {
                if (IsLibraryBase(s))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>
        /// A library's collection interface a class of the program's may implement (IEnumerable, IReadOnlyList, ...): read
        /// through, it is unknown at each read (Lowering's Ifc), and its members are the class's own methods. Not those
        /// that change what order is (IComparable, IComparer, ...), which collections would call; IEquatable is EquatableOf.
        /// </summary>
        public static bool IsLibraryCollectionInterface(INamedTypeSymbol i) =>
            i.DeclaringSyntaxReferences.Length == 0 && i.ContainingNamespace?.ToDisplayString() is "System.Collections" or "System.Collections.Generic" &&
            i.Name is "IEnumerable" or "IReadOnlyList" or "IReadOnlyCollection" or "IList" or "ICollection";

        /// <summary>An interface of the program's, not generic, of abstract members only (their contracts from a contract class).</summary>
        public static bool IsInterface(ITypeSymbol t) =>
            t is INamedTypeSymbol n && n.TypeKind == TypeKind.Interface && GenericClassArguments(n) && n.DeclaringSyntaxReferences.Length > 0 &&
            n.ContainingNamespace?.ToDisplayString() != SpecSymbols.Namespace &&
            // (its implementations may run concurrently: [RunsConcurrently], as a class may be)
            !n.GetAttributes().Any(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace && a.AttributeClass.Name is not ("RunsConcurrentlyAttribute" or "TakesNoLocksAttribute")) &&
            // (it may extend IDisposable or IAsyncDisposable, as a class may implement them)
            n.GetMembers().All(InterfaceMemberOfTheSubset) && n.AllInterfaces.All(i => IsInterface(i) || IsDisposal(i));

        /// <summary>IDisposable or IAsyncDisposable: what releases an object, which a class or an interface of the program's may have.</summary>
        public static bool IsDisposal(ITypeSymbol t) => t?.ToDisplayString() is "System.IDisposable" or "System.IAsyncDisposable";

        /// <summary>
        /// An interface's member of the subset: abstract (a static one too, whose uses through a type parameter are
        /// refused, Lowering.StaticMembers), none of CsVerify's attributes but [Pure] and
        /// [RunsConcurrently] (its task runs alongside its caller, which the concurrency checks see); or a constant, whose
        /// uses are its value.
        /// </summary>
        private static bool InterfaceMemberOfTheSubset(ISymbol m) =>
            m is IFieldSymbol { IsConst: true } || m.IsAbstract && !m.GetAttributes().Any(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace && a.AttributeClass.Name is not ("RunsConcurrentlyAttribute" or "PureAttribute"));

        /// <summary>
        /// A property computed by code (or an abstract or an interface one, specified by its contract): its getter and
        /// setter are methods, called where it is read and written. Not an auto-property's, which is a field.
        /// </summary>
        public static bool IsComputed(IPropertySymbol p) =>
            p != null && !FieldEffects.IsHeapField(p) && p.DeclaringSyntaxReferences.Length > 0 && p.ContainingNamespace?.ToDisplayString() != SpecSymbols.Namespace;

        /// <summary>
        /// A class of the program whose objects are plain mutable state: not generic, not static, not a record (a data
        /// type), derived from object, with no virtual members, interfaces or overrides (which run code a call can't
        /// see), and none of CsVerify's attributes on it or its fields but those HasSpecAttributes and MemberOfTheSubset
        /// allow. An [Invariant] of one that is neither immutable nor [Owned] isn't used (HasObjectInvariant).
        /// </summary>
        public static bool IsClass(ITypeSymbol t) =>
            t is INamedTypeSymbol n && PlainClassOfTheProgram(n) && BaseOfTheSubset(n) && n.ContainingNamespace?.ToDisplayString() != SpecSymbols.Namespace &&
            InterfacesOfTheSubset(n) && !SpecSymbols.IsContractsClass(n) && !HasSpecAttributes(n) && n.GetMembers().All(m => MemberOfTheSubset(n, m));

        /// <summary>
        /// A class declared in the program: not static, not a record that is data (one that isn't is an object: a sealed
        /// one's == is its fields' (IsValueObject), another's, which a derived one may answer, not translated), not generic but as the subset allows, not nested in a generic one (an anonymous
        /// type's values are tuples).
        /// </summary>
        private static bool PlainClassOfTheProgram(INamedTypeSymbol n) =>
            n.TypeKind == TypeKind.Class && !n.IsStatic && (!n.IsRecord || Data?.IsData(n) != true) && !n.IsAnonymousType && GenericClassArguments(n) &&
            (n.ContainingType == null || !n.ContainingType.IsGenericType) && n.DeclaringSyntaxReferences.Length > 0;

        /// <summary>
        /// Derived from object, or from a class of the subset, a library base or a library exception (an [Owned] one from
        /// object); or an EF context; or an entity's library base (IdentityUser&lt;TKey&gt;: its auto-properties columns).
        /// </summary>
        private static bool BaseOfTheSubset(INamedTypeSymbol n) =>
            n.BaseType?.SpecialType == SpecialType.System_Object || !SpecSymbols.IsOwned(n) && (IsClass(n.BaseType) || IsLibraryBase(n.BaseType) || IsLibraryException(n.BaseType)) || IsContext(n) ||
            !SpecSymbols.IsOwned(n) && n.BaseType?.DeclaringSyntaxReferences.Length == 0 && MetadataEntities.IsEntity(n.BaseType);

        /// <summary>A sealed record class that isn't data (its state not positional): a class whose == compares its fields.</summary>
        public static bool IsValueObject(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Class, IsRecord: true, IsSealed: true } n && !IsData(n) && n.BaseType?.SpecialType == SpecialType.System_Object &&
            n.DeclaringSyntaxReferences.Length > 0;

        /// <summary>
        /// Its interfaces: the program's, IDisposable, an exception's ISerializable, a library collection's, an IEquatable
        /// of itself or a base, one of a library outside System (a referenced project's); any, of an EF context.
        /// </summary>
        private static bool InterfacesOfTheSubset(INamedTypeSymbol n) => IsContext(n) || n.AllInterfaces.All(i => InterfaceOfTheSubset(n, i));

        private static bool InterfaceOfTheSubset(INamedTypeSymbol n, INamedTypeSymbol i) =>
            IsInterface(i) || IsDisposal(i) || i.ToDisplayString() == "System.Runtime.Serialization.ISerializable" && IsException(n) || IsLibraryCollectionInterface(i) ||
            EquatableOf(n, i) || ImplementableLibraryInterface(i);

        /// <summary>
        /// A library's interface outside System (a referenced project's, say): its members are the class's own methods,
        /// of their own contracts, which a call through it doesn't see (it may run any implementation). Not System's,
        /// whose collections and comparers would call them (IComparable, IEqualityComparer).
        /// </summary>
        private static bool ImplementableLibraryInterface(INamedTypeSymbol i) =>
            // (IServiceProvider is no collection's nor comparer's: only a call through it runs its one member)
            i.ToDisplayString() == "System.IServiceProvider" ||
            i.DeclaringSyntaxReferences.Length == 0 && i.ContainingNamespace?.ToDisplayString() is string ns && ns != "System" && !ns.StartsWith("System.") && !ns.StartsWith("CsVerify");

        /// <summary>What puts a class of the program outside the subset, where it is one of its interfaces or its base (for CSV1902's message).</summary>
        public static string WhyNotClass(ITypeSymbol t)
        {
            if (t is not INamedTypeSymbol n || !PlainClassOfTheProgram(n))
            {
                return null;
            }
            if (!InterfacesOfTheSubset(n) && n.AllInterfaces.FirstOrDefault(i => !InterfaceOfTheSubset(n, i)) is INamedTypeSymbol bad)
            {
                return "implements " + bad.ToDisplayString();
            }
            if (!BaseOfTheSubset(n))
            {
                return "derives from " + n.BaseType?.ToDisplayString();
            }
            return null;
        }

        /// <summary>IEquatable&lt;C&gt; of the class or one of its bases: its Equals(C), what EqualityComparer&lt;C&gt;.Default calls (as an override of Equals(object)).</summary>
        private static bool EquatableOf(INamedTypeSymbol n, INamedTypeSymbol i)
        {
            if (i.OriginalDefinition.ToDisplayString() != "System.IEquatable<T>")
            {
                return false;
            }
            for (var s = n; s != null; s = s.BaseType)
            {
                if (SymbolEqualityComparer.Default.Equals(i.TypeArguments[0].WithNullableAnnotation(NullableAnnotation.None), s))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>One of CsVerify's attributes on the class but [Owned], [RunsConcurrently] and the lock order's.</summary>
        private static bool HasSpecAttributes(INamedTypeSymbol n) =>
            n.GetAttributes().Any(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace && a.AttributeClass.Name is not ("OwnedAttribute" or "TrustedAttribute" or "RunsConcurrentlyAttribute" or "LockLevelAttribute" or "TakesNoLocksAttribute" or "SensitiveAttribute"));

        /// <summary>
        /// A member a class of the subset may have: no virtual one but overrides a call can see; a field with none of
        /// CsVerify's attributes but [GuardedBy]; a property with none but [Pure], [GuardedBy], [RunsConcurrently].
        /// </summary>
        private static bool MemberOfTheSubset(INamedTypeSymbol n, ISymbol m) =>
            // (what C# writes for a record: its Equals, its EqualityContract, whose calls aren't translated)
            n.IsRecord && m.IsImplicitlyDeclared && m is IMethodSymbol or IPropertySymbol ||
            (m is IMethodSymbol mm ? MethodOfTheSubset(n, mm) : m is IPropertySymbol pp ? !pp.IsOverride || pp.OverriddenProperty?.DeclaringSyntaxReferences.Length > 0 || IsLibraryBase(pp.OverriddenProperty?.ContainingType) : !m.IsVirtual && !m.IsAbstract && !m.IsOverride) &&
            // ([Sensitive] is the taint analysis's to follow: no state of the kernel's)
            !(m is IFieldSymbol && CsVerifyAttributes(m) && !OnlyGuardedBy(m) && !OnlySensitive(m)) &&
            !(m is IPropertySymbol && m.GetAttributes().Any(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace && a.AttributeClass.Name is not ("PureAttribute" or "GuardedByAttribute" or "RunsConcurrentlyAttribute" or "SensitiveAttribute")));

        private static bool OnlySensitive(ISymbol s) =>
            s.GetAttributes().Where(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace).All(a => a.AttributeClass.Name == "SensitiveAttribute");

        /// <summary>
        /// A method of a class of the subset: not an override, or one of a member of the program's (whose contract it
        /// inherits), of a library base's (the library may call it, whenever it is handed the object), of object's
        /// ToString, GetHashCode or Equals (what the library makes of them it doesn't know anyway); any, of an EF context.
        /// </summary>
        private static bool MethodOfTheSubset(INamedTypeSymbol n, IMethodSymbol mm) =>
            !mm.IsOverride || mm.OverriddenMethod?.DeclaringSyntaxReferences.Length > 0 || IsContext(n) || IsLibraryBase(mm.OverriddenMethod?.ContainingType) ||
            mm.OverriddenMethod?.ContainingType.SpecialType == SpecialType.System_Object &&
            (mm.Name == "ToString" && mm.Parameters.Length == 0 || mm.Name == "GetHashCode" && mm.Parameters.Length == 0 || mm.Name == "Equals" && mm.Parameters.Length == 1);

        private static bool HasInvariantMethods(INamedTypeSymbol n) =>
            n.GetMembers().OfType<IMethodSymbol>().Any(m => m.GetAttributes().Any(a => a.AttributeClass?.Name == "InvariantAttribute"));

        /// <summary>
        /// A class whose fields never change once it is built: its own and its bases', each of the program's, and each
        /// readonly or an auto-property without a setter (an init-only one is set while the object is built: by its
        /// initializer, or a with's).
        /// </summary>
        public static bool Immutable(INamedTypeSymbol n)
        {
            for (var s = n.OriginalDefinition; s != null && s.SpecialType != SpecialType.System_Object; s = s.BaseType?.OriginalDefinition)
            {
                if (s.TypeKind != TypeKind.Class || s.DeclaringSyntaxReferences.Length == 0 ||
                    s.GetMembers().OfType<IFieldSymbol>().Any(f => !f.IsStatic && !f.IsConst && !f.IsReadOnly))
                {
                    return false;
                }
            }
            return true;
        }

        /// <summary>
        /// A class whose objects are built by a constructor and an initializer together: it has a required member, which
        /// each initializer sets (a constructor marked [SetsRequiredMembers] sets them itself).
        /// </summary>
        public static bool BuiltByInitializer(IMethodSymbol constructor)
        {
            if (constructor.GetAttributes().Any(a => a.AttributeClass?.Name == "SetsRequiredMembersAttribute"))
            {
                return false;
            }
            for (var s = constructor.ContainingType; s != null && s.SpecialType != SpecialType.System_Object; s = s.BaseType)
            {
                if (s.GetMembers().Any(m => m is IPropertySymbol { IsRequired: true } || m is IFieldSymbol { IsRequired: true }))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>
        /// The invariants proved of each object of a class where it is built, and assumed of it after, as the fields they
        /// read never change: of the class, where it is immutable (not [Owned]), and its bases'; else of its nearest base
        /// that is. An object of a class is one of its bases', whose invariants it so has wherever it is taken for one.
        /// </summary>
        public static IEnumerable<IMethodSymbol> ObjectInvariants(ITypeSymbol t)
        {
            for (var n = t as INamedTypeSymbol; n != null && n.SpecialType != SpecialType.System_Object; n = n.BaseType)
            {
                if (IsClass(n) && !SpecSymbols.IsOwned(n) && Immutable(n))
                {
                    return DataTypes.Invariants(n);
                }
            }
            return Enumerable.Empty<IMethodSymbol>();
        }

        public static bool HasObjectInvariant(ITypeSymbol t) => ObjectInvariants(t).Any();

        /// <summary>
        /// An immutable class of the program with a [Pure] member (or a lemma) that recurses and states no measure: it goes
        /// down what the class's readonly fields hold, each built before the object (Checks' BuiltBefore).
        /// </summary>
        [System.ThreadStatic] public static System.Func<INamedTypeSymbol, bool> GoesDownItsFields;

        /// <summary>A class of whose built objects something is known that their fields say: a constructor writes none of them once this has escaped it.</summary>
        public static bool ReliedOnOnceBuilt(ITypeSymbol t) => HasObjectInvariant(t) || t is INamedTypeSymbol n && GoesDownItsFields?.Invoke(n) == true;

        /// <summary>A property an object's initializer may set, after its constructor.</summary>
        public static bool SetByInitializers(ISymbol field) =>
            (field as IPropertySymbol ?? (field as IFieldSymbol)?.AssociatedSymbol as IPropertySymbol) is { SetMethod.IsInitOnly: true };

        /// <summary>
        /// A mutable class with invariants (not [Owned]): its invariant is the contract of trusted code about it.
        /// Assumed of an object trusted code gives (a [Trusted] method's result, a row an EF query reads) and proved of
        /// one given to it (a [Trusted] method's argument, an entity SaveChanges writes). In verified code nothing is
        /// assumed of it: a method that needs it requires it, as Dafny's Valid().
        /// </summary>
        public static bool HasTrustedInvariant(ITypeSymbol t) =>
            t is INamedTypeSymbol n && IsClass(n) && !SpecSymbols.IsOwned(n) && !Immutable(n) && DataTypes.Invariants(n).Any();

        /// <summary>A [Trusted] method of the program (or of a [Trusted] class of it): its body isn't verified.</summary>
        public static bool IsTrustedCode(IMethodSymbol m) => m.OriginalDefinition.DeclaringSyntaxReferences.Length > 0 && SpecSymbols.IsTrusted(m.OriginalDefinition);

        /// <summary>
        /// A class of the program that derives from t and whose objects aren't built while t's constructor runs: its own
        /// constructor is yet to set a non-nullable field (one with no initializer, which would run first) or to
        /// establish an invariant of its own. Null where there is none.
        /// </summary>
        public static INamedTypeSymbol BuiltLater(INamedTypeSymbol t)
        {
            if (t.IsSealed || t.TypeKind != TypeKind.Class || Compilation == null)
            {
                return null;
            }
            bool Later(INamedTypeSymbol d)
            {
                var b = d.BaseType;
                while (b != null && !SymbolEqualityComparer.Default.Equals(b.OriginalDefinition, t.OriginalDefinition))
                {
                    b = b.BaseType;
                }
                return b != null && (HasInvariantMethods(d) || GoesDownItsFields?.Invoke(d) == true ||
                    d.GetMembers().Any(m => !m.IsStatic && IsField(m) && MathTypes.SaysNotNull(FieldType(m)) && !HasInitializer(m)));
            }
            INamedTypeSymbol Find(INamespaceOrTypeSymbol scope)
            {
                foreach (var m in scope.GetMembers())
                {
                    if (m is INamespaceSymbol || m is INamedTypeSymbol { DeclaringSyntaxReferences.Length: > 0 })
                    {
                        if (m is INamedTypeSymbol d && Later(d))
                        {
                            return d;
                        }
                        if (Find((INamespaceOrTypeSymbol)m) is INamedTypeSymbol inner)
                        {
                            return inner;
                        }
                    }
                }
                return null;
            }
            return Find(Compilation.Assembly.GlobalNamespace);
        }

        /// <summary>A field or auto-property with an initializer, or a primary constructor's parameter's: set before any constructor's body runs.</summary>
        private static bool HasInitializer(ISymbol field) =>
            field.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).Any(s =>
                s is Microsoft.CodeAnalysis.CSharp.Syntax.ParameterSyntax ||
                s is Microsoft.CodeAnalysis.CSharp.Syntax.VariableDeclaratorSyntax { Initializer: not null } ||
                s is Microsoft.CodeAnalysis.CSharp.Syntax.PropertyDeclarationSyntax { Initializer: not null });

        /// <summary>Guarded by a lock, and nothing else of CsVerify's.</summary>
        private static bool OnlyGuardedBy(ISymbol s) =>
            s.GetAttributes().Where(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace).All(a => a.AttributeClass.Name is "GuardedByAttribute" or "LockLevelAttribute" or "AtomicAttribute" or "OwnsAttribute");

        private static bool CsVerifyAttributes(ISymbol s) =>
            s.GetAttributes().Any(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace);

        /// <summary>A generic type, or one within one: its static fields are each instantiation's own.</summary>
        private static bool IsGeneric(INamedTypeSymbol t) => t != null && (t.Arity > 0 || IsGeneric(t.ContainingType));

        /// <summary>A field the kernel has: a heap field (an instance field or auto-property, or a mutable static field) of a class in the subset, of a type in it.</summary>
        public static bool IsField(ISymbol s) =>
            s != null && FieldEffects.IsHeapField(s) && InSubset(FieldType(s)) && !IsLockObject(s) && // (a lock's object: no state of the kernel's)
            (s.IsStatic ? !IsGeneric(s.ContainingType) && (!CsVerifyAttributes(s) || OnlyGuardedBy(s)) : IsClass(s.ContainingType) || MetadataEntities.IsEntity(s.ContainingType));

        /// <summary>The type of the values a field holds: its definition's, or its one instantiation's (a library's generic base), whichever of its symbols is asked of.</summary>
        public static ITypeSymbol FieldType(ISymbol s) =>
            MetadataEntities.Instantiated(s.OriginalDefinition) is var i && i is IFieldSymbol f ? f.Type : ((IPropertySymbol)i).Type;

        /// <summary>A shared variable's map: its cell to its value.</summary>
        public static HeapMap CellMap(ISymbol variable) => Declared(new HeapMap
        {
            Name = Closures.NameOf(variable),
            Kind = MapKind.Cell,
            Field = variable,
            Value = TypeOf(Closures.TypeOf(variable)),
        });

        /// <summary>A field's map: object (null for a static field's one object) to value.</summary>
        public static string FieldMap(ISymbol s) => Declared(new HeapMap
        {
            Name = "$F." + Ident(MetadataEntities.Instantiated(s).ContainingType.ToDisplayString() + "." + s.Name),
            Kind = MapKind.Field,
            Field = s,
        }).Name;

        /// <summary>The fields of a class an object of it has (the static ones aren't its).</summary>
        public static IEnumerable<ISymbol> InstanceFields(ITypeSymbol t)
        {
            // (its base classes' too)
            for (var c = t as INamedTypeSymbol; c != null && c.SpecialType != SpecialType.System_Object; c = c.BaseType)
            {
                foreach (var m in c.GetMembers().Where(m => !m.IsStatic && IsField(m)))
                {
                    yield return m.OriginalDefinition;
                }
            }
        }

        public static KExpr Default(ITypeSymbol t) => KernelTerms.Of(MathTypes.Default(t));

        /// <summary>A non-nullable reference type, in an enabled nullable context (an oblivious one promises nothing).</summary>
        /// (Not a type parameter's: where T : class may be instantiated with K?.)
        public static bool NotNullable(ITypeSymbol t) => IsGhost(t) ? NotNullable(GhostOf(t)) : t is not IDynamicTypeSymbol && t.IsReferenceType && t.NullableAnnotation == NullableAnnotation.NotAnnotated && !(t is ITypeParameterSymbol);

        /// <summary>A member whose result is never null: by its type, or a type parameter's by its type argument (Dictionary&lt;string, Item&gt;'s GetOrAdd gives an Item).</summary>
        public static bool NotNullResult(IMethodSymbol m) =>
            StaticChecks.IsNonNullableReturn(m) ||
            m.OriginalDefinition.ReturnType is ITypeParameterSymbol && NotNullable(m.ReturnType) &&
            !m.OriginalDefinition.GetReturnTypeAttributes().Any(a => a.AttributeClass?.Name == "MaybeNullAttribute");

        /// <summary>
        /// A parameter not null: of a non-nullable type, or oblivious (a nullable-disabled context's) where a method it
        /// implements or overrides, whose contract it inherits, says its parameter isn't null.
        /// </summary>
        public static bool NotNullParameter(IParameterSymbol x) =>
            // (a program's arguments, of its top-level statements: the runtime gives an array, if empty)
            x.ContainingSymbol is IMethodSymbol { MethodKind: MethodKind.Ordinary, Name: "<Main>$" } ||
            NotNullable(x.Type) || x.Type.IsReferenceType && x.Type.NullableAnnotation == NullableAnnotation.None && x.ContainingSymbol is IMethodSymbol m &&
            Inherited(m).Any(b => x.Ordinal < b.Parameters.Length && NotNullParameter(b.Parameters[x.Ordinal]));

        /// <summary>The methods a method overrides and the interface members it implements.</summary>
        private static IEnumerable<IMethodSymbol> Inherited(IMethodSymbol m)
        {
            if (m.OverriddenMethod != null)
            {
                yield return m.OverriddenMethod;
            }
            foreach (var i in m.ExplicitInterfaceImplementations)
            {
                yield return i;
            }
            if (m.ContainingType == null || m.MethodKind != MethodKind.Ordinary)
            {
                yield break;
            }
            foreach (var i in Implementations.MembersOf(m, Compilation))
            {
                yield return i;
            }
        }

        /// <summary>
        /// A class's primary constructor parameter, as its members see it (C# keeps it in a hidden field): a function of the
        /// object, set by the constructor, while nothing assigns it after construction.
        /// </summary>
        public static bool IsPrimaryParameter(IParameterSymbol p) =>
            p.ContainingSymbol is IMethodSymbol { MethodKind: MethodKind.Constructor } c && c.ContainingType is { TypeKind: TypeKind.Class, IsRecord: false } &&
            c.DeclaringSyntaxReferences.Any(r => r.GetSyntax() is TypeDeclarationSyntax);

        /// <summary>The property a record's primary constructor's parameter declares, where it is a field of an object (not a data value's); else null.</summary>
        public static IPropertySymbol PositionalField(IParameterSymbol p) =>
            p.ContainingSymbol is IMethodSymbol { MethodKind: MethodKind.Constructor, ContainingType: { IsRecord: true } t } c && c.DeclaringSyntaxReferences.Any(r => r.GetSyntax() is TypeDeclarationSyntax)
                ? t.GetMembers(p.Name).OfType<IPropertySymbol>().FirstOrDefault(x => DataTypes.IsPositional(x) && IsField(x))
                : null;

        public static string PrimaryFunction(IParameterSymbol p) => "$pc." + Ident(p.ContainingType.ToDisplayString() + "." + p.Name);

        public static string PrimaryDeclaration(IParameterSymbol p) => $"function {PrimaryFunction(p)}(this: Ref): {TypeOf(p.Type)};";

        /// <summary>Is a primary constructor's parameter assigned (or passed by ref or out) in its class's code?</summary>
        public static bool PrimaryWritten(IParameterSymbol p)
        {
            foreach (var r in p.ContainingType.DeclaringSyntaxReferences)
            {
                var node = r.GetSyntax();
                var model = Compilation?.ModelOf(node.SyntaxTree);
                if (model == null || node.DescendantNodes().OfType<IdentifierNameSyntax>().Any(id => id.Identifier.Text == p.Name && Writes.At(id, model) &&
                                                                                                       SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(id).Symbol, p)))
                {
                    return true;
                }
            }
            return false;
        }

        public static string TypeOf(ITypeSymbol t) =>
            IsGhost(t) ? TypeOf(GhostOf(t)) : IsTypeParameter(t) ? "Box" : IsObjSet(t) ? "[Ref]bool" : IsMemValue(t) ? "Ref" : IsFloating(t) ? FloatType(t) : IsLinqGroup(t) ? "int" :
            IsSeqValue(t) ? "[int]" + TypeOf(((INamedTypeSymbol)t).TypeArguments[0]) :
            IsRef(t) || IsView(t) || IsShare(t) || IsString(t) || IsException(t) || IsDelegate(t) || IsPair(t) || IsData(t) || IsToken(t) || IsGivenTask(t) || IsTuple(t) || IsStruct(t) || IsLibraryStruct(t) || IsSpan(t) || IsNullableValue(t) || IsQueryHandle(t) || IsEfTransaction(t) || IsEfFactory(t) || IsSemaphore(t) ? "Ref" : t.SpecialType == SpecialType.System_Boolean ? "bool" :
            // (an object the kernel knows nothing of, a pattern's variable of a class outside the subset: a reference all the same)
            t.TypeKind is TypeKind.Class or TypeKind.Interface && t.IsReferenceType ? "Ref" : "int";

        public static string ElementMap(SpecialType t) => Declared(new HeapMap
        {
            Name = "$E." + NameOf(t),
            Kind = MapKind.Elements,
            Keys = new[] { "int" },
            Value = ElementValue(t),
        }).Name;

        /// <summary>The map of an array type's elements.</summary>
        public static string Elements(ITypeSymbol array) => BoxStored(((IArrayTypeSymbol)array).ElementType) ? BoxItems : ElementMap(
            // (of a library's objects too, whose list an interface reads)
            TypeOf(((IArrayTypeSymbol)array).ElementType) == "Ref" || Sp(((IArrayTypeSymbol)array).ElementType) == SpecialType.None ? SpecialType.System_Object : Sp(((IArrayTypeSymbol)array).ElementType));

        public static (BigInteger lo, BigInteger hi) Range(SpecialType t)
        {
            var (bits, signed) = Widths[t];
            var size = BigInteger.Pow(2, bits);
            return signed ? (-(size / 2), size / 2 - 1) : (0, size - 1);
        }

        public static (BigInteger lo, BigInteger hi) Range(ITypeSymbol t) => Range(Sp(t));

        public static KExpr Number(BigInteger n) => KernelTerms.Of(MathTypes.Number(n));

        /// <summary>lo &lt;= e &lt;= hi of t.</summary>
        public static KExpr InRange(KExpr e, ITypeSymbol t)
        {
            var (lo, hi) = Range(t);
            return AndAlso(Le(Number(lo), e), Le(e, Number(hi)));
        }

        /// <summary>e wrapped around into t's range: two's complement, as Euclidean mod.</summary>
        public static KExpr Wrap(KExpr e, ITypeSymbol t)
        {
            var (lo, _) = Range(t);
            return new KOp("wrap", e, Number(lo), Number(BigInteger.Pow(2, Widths[Sp(t)].bits)));
        }

        /// <summary>
        /// A method's procedure: named by what C# tells its overloads apart by, its type, its name, the number of its type
        /// parameters and its parameters' types, each by value or by reference (M(int) and M&lt;T&gt;(int) are two methods,
        /// and so are M(int) and M(ref int)).
        /// </summary>
        public static string Name(IMethodSymbol m) =>
            Ident(m.ContainingType.ToDisplayString() + "." + (IsNested(m) ? "nested$" + m.Locations.FirstOrDefault()?.SourceSpan.Start : m.Name) + (m.Arity > 0 ? "`" + m.Arity : "") + "$" +
                  string.Join("$", m.Parameters.Select(p => (p.RefKind == RefKind.None ? "" : "ref ") + p.Type.ToDisplayString())) +
                  // (conversions of one type to several differ in what they give only)
                  (m.MethodKind == MethodKind.Conversion ? "$to$" + m.ReturnType.ToDisplayString() : ""));

        /// <summary>Methods that are one procedure: of one name (a List&lt;string&gt;'s and a List&lt;string?&gt;'s are two, their contracts differing in what may be null).</summary>
        public static readonly IEqualityComparer<IMethodSymbol> ByProcedure = EqualityComparer<IMethodSymbol>.Create((a, b) => Name(a) == Name(b), m => System.StringComparer.Ordinal.GetHashCode(Name(m)));

        /// <summary>A query clause's own parameter: the object its previous clause made, or the group of group ... into g (never null).</summary>
        /// <summary>A parameter of a value converter's lambda (HasConversion): EF never gives it null.</summary>
        public static bool IsConverterParameter(IParameterSymbol p) =>
            p.ContainingSymbol is IMethodSymbol { MethodKind: MethodKind.AnonymousFunction } fn && fn.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is AnonymousFunctionExpressionSyntax syntax && Compilation != null &&
            Compilation.ModelOf(syntax.SyntaxTree).GetOperation(syntax) is IAnonymousFunctionOperation op && Lowering.ConvertsForEf(op);

        /// <summary>A lambda's parameter the program gives no type (a query clause's too): C# infers it from what the lambda is given.</summary>
        public static bool IsInferredParameter(IParameterSymbol p) =>
            p.ContainingSymbol is IMethodSymbol { MethodKind: MethodKind.AnonymousFunction } &&
            !(p.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is ParameterSyntax { Type: not null });

        public static bool IsQueryParameter(IParameterSymbol p) =>
            p.ContainingSymbol is IMethodSymbol { MethodKind: MethodKind.AnonymousFunction } fn && !(fn.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is AnonymousFunctionExpressionSyntax) &&
            (p.Type.IsAnonymousType || p.Type.OriginalDefinition.ToDisplayString() == "System.Linq.IGrouping<TKey, TElement>");

        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<IFieldSymbol, object> _initializedLengths =
            new System.Runtime.CompilerServices.ConditionalWeakTable<IFieldSymbol, object>();

        /// <summary>
        /// The length of the array a readonly field holds, where only its initializer sets it, to an array whose
        /// length the initializer says: new T[n], an array initializer, a collection expression of elements, a string
        /// literal's ToCharArray(). Field initializers run before any code sees the object, so every built object's holds it.
        /// </summary>
        public static int? InitializedLength(ISymbol field)
        {
            // (a class's: a struct's default value has none of its initializers)
            if (!(field is IFieldSymbol { IsReadOnly: true, Type: IArrayTypeSymbol { Rank: 1 } } f) || !f.IsStatic && f.ContainingType.TypeKind != TypeKind.Class || Compilation == null)
            {
                return null;
            }
            f = f.OriginalDefinition;
            if (_initializedLengths.TryGetValue(f, out var known))
            {
                return (int?)known;
            }
            int? length = null;
            if (f.DeclaringSyntaxReferences.Length == 1 && f.DeclaringSyntaxReferences[0].GetSyntax() is VariableDeclaratorSyntax { Initializer.Value: var value } &&
                f.ContainingType.DeclaringSyntaxReferences.All(r => !Written(f, r.GetSyntax())))
            {
                length = value switch
                {
                    InvocationExpressionSyntax { Expression: MemberAccessExpressionSyntax { Name.Identifier.Text: "ToCharArray", Expression: LiteralExpressionSyntax lit }, ArgumentList.Arguments.Count: 0 }
                        when lit.IsKind(SyntaxKind.StringLiteralExpression) => lit.Token.ValueText.Length,
                    ArrayCreationExpressionSyntax { Initializer: { } init } => init.Expressions.Count,
                    ArrayCreationExpressionSyntax { Type.RankSpecifiers: [{ Sizes: [LiteralExpressionSyntax size] }] } when size.Token.Value is int n => n,
                    ImplicitArrayCreationExpressionSyntax implicitArray => implicitArray.Initializer.Expressions.Count,
                    InitializerExpressionSyntax arrayInit when arrayInit.IsKind(SyntaxKind.ArrayInitializerExpression) => arrayInit.Expressions.Count,
                    CollectionExpressionSyntax c when c.Elements.All(e => e is ExpressionElementSyntax) => c.Elements.Count,
                    _ => null,
                };
            }
            _initializedLengths.AddOrUpdate(f, length);
            return length;
        }

        /// <summary>Is the field assigned, or passed by reference, in this code (its type's)?</summary>
        public static bool Written(ISymbol f, SyntaxNode code)
        {
            var model = Compilation.ModelOf(code.SyntaxTree);
            foreach (var name in code.DescendantNodes().OfType<IdentifierNameSyntax>().Where(n => n.Identifier.Text == f.Name))
            {
                bool written = Writes.At(name, model);
                if (written && SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(name).Symbol?.OriginalDefinition, f))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>
        /// A static field whose initializer makes an object, is a string literal, or calls a method whose return type
        /// isn't nullable: never null (every write keeps it so, CSV1014).
        /// </summary>
        public static bool StaticStartsWithObject(ISymbol field) =>
            field.IsStatic && field.DeclaringSyntaxReferences.Select(r => r.GetSyntax())
                .Select(d => d is VariableDeclaratorSyntax v ? v.Initializer?.Value : (d as PropertyDeclarationSyntax)?.Initializer?.Value).Any(value =>
                // (a struct's: whatever it is, that it holds no null is proved where the type is initialized, StaticInitialization)
                value != null && FieldType(field) is { IsValueType: true } held && MathTypes.SaysNotNull(held) ||
                value is BaseObjectCreationExpressionSyntax || value is ArrayCreationExpressionSyntax ||
                value is ImplicitArrayCreationExpressionSyntax || value is CollectionExpressionSyntax ||
                value is LiteralExpressionSyntax l && l.IsKind(SyntaxKind.StringLiteralExpression) ||
                value is InvocationExpressionSyntax call && Compilation != null &&
                Compilation.ModelOf(call.SyntaxTree).GetSymbolInfo(call).Symbol is IMethodSymbol m && StaticChecks.IsNonNullableReturn(m));

        /// <summary>
        /// A class or interface whose objects have dynamic types (dtype, sub): not generic (its instantiations would share
        /// one), nor object, a data type (tags) or a delegate. Exceptions included.
        /// </summary>
        public static bool IsModeledClass(ITypeSymbol t) =>
            t is INamedTypeSymbol n && n.IsReferenceType && n.TypeKind is TypeKind.Class or TypeKind.Interface && !n.IsGenericType && n.ContainingType?.IsGenericType != true &&
            n.SpecialType != SpecialType.System_Object && !IsData(n) && !IsDelegate(n);

        /// <summary>
        /// A type whose references are known to be instances of it (Dafny's $Is of a class or a trait): a class or an
        /// interface with dynamic types. Not a string (a value here, as there).
        /// </summary>
        public static bool HasInstances(ITypeSymbol t) =>
            t != null && !IsGhost(t) && IsModeledClass(t) && !IsString(t) && TypeOf(t) == "Ref";

        /// <summary>A lambda or a local function: a unit of its own, which nothing calls as a procedure.</summary>
        public static bool IsNested(IMethodSymbol m) => m.MethodKind is MethodKind.AnonymousFunction or MethodKind.LocalFunction;

        /// <summary>The member a lambda or a local function is in (through those it is nested in): a method, a field, a property.</summary>
        public static ISymbol Enclosing(IMethodSymbol m)
        {
            ISymbol s = m;
            while (s is IMethodSymbol x && IsNested(x))
            {
                s = x.ContainingSymbol;
            }
            return s;
        }

        /// <summary>
        /// A [GhostFunction], or a lambda in one: its integers are mathematical, its parameters too, as what a specification
        /// applies it to (its arithmetic, another's value) needn't be in their types' ranges. (A lemma's variables are too,
        /// but not its parameters: each call proves they are in range. One of any integer takes a Ghost&lt;int&gt;.)
        /// </summary>
        public static bool Mathematical(IMethodSymbol m) => Enclosing(m) is IMethodSymbol e && SpecSymbols.IsGhostFunction(e);

        /// <summary>Ghost code, whose variables are mathematical: a [GhostFunction] or a lemma, or a lambda in one.</summary>
        public static bool IsGhostCode(IMethodSymbol m) => Mathematical(m) || Enclosing(m) is IMethodSymbol e && SpecSymbols.IsLemma(e);

        /// <summary>Is there no this where the method runs (a static member's lambda, or a static lambda)?</summary>
        public static bool StaticContext(IMethodSymbol m) => m.IsStatic || IsNested(m) && Enclosing(m) is ISymbol e && (e.IsStatic || e is INamedTypeSymbol);

        public static string FunctionName(IMethodSymbol m) => "f$" + Name(m);

        /// <summary>
        /// The fuel of an [Opaque] function's applications: a constant of its own, which isn't known to be a successor,
        /// so its definition, an axiom of applications at a successor, says nothing of them. Any other function's is one layer.
        /// </summary>
        public static string FuelOf(IMethodSymbol m) => SpecSymbols.IsOpaque(m?.OriginalDefinition) ? "$fuel." + FunctionName(m.OriginalDefinition) : OneLayer;

        public const string OneLayer = "$LS($LZ)";

        /// <summary>An [Opaque] function is revealed (Spec.Reveal assumes it): its fuel is one layer.</summary>
        public static string Revealed(IMethodSymbol m) => "$reveal." + FunctionName(m.OriginalDefinition);

        public static string Ident(string s)
        {
            var b = new StringBuilder();
            // (Boogie's identifiers are ASCII: another letter, σ, is its code, u03C3, as one such name stays apart from others)
            foreach (var ch in s ?? "")
            {
                if (ch < 128 && (char.IsLetterOrDigit(ch) || ch == '_' || ch == '.' || ch == '$'))
                {
                    b.Append(ch);
                }
                else if (ch >= 128 && char.IsLetterOrDigit(ch))
                {
                    b.Append("u").Append(((int)ch).ToString("X4"));
                }
                else
                {
                    b.Append('_');
                }
            }
            return b.ToString();
        }

        public static string Local(ISymbol s) => s is IParameterSymbol p ? "p$" + Ident(p.Name) : "l$" + Ident(s.Name) + "$" + s.Locations.FirstOrDefault()?.SourceSpan.Start;

        /// <summary>Is this syntax in an unchecked context (the innermost checked or unchecked around it)?</summary>
        public static bool InUnchecked(SyntaxNode at) =>
            at.AncestorsAndSelf().Select(n => n is CheckedExpressionSyntax ce ? ce.Kind() : n is CheckedStatementSyntax cs ? cs.Kind() : SyntaxKind.None)
                .FirstOrDefault(k => k != SyntaxKind.None) is SyntaxKind.UncheckedExpression or SyntaxKind.UncheckedStatement;
    }
}
