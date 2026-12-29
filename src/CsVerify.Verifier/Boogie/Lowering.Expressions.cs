using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Expressions in code: operators, conversions, fields, strings, tuples, collections through their interfaces.</summary>
    internal sealed partial class Lowering
    {
        /// <summary>
        /// A static readonly field of the program's that the kernel doesn't have as a field, or a static auto-property
        /// without a setter (the readonly field the compiler keeps it in): its value, a constant of the run's ($sf).
        /// </summary>
        private static KExpr StaticReadonly(ISymbol s)
        {
            if (!FieldEffects.IsStaticFixed(s) || s.DeclaringSyntaxReferences.Length == 0 || s is IFieldSymbol { IsConst: true } || IsField(s) || IsLockObject(s) ||
                !InSubset(s is IFieldSymbol sf ? sf.Type : ((IPropertySymbol)s).Type))
            {
                return null;
            }
            var f = (Type: s is IFieldSymbol tf ? tf.Type : ((IPropertySymbol)s).Type, OriginalDefinition: s.OriginalDefinition);
            var kind = TypeOf(f.Type) switch { "Ref" => "Ref", "int" => "Int", "bool" => "Bool", _ => null };
            if (kind == null)
            {
                return null;
            }
            var ids = KernelTypes.StaticReadonlyIds ??= new Dictionary<string, int>();
            var key = f.OriginalDefinition.ToDisplayString();
            if (!ids.TryGetValue(key, out var k))
            {
                ids[key] = k = ids.Count;
            }
            (KernelTypes.StaticReadonlyTypes ??= new Dictionary<int, ITypeSymbol>())[k] = f.Type;
            if (kind == "Ref" && IsNullable(f.Type) && NotNullable(f.Type) && StaticStartsWithObject(s))
            {
                (KernelTypes.StaticReadonlyNonNull ??= new HashSet<int>()).Add(k);
            }
            return new KOp("$sf" + kind, KLit.Of(k));
        }

        /// <summary>A tuple whose elements compare as values: integers, enums, chars and bools.</summary>
        private static bool TupleComparable(ITypeSymbol t) =>
            t is INamedTypeSymbol { IsTupleType: true } n && n.TupleElements.All(e => IsIntegral(e.Type) || e.Type.SpecialType == SpecialType.System_Boolean);

        /// <summary>A tuple's elements, in order: a tuple written here, (x, y), each value; any other, each item of it.</summary>
        private List<KExpr> TupleParts(IOperation op, LowerMode mode)
        {
            if (Unconverted(op) is ITupleOperation lit)
            {
                return lit.Elements.Select(e => Operand(e, mode)).ToList();
            }
            var v = Operand(op, mode);
            return Enumerable.Range(0, ((INamedTypeSymbol)op.Type).TupleElements.Length).Select(k => TupleItem(v, op.Type, k)).ToList();
        }

        /// <summary>A new array of <paramref name="length"/> elements, src's from <paramref name="start"/> on (Clone, a slice).</summary>
        private KExpr CopyOf(KExpr src, KExpr start, KExpr length, ITypeSymbol arrayType, SyntaxNode at)
        {
            var copy = Declare("t$" + _temps++, arrayType);
            Emit(KNew.Of(copy, arrayType, length));
            var map = Elements(arrayType);
            var row = new KVar(LinqMap("[int]" + ElementValue(map)));
            Emit(KRow.Of(map, new KVar(copy), row));
            var i = new KVar("i$k");
            Emit(KSpecStmt.AssumedFree(KQuant.ForAll("i$k", Eq(Sel(row, i), Sel(map, src, Plus(start, i)))), at, argumentAt: at));
            return new KVar(copy);
        }

        private static bool AnonymousAsObject(IOperation o) =>
            o is IConversionOperation { Conversion.IsReference: true } c && c.Operand.Type is INamedTypeSymbol { IsAnonymousType: true } && !c.Type.IsAnonymousType;

        /// <summary>An anonymous object compared with null (an OrDefault's none): the anonymous object, and whether it's ==.</summary>
        private static (IOperation anonymous, bool equals)? AnonymousVsNull(IOperation e) =>
            e is IBinaryOperation b && b.OperatorKind is BinaryOperatorKind.Equals or BinaryOperatorKind.NotEquals && b.OperatorMethod == null &&
            (AnonymousAsObject(b.LeftOperand) && Unconverted(b.RightOperand).ConstantValue is { HasValue: true, Value: null } ? Unconverted(b.LeftOperand) :
             AnonymousAsObject(b.RightOperand) && Unconverted(b.LeftOperand).ConstantValue is { HasValue: true, Value: null } ? Unconverted(b.RightOperand) : null) is IOperation a
                ? (a, b.OperatorKind == BinaryOperatorKind.Equals) : null;

        /// <summary>Math.Max, Math.Min (two arguments) and Math.Abs (one) of an integral type, or of decimals (integers in their unit).</summary>
        private static bool IntegerMath(IInvocationOperation inv) =>
            inv.TargetMethod.ContainingType?.ToDisplayString() == "System.Math" && (IsIntegral(inv.Type) || IsDecimal(inv.Type)) &&
            (inv.TargetMethod.Name is "Max" or "Min" && inv.Arguments.Length == 2 || inv.TargetMethod.Name == "Abs" && inv.Arguments.Length == 1);

        private static KExpr MinMax(string name, KExpr a, KExpr b) => Ite(new KOp(name == "Max" ? ">=" : "<=", a, b), a, b);

        // ------------------------------------------------------------------ locks

        private readonly Dictionary<CaptureId, IOperation> _captured = new Dictionary<CaptureId, IOperation>();

        /// <summary>A positional property as the type it's read at has it (its own or a base's).</summary>
        private static IPropertySymbol Actual(ITypeSymbol t, string name)
        {
            for (var s = t as INamedTypeSymbol; s != null; s = s.BaseType)
            {
                if (s.GetMembers(name).OfType<IPropertySymbol>().FirstOrDefault() is IPropertySymbol p)
                {
                    return p;
                }
            }
            return null;
        }

        /// <summary>
        /// How an expression is lowered: as code (Expr; a pattern's variable a local of the procedure), or as a
        /// specification's (Spec, of this result; a pattern's variable bound to what it matched).
        /// </summary>
        private sealed class LowerMode
        {
            public readonly bool InSpec;
            public readonly IParameterSymbol Result;

            private LowerMode(bool inSpec, IParameterSymbol result)
            {
                InSpec = inSpec;
                Result = result;
            }

            public static readonly LowerMode Code = new LowerMode(false, null);

            public static LowerMode Spec(IParameterSymbol result) => new LowerMode(true, result);
        }

        private KExpr Lower(IOperation e, LowerMode mode) => mode.InSpec ? Spec(e, mode.Result) : Expr(e);

        /// <summary>A pattern's variable given what it matched.</summary>
        private void Bind(ILocalSymbol l, KExpr v, LowerMode mode)
        {
            if (mode.InSpec)
            {
                _bound[l] = v;
            }
            else
            {
                BindInCode(l, v);
            }
        }

        /// <summary>An operand that's tested more than once: in code, in a variable of its own.</summary>
        private KExpr Operand(IOperation op, LowerMode mode)
        {
            var v = Lower(op, mode);
            if (mode.InSpec || v is KVar || v is KLit)
            {
                return v;
            }
            return Hoisted(v, op.Type);
        }

        /// <summary>An operand in a variable of its own (unless it's one, or a literal), in code or not.</summary>
        private KExpr HoistedOperand(IOperation op, LowerMode mode)
        {
            var v = Lower(op, mode);
            return v is KVar || v is KLit ? v : Hoisted(v, op.Type);
        }

        private KExpr Hoisted(KExpr v, ITypeSymbol type)
        {
            var t = Declare("t$" + _temps++, type);
            Emit(KAssign.Of(t, v));
            return new KVar(t);
        }

        private KExpr Held(KExpr v, ITypeSymbol t) => NoNulls(v, t, held: true);

        /// <summary>What a value's type says of its nulls (MathTypes.NotNullParts), true of one that says nothing. Of a value with parts, kept in a variable first.</summary>
        private KExpr NoNulls(KExpr v, ITypeSymbol t, bool held = false)
        {
            if (!(held ? MathTypes.SaysHeld(t) : MathTypes.SaysNotNull(t)))
            {
                return KLit.True;
            }
            if (IsNullable(t) && NotNullable(t))
            {
                return NotNull(v);
            }
            if (IsPair(t))
            {
                _p.AddPair((Kind(((INamedTypeSymbol)t).TypeArguments[0]), Kind(((INamedTypeSymbol)t).TypeArguments[1])));
            }
            var value = MathTerms.Math(v is KVar ? v : Hoisted(v, t));
            return KernelTerms.Of(held ? MathTypes.Held(value, t) : MathTypes.NoNulls(value, t));
        }

        /// <summary>
        /// A collection: of the subset's values, or, in a collection member's stub (written over List&lt;T&gt;), the
        /// collection it is for; null for anything else.
        /// </summary>
        private INamedTypeSymbol CollectionOf(ITypeSymbol t)
        {
            // (in a collection member's stub, the stub's own type parameters are this collection's arguments)
            if (CollectionKind(t) != null && ((INamedTypeSymbol)t).TypeArguments.Any(a => a is ITypeParameterSymbol) && _contract.IsStub && IsCollection(_m.ContainingType) &&
                SymbolEqualityComparer.Default.Equals(t.OriginalDefinition, _m.ContainingType.OriginalDefinition))
            {
                return (INamedTypeSymbol)_m.ContainingType;
            }
            return IsCollection(t) ? (INamedTypeSymbol)t : null;
        }

        /// <summary>A type as it is here: in a collection member's stub, its type parameters are the collection's arguments.</summary>
        /// <summary>A type as it is here, an array of a stub's T too (List&lt;int&gt;'s ToArray gives an int[]).</summary>
        private ITypeSymbol ActualArray(ITypeSymbol t) =>
            t is IArrayTypeSymbol { ElementType: ITypeParameterSymbol e, Rank: 1 } && !SymbolEqualityComparer.Default.Equals(Actual(e), e)
                ? KernelTypes.Compilation.CreateArrayTypeSymbol(Actual(e)) : t;

        /// <summary>A generic type of a stub's type parameters (List&lt;T&gt; in a list's stub), as this collection's are.</summary>
        private ITypeSymbol Constructed(ITypeSymbol t) =>
            t is INamedTypeSymbol { IsGenericType: true } n && n.TypeArguments.Any(a => a is ITypeParameterSymbol) && n.TypeArguments.Select(Actual).ToArray() is var args && !args.Any(a => a is ITypeParameterSymbol)
                ? n.OriginalDefinition.Construct(args) : t;

        private ITypeSymbol Actual(ITypeSymbol t) =>
            t is ITypeParameterSymbol tp && _contract.IsStub && (IsCollection(_m.ContainingType) || ReadsState(_m)) && tp.Ordinal < ((INamedTypeSymbol)_m.ContainingType).TypeArguments.Length
                ? ((INamedTypeSymbol)_m.ContainingType).TypeArguments[tp.Ordinal] : t;

        /// <summary>A collection interface's Count over a type parameter (an IReadOnlyList&lt;T&gt;'s): its elements aren't read, its Count is.</summary>
        private static bool GenericCount(IPropertyReferenceOperation p) =>
            p.Instance != null && p.Property.Name == "Count" && p.Arguments.Length == 0 && IsGenericCollection(p.Property.ContainingType);

        /// <summary>A collection interface's Count or element: of an array, a modeled collection, or the state (unknown at each read where the program implements it).</summary>
        private KExpr Ifc(IPropertyReferenceOperation p, KExpr index, KExpr of, bool inSpec)
        {
            var ifc = (INamedTypeSymbol)p.Property.ContainingType;
            var element = ifc.TypeArguments[0];
            // (the program's own implementations of any of these interfaces make reads through them unknown)
            bool fresh = new[] { "IList", "IReadOnlyList", "ICollection", "IReadOnlyCollection" }.Any(n =>
                KernelTypes.Compilation.GetTypeByMetadataName($"System.Collections.Generic.{n}`1") is INamedTypeSymbol d && ImplementedHere(d));
            // (in a specification, a read of the state's model: some value, which code's reads, each unknown, needn't agree with)
            if (inSpec)
            {
                fresh = false;
            }
            var list = (INamedTypeSymbol)KernelTypes.Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(element);
            foreach (var m in ModelsOf(list))
            {
                _p.Models[m.Name] = m;
            }
            _p.UsesState = true;
            return new KIfc
            {
                Item = index != null,
                Of = of,
                Index = index,
                Element = element,
                Fresh = fresh,
                At = p.Syntax,
                OfAt = p.Instance.Syntax,
            };
        }

        private KExpr Model(string name, INamedTypeSymbol collection, KExpr of)
        {
            var model = ModelOf(name, collection) ?? throw new NotTranslated("the model " + name);
            _p.Models[model.Name] = model;
            // (a list's items as its element type's values, where they are kept as boxes)
            return name == "Items" ? FromRow(Sel(model.Name, of), collection.TypeArguments[0]) : Sel(model.Name, of);
        }

        private string Capture(CaptureId id, ITypeSymbol type)
        {
            if (type == null || !InSubset(type))
            {
                throw new NotTranslated("a capture of " + type);
            }
            return Declare(_graphName + "c$" + id.GetHashCode(), type);
        }

        /// <summary>A field access's field, its object (null for a static field), whether that is this, and where it is.</summary>
        private (ISymbol field, KExpr instance, bool onThis, SyntaxNode at) FieldOf(IOperation access, IParameterSymbol specResult = null, bool spec = false)
        {
            var (symbol, instance) = access switch
            {
                IFieldReferenceOperation f => ((ISymbol)f.Field, f.Instance),
                IPropertyReferenceOperation p when p.Arguments.Length == 0 => (p.Property, p.Instance),
                _ => throw new NotTranslated(access.Kind.ToString()),
            };
            if (!IsField(symbol))
            {
                throw new NotTranslated("the member " + symbol.Name);
            }
            symbol = symbol.OriginalDefinition;
            _p.AddField(symbol);
            var name = (access.Syntax as MemberAccessExpressionSyntax)?.Name ?? access.Syntax;
            if (symbol.IsStatic)
            {
                if (!spec)
                {
                    Held(symbol, null, name);
                }
                return (symbol, null, false, null);
            }
            if (instance is IInstanceReferenceOperation { ReferenceKind: InstanceReferenceKind.ContainingTypeInstance })
            {
                if (!spec)
                {
                    Held(symbol, new KVar("this"), name);
                }
                return (symbol, new KVar("this"), true, instance.Syntax);
            }
            var o = spec ? Spec(instance, specResult) : Expr(instance);
            if (!spec)
            {
                Held(symbol, o, name);
            }
            return (symbol, o, false, instance.Syntax);
        }

        // ------------------------------------------------------------------ expressions (run time)

        /// <summary>
        /// The arithmetic of a value ExecuteUpdate sets, where SQL Server is the program's one provider: the server computes
        /// it, and fails the statement where it overflows (error 8115), so no wrong value is stored. Others may store one.
        /// Of the row only: what doesn't read it (c => k + 1), EF computes in C# and sends.
        /// </summary>
        private static bool OverflowsInSqlServer(SyntaxNode at)
        {
            if (KernelTypes.Ef?.SqlServerOnly != true)
            {
                return false;
            }
            var lambda = at.Ancestors().OfType<SimpleLambdaExpressionSyntax>()
                .FirstOrDefault(l => l.Parent?.Parent?.Parent is InvocationExpressionSyntax { Expression: MemberAccessExpressionSyntax { Name.Identifier.Text: "SetProperty" } });
            return lambda?.Parent.Parent.Parent is InvocationExpressionSyntax set && at.DescendantNodesAndSelf().OfType<IdentifierNameSyntax>().Any(x => x.Identifier.Text == lambda.Parameter.Identifier.Text) && KernelTypes.Compilation.ModelOf(set.SyntaxTree).GetSymbolInfo(set).Symbol is IMethodSymbol m && IsEfMethod(m);
        }

        private KMode Mode(SyntaxNode at, bool isChecked) =>
            !isChecked && InUnchecked(at) || OverflowsInSqlServer(at) ? KMode.Unchecked : _p.Ghost ? KMode.Math : isChecked ? KMode.Checked : KMode.Default;

        /// <summary>
        /// Operands, in C#'s order: where a later one is a call (or an allocation), lowered to a statement before the
        /// expression, each earlier one is evaluated into a temporary before it, so its checks (and its reads of
        /// memory) come first, as they do in C#.
        /// </summary>
        private KExpr[] Operands(params IOperation[] ops)
        {
            var values = new KExpr[ops.Length];
            var after = new int[ops.Length];
            var order = Evaluated(ops);
            foreach (int k in order)
            {
                values[k] = Expr(ops[k]);
                after[k] = _block.Stmts.Count;
            }
            int end = _block.Stmts.Count;
            foreach (int k in order.Reverse().Skip(1))
            {
                // (a struct's this is written by a call that doesn't name it, F(this, Next()))
                if (after[k] == end || values[k] is KLit || values[k] is KVar { Name: var name } && !(name == "this" && _p.StructThis) || !InSubset(ops[k].Type))
                {
                    continue;
                }
                var t = Declare("t$" + _temps++, ops[k].Type);
                _block.InsertStmt(after[k], KAssign.Of(t, values[k]));
                values[k] = new KVar(t);
            }
            return values;
        }

        /// <summary>The order operands are evaluated in: a call's arguments as written, whatever their parameters' (F(b: x, a: y)).</summary>
        private static int[] Evaluated(IOperation[] ops)
        {
            var call = ops.Select(o => (o?.Parent as IArgumentOperation)?.Parent).FirstOrDefault(p => p != null);
            var given = call switch
            {
                IInvocationOperation i => i.Arguments,
                IObjectCreationOperation o => o.Arguments,
                IPropertyReferenceOperation p => p.Arguments,
                _ => ImmutableArray<IArgumentOperation>.Empty,
            };
            return Enumerable.Range(0, ops.Length).OrderBy(k => ops[k]?.Parent is IArgumentOperation a ? given.IndexOf(a) : -1).ToArray();
        }

        /// <summary>
        /// An operand evaluated whose value nothing here uses (a library member's argument): its checks are its term's, made
        /// where a statement holds the term, so one that is only dropped would lose them.
        /// </summary>
        private void Evaluate(IOperation op)
        {
            var value = Expr(op);
            if (value != null && !(value is KVar || value is KLit))
            {
                Emit(new KEval { Value = value });
            }
        }

        /// <summary>A value of a type of the subset, evaluated here, once: itself, or a variable of its value.</summary>
        private KExpr Once(KExpr value, ITypeSymbol type)
        {
            if (value == null || value is KVar || value is KLit)
            {
                return value;
            }
            var t = Declare("t$" + _temps++, type);
            Emit(KAssign.Of(t, value));
            return new KVar(t);
        }

        /// <summary>A value kept in this variable.</summary>
        private KVar Once(string variable, KExpr value)
        {
            Emit(KAssign.Of(variable, value));
            return new KVar(variable);
        }

        /// <summary>Where an OverflowException thrown here goes, if exceptions are seen here.</summary>
        private string OverflowTarget()
        {
            var to = _cfgBlock != null && !_codeArith ? ThrowTarget(_cfgBlock.EnclosingRegion) : null;
            if (to != null)
            {
                _p.AddExceptionType(_model.Compilation.GetTypeByMetadataName("System.OverflowException"));
            }
            return to;
        }

        /// <summary>A value of an integral type made one of another, by the context's mode.</summary>
        private KConv Converted(KExpr value, ITypeSymbol from, ITypeSymbol to, SyntaxNode at, bool isChecked)
        {
            var mode = Mode(at, isChecked);
            return new KConv { Value = value, From = from, To = to, Mode = mode, At = at, ThrowsTo = mode == KMode.Checked && !Widens(from, to) ? OverflowTarget() : null };
        }

        /// <summary>Is every value of an integral type one of another?</summary>
        internal static bool Widens(ITypeSymbol from, ITypeSymbol to) => Range(from).lo >= Range(to).lo && Range(from).hi <= Range(to).hi;

        private KExpr Arith(string op, KExpr l, KExpr r, ITypeSymbol type, SyntaxNode at, bool isChecked)
        {
            // (x += y, x++ of floats: rounded, never an overflow)
            if (IsFloating(type) && op is "+" or "-" or "*" or "/")
            {
                return new KOp((op switch { "+" => "$fp.add", "-" => "$fp.sub", "*" => "$fp.mul", _ => "$fp.div" }) + FloatSize(type), AsFloat(l, type), AsFloat(r, type));
            }
            if (IsDecimal(type))
            {
                return DecimalArith(op, l, r, type, at, inSpec: false);
            }
            if (!IsIntegral(type))
            {
                throw new NotTranslated("arithmetic on " + type);
            }
            var mode = Mode(at, isChecked);
            // (checked overflow, and MinValue / -1, throw an OverflowException: where exceptions are seen, to the handlers)
            var throwsTo = mode == KMode.Checked || op is "/" or "%" ? OverflowTarget() : null;
            return new KArith
            {
                Op = op,
                Left = l,
                Right = r,
                Type = type,
                Mode = mode,
                At = at,
                ThrowsTo = throwsTo,
            };
        }

        private KExpr AsFloat(KExpr x, ITypeSymbol type) => x is KLit { Number: { } k } ? FloatLiteral((double)k, type) : x;

        private static string Op(BinaryOperatorKind k) => k switch
        {
            BinaryOperatorKind.Add => "+", BinaryOperatorKind.Subtract => "-", BinaryOperatorKind.Multiply => "*",
            BinaryOperatorKind.Divide => "/", BinaryOperatorKind.Remainder => "%",
            _ => throw new NotTranslated("the operator " + k),
        };

        private KExpr Expr(IOperation e)
        {
            if (e != null && _operandOf.TryGetValue(e, out var taken))
            {
                return taken;
            }
            if (e != null && _lending.TryGetValue(e, out var lent))
            {
                return LentHere(lent);
            }
            if (e != null && _filling.Add(e.Syntax))
            {
                try
                {
                    if (BecomesSequence(e) is ITypeSymbol element)
                    {
                        return Filled(e, Hoisted(Expr(e), e.Type), element);
                    }
                    if (GivesFilled(e))
                    {
                        return HeldBy(Hoisted(Expr(e), e.Type), (IArrayTypeSymbol)e.Type, e.Syntax);
                    }
                }
                finally
                {
                    _filling.Remove(e.Syntax);
                }
            }
            Starts(e);
            _lastStarted = e;
            if (IsDynamicOperation(e))
            {
                return DynamicValue(e);
            }
            // (a data value's, a span's: Lowering.Data's and Lowering.Spans')
            // (is a transaction open?)
            if (e is IIsPatternOperation && _failed != null && OpenTransaction(e) is var (ofContext, open))
            {
                var c = Once(ofContext);
                NotNullHere(c, ofContext, e.Syntax);
                return open ? InTx(c) : Not(InTx(c));
            }
            if (DataExpr(e, LowerMode.Code) is KExpr data)
            {
                return data;
            }
            // (a constant: its value; no form below is a constant of these types)
            if (e.ConstantValue is { HasValue: true } cv && (Scalar(e.Type) || IsFloating(e.Type) || IsNullable(e.Type)))
            {
                // (a string the program writes is a sequence written out, of its characters)
                if (cv.Value is string text)
                {
                    WrittenOut(text.Length);
                }
                return Constant(cv.Value, e.Type);
            }
            switch (e)
            {
                case IPropertyReferenceOperation pr: return DatabaseNavigation(pr, Expr) ?? ExprOfPropertyReference(e);
                case IFieldReferenceOperation: return ExprOfFieldReference(e);
                case IDefaultValueOperation: return ExprOfDefaultValue(e);
                case IInvocationOperation: return ExprOfInvocation(e);
                // (a lambda quoted as an expression tree, and typeof(T): objects of the library's, never null, that the
                // program only hands on; the lambda isn't run where it's quoted)
                case IConversionOperation { Operand: IAnonymousFunctionOperation or IFlowAnonymousFunctionOperation, Type: INamedTypeSymbol { Name: "Expression", Arity: 1 } quoted }
                    when quoted.ContainingNamespace?.ToDisplayString() == "System.Linq.Expressions":
                case ITypeOfOperation:
                    return LibraryObject();
                case IConversionOperation up: return Upcast(up, ExprOfConversion(e), inSpec: false);
                case ILocalReferenceOperation: return ExprOfLocalReference(e);
                case IParameterReferenceOperation: return ExprOfParameterReference(e);
                case IFlowCaptureReferenceOperation: return ExprOfFlowCaptureReference(e);
                case IInstanceReferenceOperation: return ExprOfInstanceReference(e);
                case ICaughtExceptionOperation: return ExprOfCaughtException(e);
                case IObjectCreationOperation: return ExprOfObjectCreation(e);
                case IParenthesizedOperation: return ExprOfParenthesized(e);
                case ISimpleAssignmentOperation: return ExprOfSimpleAssignment(e);
                case IUnaryOperation: return ExprOfUnary(e);
                case IBinaryOperation: return ExprOfBinary(Operator.Of(e));
                case ICompoundAssignmentOperation: return ExprOfCompoundAssignment(e);
                case IArrayElementReferenceOperation: return ExprOfArrayElementReference(e);
                case IIncrementOrDecrementOperation: return ExprOfIncrementOrDecrement(e);
                case IArrayCreationOperation: return ExprOfArrayCreation(e);
                case HeldValue held: return held.Value;
                case ICollectionExpressionOperation made: return CollectionExpression(made);
                case ITypeParameterObjectCreationOperation made: return NewOfTypeParameter(made);
                case IAwaitOperation: return ExprOfAwait(e);
                case IIsNullOperation: return ExprOfIsNull(e);
                case IDelegateCreationOperation: return ExprOfDelegateCreation(e);
                case IInterpolatedStringOperation: return ExprOfInterpolatedString(e);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a property reference: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfPropertyReference(IOperation e)
        {
            switch (e)
            {
                // (a static auto-property without a setter: the static readonly field it is kept in, a value that never
                // changes, not known which; not null where its type says so)
                case IPropertyReferenceOperation { Property: { IsStatic: true } fixedOnce } spr when StaticReadonly(fixedOnce) is KExpr spv:
                {
                    if (StaticInitialization.IsKnownNotNull(fixedOnce))
                    {
                        Emit(KAssume.Of(NoNulls(spv, spr.Type), Why.Stored));
                    }
                    if (IsIntegral(spr.Type))
                    {
                        Emit(KAssume.Of(InRange(spv, spr.Type), Why.Typed));
                    }
                    HeldConstants(fixedOnce, spv);
                    return spv;
                }
                // (a cancellation token's state: cancelled may change at any moment, so each read is a value of its own; whether it
                // can be is fixed)
                case IPropertyReferenceOperation tk when tk.Instance != null && IsToken(tk.Instance.Type) && tk.Property.Name == "CanBeCanceled":
                    return new KOp("$canBeCanceled", Expr(tk.Instance));
                case IPropertyReferenceOperation { Property.Name: "None", Instance: null } tn when IsToken(tn.Type):
                    return AnyToken(e);
                case IPropertyReferenceOperation { Property.Name: "Result", Instance: ILocalReferenceOperation resultOf } when _tasks.TryGetValue(resultOf.Local, out var resultTask):
                    return ResultOf(resultTask, e.Syntax);
                // (EF's entries: an entry's State, a property entry's values)
                case IPropertyReferenceOperation { Property.IsIndexer: true } when KernelTypes.Ef != null && NamedValueRead(e, null, spec: false) is KExpr ofEntry:
                    return ofEntry;
                case IPropertyReferenceOperation entryRead when EntryRead(entryRead, null, spec: false) is KExpr entryValue:
                    return entryValue;
                // (EF's tracker: Database.CurrentTransaction)
                case IPropertyReferenceOperation trackerRead when TrackerRead(trackerRead) is KExpr tracked:
                    return tracked;
                // (a context's table, ctx.Orders or ctx.Set<T>(): a reference that changes nothing; what reads it is Lowering.Ef's)
                case IPropertyReferenceOperation { Instance: { } dbi } when KernelTypes.Ef != null && DbSetEntity(e.Type) != null && KernelTypes.Ef.IsContextType(dbi.Type):
                    return ContextTable(e, dbi);
                case IPropertyReferenceOperation { Property.Name: "Current", Instance: IFlowCaptureReferenceOperation cr2 } when _forEach.TryGetValue(cr2.Id, out var fcur2):
                    return Current(fcur2);
                // (an enumerator's Current: an element, not known which)
                case IPropertyReferenceOperation { Property.Name: "Current", Instance: ILocalReferenceOperation { Local: var ecl } } ecur when _enumerators.ContainsKey(ecl) && InSubset(ecur.Type):
                    return EnumeratorCurrent(ecur);
                case IPropertyReferenceOperation { Property.Name: "Current", Instance: IFlowCaptureReferenceOperation ac } when _asyncEach.TryGetValue(ac.Id, out var acur):
                {
                    var v = Declare("t$" + _temps++, acur.Element);
                    Emit(KHavoc.Of(v));
                    if (MathTypes.SaysHeld(acur.Element))
                    {
                        Emit(KAssume.Of(Held(new KVar(v), acur.Element), Why.Stored));
                    }
                    return new KVar(v);
                }
                // (a [Pure] getter of a library object or interface, by its stub: a function of the state)
                case IPropertyReferenceOperation sp when sp.Instance != null && sp.Property.GetMethod is IMethodSymbol sg && IsStateFunction(sg):
                    Assumed(sg.OriginalDefinition);
                    return StateFunctionCall(sg, sp.Instance, sp.Arguments.OrderBy(a => a.Parameter.Ordinal).Select(a => a.Value), sp.Syntax, LowerMode.Code);
                // (a computed property: its getter, called)
                case IPropertyReferenceOperation cp when IsComputed(cp.Property) && cp.Property.GetMethod != null:
                    return Invoke(cp.Property.GetMethod, cp.Instance, cp.Arguments, cp.Syntax, null);
                // (a dictionary's Keys.Count or Values.Count: its Count)
                case IPropertyReferenceOperation { Property.Name: "Count", Instance: IPropertyReferenceOperation { Property.Name: "Keys" or "Values", Instance: { } vd } } when CollectionKind(vd.Type) == "Dictionary" && IsCollection(vd.Type):
                    return Invoke(((INamedTypeSymbol)vd.Type).GetMembers("Count").OfType<IPropertySymbol>().First().GetMethod, vd, new IArgumentOperation[0], e.Syntax, null);
                // (one whose library says that its getter changes something, or what it gives: its getter, called)
                case IPropertyReferenceOperation lg when lg.Property.GetMethod is IMethodSymbol get && _contractOf?.Invoke(get.OriginalDefinition) is Contract { Header: { } header, IsPure: false } gc &&
                                                         (header.ChangesState || gc.Requires.Count > 0 || gc.Ensures.Count > 0):
                    return Invoke(get, lg.Instance, lg.Arguments, lg.Syntax, null);
                // (a library property without a stub, Console.Out or a stream's Position: in code, each read a value of its own,
                // of its declared type, which warns but where it's shared state anyway)
                case IPropertyReferenceOperation lp when LibraryProperty(lp):
                    return LibraryPropertyRead(lp);
                // (a property that reads as a field: an auto-property, of no collection, no pair, no specification type)
                case IPropertyReferenceOperation pf when !(pf.Property.Name == "Length" && IsArray(ActualArray(pf.Instance?.Type))) && !IsString(pf.Instance?.Type) && CollectionOf(pf.Instance?.Type) == null && !IsPair(pf.Instance?.Type) && !SpecSymbols.IsCsVerifyType(pf.Instance?.Type, "Seq`1") &&
                                                      !SpecSymbols.IsCsVerifyType(pf.Instance?.Type, "Ghost`1") && !SpecSymbols.IsCsVerifyType(pf.Instance?.Type, "Map`2") && !IsCollectionInterface(pf.Property.ContainingType) && !GenericCount(pf) && !IsMemValue(pf.Instance?.Type) && !IsGivenTask(pf.Instance?.Type):
                    return FieldRead(e);
                case IPropertyReferenceOperation ir when ir.Instance != null && (IfcReads(ir.Property) || GenericCount(ir)):
                    return Ifc(ir, ir.Property.IsIndexer ? Expr(ir.Arguments[0].Value) : null, Expr(ir.Instance), inSpec: false);
                case IPropertyReferenceOperation { Property.Name: "Result", Instance: ILocalReferenceOperation rl } when _tasks.TryGetValue(rl.Local, out var rt):
                    return ResultOf(rt, e.Syntax);
                // (a list's Count and indexer: its stub's getters)
                case IPropertyReferenceOperation kp when IsPair(kp.Instance?.Type) && kp.Property.Name is "Key" or "Value":
                {
                    return Read(Pair(Expr(kp.Instance), kp.Instance.Type, kp.Property.Name), kp.Type);
                }
                // (a given task's Result: a value not known)
                case IPropertyReferenceOperation { Property.Name: "Result" } tr when tr.Instance != null && IsGivenTask(tr.Instance.Type) && InSubset(tr.Type):
                    return GivenTaskResult(tr);
                case IPropertyReferenceOperation lp when IsCollection(lp.Instance?.Type) && lp.Property.GetMethod != null:
                    return Invoke(lp.Property.GetMethod, lp.Instance, lp.Arguments, lp.Syntax, null);
                case IPropertyReferenceOperation sl when sl.Property.Name == "Length" && IsString(sl.Instance?.Type):
                    return new KLen
                    {
                        String = true,
                        Array = Expr(sl.Instance),
                        At = sl.Syntax,
                        ArrayAt = sl.Instance.Syntax,
                    };
                case IPropertyReferenceOperation sc when sc.Property.IsIndexer && IsString(sc.Instance?.Type) && sc.Arguments.Length == 1:
                    return StringChar(sc);
                case IPropertyReferenceOperation pr when pr.Property.Name == "Length" && IsArray(ActualArray(pr.Instance?.Type)):
                    return new KLen
                    {
                        Array = Expr(pr.Instance),
                        At = pr.Syntax,
                        ArrayAt = pr.Instance.Syntax,
                    };
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a field reference: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfFieldReference(IOperation e)
        {
            switch (e)
            {
                // (a lock's object read as a value, new Releaser(_s): some object, not null where declared so (no state of the kernel's))
                case IFieldReferenceOperation lockRead when IsLockObject(lockRead.Field):
                    return LockObjectRead(lockRead);
                // (a static readonly field the kernel doesn't have: a value that never changes, not known which; not null
                // where its type says so)
                case IFieldReferenceOperation { Field: { IsStatic: true, IsReadOnly: true } srr } when StaticReadonly(srr) is KExpr srv:
                {
                    if (StaticInitialization.IsKnownNotNull(srr))
                    {
                        Emit(KAssume.Of(NoNulls(srv, srr.Type), Why.Stored));
                    }
                    if (IsIntegral(srr.Type))
                    {
                        Emit(KAssume.Of(InRange(srv, srr.Type), Why.Typed));
                    }
                    // (an array only its initializer makes: of the length that says)
                    if (InitializedLength(srr) is int length)
                    {
                        Emit(KAssume.Of(AndAlso(NotNull(srv), Eq(Length(srv), KLit.Of(length))), Why.Made));
                    }
                    HeldConstants(srr, srv);
                    return srv;
                }
                // (a library's static field without a model, ValidateOptionsResult.Success: a value not known)
                case IFieldReferenceOperation { Field: { IsStatic: true, IsConst: false } shared } when shared.DeclaringSyntaxReferences.Length == 0 && !IsField(shared) && InSubset(shared.Type):
                {
                    var span = e.Syntax.GetLocation().GetLineSpan();
                    if (!_p.Warnings.Any(w => w.Span.Equals(span)))
                    {
                        _p.AddWarning(new VerificationDiagnostic("CSV1900", false, $"field '{shared.Name}' of {shared.ContainingType.Name} is not modeled; its value is unknown", span));
                    }
                    return Unknown(null, shared.Type, notNull: true);
                }
                case IFieldReferenceOperation _:
                    return FieldRead(e);
                default: return ExprOther(e);
            }
        }

        /// <summary>A field's value (or an auto-property's, its field's): an atomic one's, an [Owns] field's, any other's.</summary>
        private KExpr FieldRead(IOperation e)
        {
            var (field, instance, onThis, instanceAt) = FieldOf(e);
            if (Atomics.IsAtomic(field) && !(_p.IsCtor && onThis))
            {
                return AtomicRead(field, instance, onThis, e.Syntax);
            }
            if (KernelTypes.Trees && SpecSymbols.IsOwnsField(field) && instance != null)
            {
                // (what an [Owns] field holds is in its container's tree, and isn't its root: it's owned)
                var t = Declare("t$" + _temps++, FieldType(field));
                var read = new KField
                {
                    Field = field,
                    Instance = instance,
                    OnThis = onThis,
                    At = e.Syntax,
                    InstanceAt = instanceAt,
                };
                Emit(KAssign.Of(t, read));
                var r = new KVar("$root");
                Emit(KAssume.Of(
                OrElse(IsNull(new KVar(t)),
AndAlso(Eq(Sel(r, new KVar(t)), Sel(r, instance)), Ne(Sel(r, new KVar(t)), new KVar(t)))), Why.Linear));
                return new KVar(t);
            }
            return Read(Unbox(new KField
            {
                Field = field,
                Instance = instance,
                OnThis = onThis,
                At = e.Syntax,
                InstanceAt = instanceAt,
            }, FieldType(field), e.Type), e.Type);
        }

        /// <summary>
        /// What code reads from a field, an array's element or a part of a value (a tuple's, a record's, a pair's) of a
        /// class's type is an instance of it, or null (Dafny's $Is of a field and of an element): said of the value read,
        /// where it is read.
        /// </summary>
        private KExpr Read(KExpr value, ITypeSymbol type)
        {
            if (!HasInstances(type) || _cfgBlock == null || _inSpecTest)
            {
                return value;
            }
            var t = Declare("t$" + _temps++, type);
            Emit(KAssign.Of(t, value));
            StaticType(new KVar(t), type.WithNullableAnnotation(NullableAnnotation.None), inSpec: false);
            return new KVar(t);
        }

        /// <summary>Expr of a default value: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfDefaultValue(IOperation e)
        {
            switch (e)
            {
                // (default(CancellationToken), CancellationToken.None: a token, of whatever state)
                case IDefaultValueOperation dt when IsToken(dt.Type):
                    return AnyToken(e);
                // (a type parameter's: null of one that is a reference; else what the type it stands for has, not known here)
                case IDefaultValueOperation dt when IsRefParameter(dt.Type): return KLit.Null;
                case IDefaultValueOperation dt when IsTypeParameter(dt.Type): return Unknown(null, dt.Type, notNull: false);
                default: return ExprOther(e);
            }
        }

        /// <summary>new T() of a type parameter: code not known runs, and gives an object, of a class not known (of no constraint, a value).</summary>
        private KExpr NewOfTypeParameter(ITypeParameterObjectCreationOperation made)
        {
            if (made.Initializer != null || !IsGenericParameter(made.Type))
            {
                throw new NotTranslated("'" + made.Syntax + "'");
            }
            _p.HavocsAll = true;
            _p.CallsDelegates = true;
            Emit(new KHavocAll { At = made.Syntax });
            var t = Unknown(null, made.Type, notNull: false);
            if (IsRefParameter(made.Type))
            {
                Emit(KAssume.Of(NotNull(t), Why.Library));
            }
            return t;
        }

        /// <summary>
        /// A collection expression, [x, y]: an array of its elements, also where a sequence or a read-only interface is
        /// wanted (C# makes an object of its own, that reads as one); a list, an ICollection or an IList: a new list, each
        /// added to it in order. With a spread, [..xs, y]: an array not known, of no fewer elements than are written.
        /// </summary>
        private KExpr CollectionExpression(ICollectionExpressionOperation made)
        {
            var spreads = made.Elements.OfType<ISpreadOperation>().ToList();
            var element = made.Type is IArrayTypeSymbol { IsSZArray: true } array ? array.ElementType
                : made.Type is INamedTypeSymbol { Arity: 1 } n && (IsSequence(n) || IsCollectionInterface(n) && n.Name is "IReadOnlyList" or "IReadOnlyCollection") ? n.TypeArguments[0]
                : null;
            if (element != null)
            {
                var type = _model.Compilation.CreateArrayTypeSymbol(element, elementNullableAnnotation: element.NullableAnnotation);
                if (!IsArray(type))
                {
                    throw new NotTranslated("a collection expression of " + element);
                }
                var t = Declare("t$" + _temps++, type);
                if (spreads.Count == 0)
                {
                    var elements = Operands(made.Elements.ToArray());
                    Emit(KNew.Of(t, type, KLit.Of(elements.Length), elements: elements));
                    WrittenOut(elements.Length);
                }
                else
                {
                    foreach (var e in made.Elements)
                    {
                        if (e is not ISpreadOperation spread)
                        {
                            Evaluate(e);
                            continue;
                        }
                        var from = Unconverted(spread.Operand);
                        if (!(IsArray(from.Type) || IsCollection(from.Type) || IsCollectionInterface(from.Type) || IsSequence(from.Type)))
                        {
                            throw new NotTranslated("a spread of " + from.Type);
                        }
                        var given = Once(Expr(from), from.Type);
                        Emit(KCheck.Of(NotNull(given), "CSV1013", from.Syntax, $"'{from.Syntax}' might be null in '{made.Syntax}'"));
                        // (a sequence's code runs, called from here)
                        if (!IsArray(from.Type) && !IsCollection(from.Type))
                        {
                            _p.HavocsAll = true;
                            _p.CallsDelegates = true;
                            Emit(new KHavocAll { At = from.Syntax, Enumerates = true });
                        }
                    }
                    var size = Unknown(_model.Compilation.GetSpecialType(SpecialType.System_Int32));
                    Emit(KAssume.Of(Le(KLit.Of(made.Elements.Length - spreads.Count), size), Why.Made));
                    var map = Elements(type);
                    Emit(KNew.Of(t, type, size));
                    Emit(KRow.Of(map, new KVar(t), new KVar(LinqMap("[int]" + ElementValue(map)))));
                }
                if (!IsArray(made.Type))
                {
                    var seen = Declare("t$" + _temps++, made.Type);
                    Emit(KAssign.Of(seen, new KVar(t)));
                    return new KVar(seen);
                }
                return new KVar(t);
            }
            if (spreads.Count == 0 && IsCollection(made.Type) && made.ConstructMethod is { MethodKind: MethodKind.Constructor, Parameters.Length: 0 } ctor)
            {
                WrittenOut(made.Elements.Length);
                var list = Invoke(ctor, null, new List<IArgumentOperation>(), made.Syntax, null);
                var add = made.Type.GetMembers("Add").OfType<IMethodSymbol>().FirstOrDefault(m => m.Parameters.Length == 1);
                foreach (var e in made.Elements)
                {
                    Invoke(add ?? throw new NotTranslated("a collection expression of " + made.Type), new HeldValue(made, list), new List<IArgumentOperation> { new OperatorArgument(add.Parameters[0], e) }, e.Syntax, null);
                }
                return list;
            }
            throw new NotTranslated("a collection expression of " + made.Type);
        }

        /// <summary>Expr of a invocation: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfInvocation(IOperation e)
        {
            switch (e)
            {
                // (a with expression's copy of an object of a sealed record class)
                case IInvocationOperation { TargetMethod.Name: "<Clone>$", Instance: { } original } copy when IsValueObject(original.Type) && IsClass(original.Type):
                    return CopyOf(copy);
                case IInvocationOperation { TargetMethod.Name: "Set", Instance: { } dbs, Arguments.Length: 0 } when KernelTypes.Ef != null && DbSetEntity(e.Type) != null && KernelTypes.Ef.IsContextType(dbs.Type):
                    return ContextTable(e, dbs);
                // (Math.Max, Min and Abs of integers: Abs(MinValue) throws, as checked negation does)
                case IInvocationOperation im when IntegerMath(im):
                    return IntegerMathCall(im);
                case IInvocationOperation own when SpecSymbols.IsCsVerifyType(own.TargetMethod.ContainingType, "Own"):
                    return Own(own);
                // (a dictionary's value of a key, or a default: of its models, as its TryGetValue's contract has them)
                case IInvocationOperation gv when IsValueOrDefault(gv, out var held):
                    return ValueOrDefault(gv, held);
                // (what a delegate accepts, in a [Pure] function's body, an invariant's: mathematics, as a specification reads it)
                case IInvocationOperation dp when SpecSymbols.IsSpecClass(dp.TargetMethod.ContainingType) && dp.TargetMethod.Name is "Total" && dp.Arguments.Length == 1 &&
                                                  (_contract.IsPure || _p.Ghost) && IsFunc(Unconverted(dp.Arguments[0].Value).Type):
                    return Spec(dp, null);
                // (a quantifier in code, a [Pure] or ghost function's body: mathematics, its reads checked over its range)
                case IInvocationOperation q when SpecSymbols.IsSpecClass(q.TargetMethod.ContainingType) && q.TargetMethod.Name is "Forall" or "Exists" && q.Arguments.Length == 3:
                    // (read as the source has it: the graph lowers its lambda)
                    return Spec(OperationAt(q.Syntax) as IInvocationOperation ?? q, null);
                case IInvocationOperation mv when mv.TargetMethod.Name == "MoveNext" && mv.Instance is IFlowCaptureReferenceOperation ev && _forEach.TryGetValue(ev.Id, out ForEach fv) && fv.Version != null:
                    return MoveNextOfEnumerator(fv);
                // (an enumerator the kernel doesn't look into: its MoveNext may run the program's code, which may change
                // anything; whether there's another isn't known)
                case IInvocationOperation om when om.TargetMethod.Name == "MoveNext" && om.Instance is IFlowCaptureReferenceOperation eo && _forEach.TryGetValue(eo.Id, out var fo) && fo.Opaque:
                    return MoveNextOfAnyEnumerable(om, fo);
                case IInvocationOperation mn when mn.TargetMethod.Name == "MoveNext" && mn.Instance is IFlowCaptureReferenceOperation er && _forEach.TryGetValue(er.Id, out var fm):
                    // (a lambda of its query runs here, and may throw)
                    if (fm.Query != null && StepThrows(fm))
                    {
                        MayThrow();
                    }
                    if (fm.Stepped)
                    {
                        return MoveNextOfQuery(fm);
                    }
                    return Lt(new KVar(fm.Index), LengthOf(fm));
                // (object.ReferenceEquals(a, b): == of the two objects)
                case IInvocationOperation re when re.TargetMethod is { Name: "ReferenceEquals", IsStatic: true, ContainingType.SpecialType: SpecialType.System_Object } && re.Arguments.Length == 2 &&
                                                  re.Arguments.All(a => InSubset(a.Value.Type)):
                    return ReferenceEqualsCall(re);
                case IInvocationOperation gl when SpecSymbols.GenericLaw(gl, out var lv) is string law:
                    return Law(law, Operands(lv), lv[0].Type);
                case IInvocationOperation when QueryValue(e) is KExpr query:
                    return query;
                case IInvocationOperation call:
                    return Call(call);
                default: return ExprOther(e);
            }
        }

        private KExpr MoveNextOfEnumerator(ForEach fv)
        {
            // (the list may not have changed since: MoveNext throws if it has; whether there's another, unknown)
            var what = CollectionKind(fv.Collection) switch { "Dictionary" => "dictionary", "HashSet" => "set", "Stack" => "stack", "Queue" => "queue", _ => "list" };
            Emit(KCheck.Of(
                Eq(Sel(VersionMap, new KVar(fv.Array)), new KVar(fv.Version)),
                "CSV1001",
                fv.At,
                $"the {what} may have changed while it is enumerated: MoveNext would throw InvalidOperationException (collection was modified)"));
            var more = Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Boolean));
            Emit(KHavoc.Of(more));
            // (it gives at most the Count it had where the loop began (a dictionary's Remove may go on while it's
            // enumerated, the version as it was); all of them where the Count is still that)
            if (fv.Size0 != null)
            {
                var (i, n0) = (new KVar(fv.Index), new KVar(fv.Size0));
                Emit(KAssume.Of(Implies(new KVar(more), Lt(i, n0)), Why.Library));
                Emit(KAssume.Of(Implies(AndAlso(Not(new KVar(more)), Eq(LengthOf(fv), n0)), Eq(i, n0)), Why.Library));
            }
            return new KVar(more);
        }

        /// <summary>Expr of a conversion: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfConversion(IOperation e)
        {
            switch (e)
            {
                // (a throw expression's value, as the control flow graph has it after the branch that throws: never reached)
                case IConversionOperation { Operand.Kind: OperationKind.None, Syntax: Microsoft.CodeAnalysis.CSharp.Syntax.ThrowExpressionSyntax } th:
                {
                    Emit(KAssume.Of(KLit.False, Why.Path));
                    return Unknown(null, th.Type, false);
                }
                // (one of an EF entry's values by its column's name, cast to its type)
                case IConversionOperation when KernelTypes.Ef != null && NamedValueRead(e, null, spec: false) is KExpr named:
                    return named;
                // (a conversion the program declares: a call of its method)
                // (a value as a ghost one: ghost code, mathematics in code too)
                case IConversionOperation { OperatorMethod: { } toGhost } gc when IsGhost(toGhost.ContainingType):
                    return Spec(gc.Operand, null);
                case IConversionOperation uc when UserConversion(uc.OperatorMethod):
                    if (uc.OperatorMethod.Parameters[0].Type.IsValueType && !SymbolEqualityComparer.Default.Equals(uc.OperatorMethod.Parameters[0].Type, uc.Operand.Type))
                    {
                        throw new NotTranslated("a conversion lifted to " + uc.Type); // (of a nullable: no call where it has no value)
                    }
                    return OperatorCall(uc.OperatorMethod, uc.Syntax, uc.Operand);
                // (a dictionary's keys or its values, kept as a collection: a view of it, one object for the dictionary, neither
                // an array nor a list; what it holds is read where it is read, through its interface)
                case IConversionOperation { IsImplicit: true, Conversion.IsReference: true, Operand: IPropertyReferenceOperation { Property.Name: "Keys" or "Values", Instance: { } whole } part } vc
                    when CollectionKind(whole.Type) == "Dictionary" && IsCollection(whole.Type) && (IsCollectionInterface(vc.Type) || IsSequence(vc.Type)):
                {
                    var d = Expr(whole);
                    Emit(KCheck.Of(NotNull(d), "CSV1013", whole.Syntax, $"'{whole.Syntax}' might be null in '{part.Syntax}'"));
                    var of = "$dview." + part.Property.Name;
                    _p.AddFunction($"function {of}(d: Ref): Ref;");
                    _p.AddFunction($"axiom (forall d: Ref :: {{ {of}(d) }} {of}(d) != null && !$arr({of}(d)) && !$coll({of}(d)));", "$arr", "$coll");
                    var view = Declare("t$" + _temps++, vc.Type);
                    Emit(KHavoc.Of(view));
                    Emit(KAssume.Of(Eq(new KVar(view), new KOp(of, d)), Why.Made));
                    return new KVar(view);
                }
                // (a transaction as an object, compared with null: itself)
                case IConversionOperation { IsImplicit: true, Conversion.IsReference: true } txc when IsEfTransaction(txc.Operand.Type):
                    return Expr(txc.Operand);
                case IConversionOperation cc when Unconverted(cc) is IPropertyReferenceOperation { Property.Name: "Current", Instance: IFlowCaptureReferenceOperation cr } && _forEach.TryGetValue(cr.Id, out var fcur):
                {
                    var el = Current(fcur);
                    return SymbolEqualityComparer.Default.Equals(cc.Type, fcur.Element) ? el : Converted(el, fcur.Element, cc.Type, cc.Syntax, cc.IsChecked);
                }
                case IConversionOperation conv when conv.Conversion.IsIdentity || conv.IsImplicit && IsIntegral(conv.Type) && IsIntegral(conv.Operand.Type) && conv.Conversion.IsNumeric:
                    return Expr(conv.Operand);
                // (a data value as an object: an object of its own, which no other is known to be, though they be equal values)
                case IConversionOperation dobj when dobj.IsImplicit && IsData(dobj.Operand.Type) && dobj.Type.SpecialType == SpecialType.System_Object:
                    return DataAsObject(dobj);
                // (an array or a modeled collection as a collection interface: what it is goes with it)
                case IConversionOperation ci when ci.IsImplicit && IsCollectionInterface(ci.Type) && (IsArray(ci.Operand.Type) || IsCollection(ci.Operand.Type)):
                    return AsCollectionInterface(ci);
                case IConversionOperation conv when Upcast(conv):
                {
                    if (conv.Operand.ConstantValue.HasValue)
                    {
                        return KLit.Null;
                    }
                    var up = Expr(conv.Operand);
                    // (the static type it gives up: its value is an instance of it, which says what answers a member an
                    // override may answer, read of it from here on)
                    if (conv.Conversion.IsReference && IsModeledClass(conv.Type))
                    {
                        StaticType(up, conv.Operand.Type, inSpec: false);
                    }
                    return up;
                }
                // (a target-typed conditional, Sh s = c ? new S1() : new S2(): each branch already converted)
                case IConversionOperation tt when tt.IsImplicit && tt.OperatorMethod == null && SymbolEqualityComparer.Default.Equals(tt.Type, tt.Operand.Type):
                    return Expr(tt.Operand);
                // (and an enum's: an integer of its underlying type)
                case IConversionOperation conv when IsIntegral(conv.Type) && IsIntegral(conv.Operand.Type) && (conv.Conversion.IsNumeric || conv.Type.TypeKind == TypeKind.Enum || conv.Operand.Type.TypeKind == TypeKind.Enum):
                    return Converted(Expr(conv.Operand), conv.Operand.Type, conv.Type, conv.Syntax, conv.IsChecked);
                // ((T[])a.Clone(): a new array of a's length, its elements a's)
                case IConversionOperation { Operand: IInvocationOperation { TargetMethod.Name: "Clone", Arguments.Length: 0, Instance: { } ci } } cc
                    when IsArray(cc.Type) && IsArray(ci.Type) && SymbolEqualityComparer.Default.Equals(cc.Type, ci.Type) && !_p.MemViews:
                {
                    var src = Expr(ci);
                    Emit(KCheck.Of(NotNull(src), "CSV1013", ci.Syntax, $"'{ci.Syntax}' might be null in '{cc.Operand.Syntax}'"));
                    return CopyOf(src, KLit.Zero, Length(src), cc.Type, cc.Syntax);
                }
                // (a value boxed, as object or an interface it has: an object of its own, not null, which no other is known to be)
                case IConversionOperation bx when bx.IsImplicit && bx.Operand.Type?.IsValueType == true && !bx.Type.IsValueType && InSubset(bx.Operand.Type) && TypeOf(bx.Type) == "Ref":
                    return Boxed(bx);
                // (a new one of values the kernel has no collection of: a library's object, of contents not known)
                case IConversionOperation { Operand: IObjectCreationOperation { Initializer: null, Arguments.Length: 0 } made } rn
                    when rn.IsImplicit && IsDictionaryInterface(rn.Type) && made.Type.Name == "Dictionary" && made.Type.DeclaringSyntaxReferences.Length == 0 && !IsCollection(made.Type):
                    return LibraryObject();
                // (a dictionary read through IReadOnlyDictionary: the same reference, whose contents its members don't say)
                case IConversionOperation ro when ro.IsImplicit && ro.Conversion.IsReference && IsDictionaryInterface(ro.Type) && IsCollection(ro.Operand.Type):
                    return Expr(ro.Operand);
                // (a task, or a library's object, as object or an interface it has: the same reference)
                case IConversionOperation tr when tr.IsImplicit && tr.Conversion.IsReference && (IsGivenTask(tr.Operand.Type) || IsLibraryObject(tr.Operand.Type) ||
                                                  IsSequence(tr.Type) && (IsCollection(tr.Operand.Type) || IsArray(tr.Operand.Type))) && TypeOf(tr.Type) == "Ref":
                    return Expr(tr.Operand);
                // (a type parameter's value as an object: its box, or itself, not known; null only where the value may be)
                case IConversionOperation tb when tb.IsImplicit && tb.OperatorMethod == null && IsTypeParameter(tb.Operand.Type) && TypeOf(tb.Type) == "Ref":
                {
                    Evaluate(tb.Operand);
                    var box = Unknown(tb.Type);
                    if (((ITypeParameterSymbol)tb.Operand.Type).HasNotNullConstraint && tb.Operand.Type.NullableAnnotation != NullableAnnotation.Annotated)
                    {
                        Emit(KAssume.Of(NotNull(box), Why.Typed));
                    }
                    return box;
                }
                // (a cast to a type parameter: the object, where it is one; which type the parameter is isn't known here)
                case IConversionOperation tp when !tp.IsImplicit && tp.OperatorMethod == null && IsRefParameter(tp.Type) && tp.Operand.Type != null && InSubset(tp.Operand.Type) && TypeOf(tp.Operand.Type) == "Ref":
                {
                    var given = Expr(tp.Operand);
                    _p.AddWarning(new VerificationDiagnostic("CSV1900", false, $"'{tp.Syntax}': whether it is a {tp.Type.Name}, or throws InvalidCastException, isn't checked", tp.Syntax.GetLocation().GetLineSpan()));
                    MayThrow();
                    return given;
                }
                // (a library's own conversion of a value, which the kernel has no model of: DateTime to DateTimeOffset)
                case IConversionOperation { OperatorMethod: { } library, Conversion.IsNullable: false } lc when LibraryOperatorOfValues(library, lc.Operand):
                    return LibraryOperator(library, lc.Operand);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a local reference: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfLocalReference(IOperation e)
        {
            switch (e)
            {
                // (a query kept in a local, read as a value: the query, QueryAsValue)
                case ILocalReferenceOperation lazy when _lazyQueries.TryGetValue(lazy.Local, out var kept) && kept is IInvocationOperation query && IsSequence(lazy.Local.Type) &&
                                                        QueryAsValue(query, lazy.Local.Type) is KExpr asValue:
                    return asValue;
                case ILocalReferenceOperation l when InSubset(l.Local.Type) && l.Local.RefKind == RefKind.None: return Now(Declare(l.Local, l.Local.Type), l.Local.Type, l.Syntax);
                case ILocalReferenceOperation rr when _refAlias.TryGetValue(rr.Local, out var ra):
                    if (ra.Var != null)
                    {
                        return Now(ra.Var, rr.Local.Type, rr.Syntax);
                    }
                    HeldCell(ra.Array, rr.Syntax, write: false);
                    var alongside = InSpec(rr.Syntax) ? null : Concurrent ? KLit.True : Running();
                    return ra.Read(rr.Syntax, alongside);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a parameter reference: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfParameterReference(IOperation e)
        {
            switch (e)
            {
                // (a source helper's parameter: what its call gives it)
                case IParameterReferenceOperation hp when _helperArguments.TryGetValue(hp.Parameter.OriginalDefinition, out var ha): return Expr(ha);
                case IParameterReferenceOperation ap when _assigned.TryGetValue(ap.Parameter, out var apLocal): return Now(apLocal, ap.Parameter.Type, ap.Syntax);
                // (a compiled query's lambda's, where it's called: its argument)
                case IParameterReferenceOperation cq when _compiledParams.Contains(cq.Parameter): return new KVar("q$" + cq.Parameter.Name);
                case IParameterReferenceOperation pc when IsPrimaryParameter(pc.Parameter) && !_p.IsCtor: return PrimaryRead(pc.Parameter);
                case IParameterReferenceOperation p when InSubset(p.Parameter.Type) && (p.Parameter.RefKind is RefKind.None or RefKind.Ref or RefKind.Out || p.Parameter.RefKind == RefKind.In && (IsMemView(p.Parameter.Type) || InValue(p.Parameter))):
                    return Now(Local(p.Parameter), p.Parameter.Type, p.Syntax);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a flow capture reference: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfFlowCaptureReference(IOperation e)
        {
            switch (e)
            {
                // (this, captured: this, read where it is used (handed over there, in its constructor))
                case IFlowCaptureReferenceOperation self when CapturedThis(self) is IOperation instance: return Expr(instance);
                case IFlowCaptureReferenceOperation r:
                    Initialized(r);
                    return new KVar(Capture(r.Id, r.Type));
                default: return ExprOther(e);
            }
        }

        /// <summary>
        /// The objects an initializer is setting members of (an object's, or a with's), by the capture each is kept in,
        /// with its class, which has an invariant, and the expression that builds it.
        /// </summary>
        private readonly Dictionary<CaptureId, (ITypeSymbol type, SyntaxNode at)> _initializing = new Dictionary<CaptureId, (ITypeSymbol, SyntaxNode)>();

        /// <summary>An object made whose initializer is yet to run: its invariant is proved once it has (Initialized).</summary>
        private void Initializing(IOperation made, ITypeSymbol type)
        {
            if (!(made.Parent is IFlowCaptureOperation capture))
            {
                throw new NotTranslated($"'{made.Syntax}', an initializer of {type.Name}, which has an invariant, in this place");
            }
            _initializing[capture.Id] = (type, made.Syntax);
        }

        /// <summary>
        /// An object read whose initializer was setting its members (it isn't the one a member is being set of): the
        /// initializer has run, the object is built, and its invariant is proved.
        /// </summary>
        private void Initialized(IFlowCaptureReferenceOperation r)
        {
            if (!_initializing.TryGetValue(r.Id, out var made) || r.Parent is IMemberReferenceOperation member && member.Parent is IAssignmentOperation set && set.Target == member)
            {
                return;
            }
            _initializing.Remove(r.Id);
            if (IsData(made.type))
            {
                ProveValid(new KVar(Capture(r.Id, r.Type)), made.type, made.at);
                return;
            }
            Emit(new KConstructed { Var = Capture(r.Id, r.Type), Type = made.type, Prove = true, At = made.at });
        }

        /// <summary>
        /// this, where an operand is the flow graph's capture of it (taken before a later operand that branches): it
        /// never changes, so the capture is no variable of its own. Else null.
        /// </summary>
        private IOperation CapturedThis(IOperation operand) =>
            operand is IFlowCaptureReferenceOperation r && _captured.TryGetValue(r.Id, out var kept) &&
            kept is IInstanceReferenceOperation { ReferenceKind: InstanceReferenceKind.ContainingTypeInstance } ? kept : null;

        /// <summary>What a property pattern matches, while its getter's call is lowered (the call's receiver).</summary>
        private KExpr _patternInput;

        /// <summary>Expr of a instance reference: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfInstanceReference(IOperation e)
        {
            switch (e)
            {
                case IInstanceReferenceOperation { ReferenceKind: InstanceReferenceKind.ContainingTypeInstance } when !_p.IsCtor:
                    return new KVar("this");
                // (this, in a constructor, as a value: handed over, which takes a built object, CSV1015)
                case IInstanceReferenceOperation ti when _p.IsCtor && ti.ReferenceKind == InstanceReferenceKind.ContainingTypeInstance:
                    return ThisInConstructor(ti.Syntax);
                // (a property pattern's receiver: what it matches)
                case IInstanceReferenceOperation { ReferenceKind: InstanceReferenceKind.PatternInput } when _patternInput != null:
                    return _patternInput;
                case IInstanceReferenceOperation _:
                    throw new NotTranslated(_p.IsCtor ? "this, escaping its constructor" : "an instance reference");
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a caught exception: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfCaughtException(IOperation e)
        {
            switch (e)
            {
                // (in a catch: the exception it caught)
                case ICaughtExceptionOperation _:
                    return new KVar("ex$");
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a object creation: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfObjectCreation(IOperation e)
        {
            switch (e)
            {
                // (a new exception of the library's: its arguments' values aren't kept, only what is in the kernel is checked)
                // (a list: its stub's constructor, which gives a new one)
                // (a set or a dictionary made with a comparer)
                case IObjectCreationOperation wc when IsCollection(wc.Type) && wc.Initializer == null && wc.Constructor != null && ComparerOf(wc) is { } comparer &&
                                                      !(_contractOf?.Invoke(wc.Constructor.OriginalDefinition) is Contract { IsStub: true }):
                    return MadeWithComparer(wc, comparer);
                // (a collection made of another's elements, new Dictionary<K, V>(other), where no stub says more)
                case IObjectCreationOperation cc when IsCollection(cc.Type) && cc.Initializer == null && cc.Constructor != null && cc.Arguments.Length == 1 &&
                                                      !(_contractOf?.Invoke(cc.Constructor.OriginalDefinition) is Contract { IsStub: true }) && Copied(cc.Arguments[0].Value) is { } copied:
                    return CollectionCopy(cc, copied);
                case IObjectCreationOperation lo when IsCollection(lo.Type) && lo.Initializer == null && lo.Constructor != null:
                    // (with an initializer, the elements it writes out: added one by one after this)
                    if (lo.Syntax is BaseObjectCreationExpressionSyntax { Initializer: { } written } && written.IsKind(SyntaxKind.CollectionInitializerExpression))
                    {
                        WrittenOut(written.Expressions.Count);
                    }
                    return ComparesByDefault(Invoke(lo.Constructor, null, lo.Arguments, lo.Syntax, null));
                // (a pair: a value whose Key and Value are these)
                case IObjectCreationOperation { Initializer: null, Arguments.Length: 2 } np when IsPair(np.Type):
                {
                    var parts = Operands(np.Arguments.OrderBy(a => a.Parameter.Ordinal).Select(a => a.Value).ToArray());
                    var pair = Declare("t$" + _temps++, np.Type);
                    Emit(KHavoc.Of(pair));
                    Emit(KAssume.Of(AndAlso(NotNull(new KVar(pair)), AndAlso(Eq(Pair(new KVar(pair), np.Type, "Key"), parts[0]), Eq(Pair(new KVar(pair), np.Type, "Value"), parts[1]))), Why.Made));
                    return new KVar(pair);
                }
                // (a struct's constructor: the value it gives)
                case IObjectCreationOperation sc when IsStruct(sc.Type) && sc.Initializer == null && sc.Constructor != null && !sc.Constructor.IsImplicitlyDeclared:
                    return Invoke(sc.Constructor, null, sc.Arguments, sc.Syntax, null);
                case IObjectCreationOperation ne when IsException(ne.Type) && !IsClass(ne.Type) && ne.Initializer == null:
                    return NewLibraryException(ne);
                // (a library object: a new reference, of no fields of the program's; its constructor's arguments read)
                // (new string(c, n), new string(chars): a string of the library's, not null, of what length its arguments say where they do)
                case IObjectCreationOperation ns when IsString(ns.Type) && ns.Initializer == null && ns.Constructor != null && ns.Arguments.All(x => InSubset(x.Value.Type) && x.Parameter.RefKind == RefKind.None):
                    return NewString(ns);
                case IObjectCreationOperation lob when (IsLibraryObject(lob.Type) || IsLibraryStruct(lob.Type) || lob.Type.SpecialType == SpecialType.System_Object) && lob.Initializer == null && lob.Constructor != null &&
                                                       lob.Arguments.All(x => InSubset(x.Value.Type) && x.Parameter.RefKind == RefKind.None && (x.Value.Type?.TypeKind != TypeKind.Delegate || IsFunc(x.Parameter.Type))):
                    return NewLibraryObject(lob);
                case IObjectCreationOperation oc when IsClass(oc.Type) && oc.Initializer == null && oc.Constructor != null:
                    return NewObject(oc);
                // (a library value the kernel doesn't look into, new TimeSpan(...), new DateTime(...): its arguments read, its value not known)
                case IObjectCreationOperation ov when IsOpaqueValue(ov.Type) && ov.Initializer == null && ov.Arguments.All(a => a.Parameter.RefKind == RefKind.None && InSubset(a.Value.Type)):
                    return NewOpaqueValue(ov);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a parenthesized: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfParenthesized(IOperation e)
        {
            switch (e)
            {
                case IParenthesizedOperation par: return Expr(par.Operand);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a simple assignment: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfSimpleAssignment(IOperation e)
        {
            switch (e)
            {
                // (an assignment as an expression, (x = 10) > 5: written, then its value)
                case ISimpleAssignmentOperation sa when !sa.IsRef && InSubset(sa.Type) && sa.Target is ILocalReferenceOperation or IParameterReferenceOperation or IFieldReferenceOperation or IArrayElementReferenceOperation:
                    return AssignmentValue(sa);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a unary: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfUnary(IOperation e)
        {
            switch (e)
            {
                // (not lifted: of a nullable operand it is no call of the operator where that has no value)
                case IUnaryOperation uo when UserOperator(uo.OperatorMethod) && !uo.IsLifted:
                    return OperatorCall(uo.OperatorMethod, uo.Syntax, uo.Operand);
                case IUnaryOperation u when u.OperatorKind == UnaryOperatorKind.Not: return Not(Expr(u.Operand));
                case IUnaryOperation bn when bn.OperatorKind == UnaryOperatorKind.BitwiseNegation && IsIntegral(bn.Type): return Complement(Expr(bn.Operand), bn.Type);
                case IUnaryOperation u when u.OperatorKind == UnaryOperatorKind.Plus: return Expr(u.Operand);
                case IUnaryOperation u when u.OperatorKind == UnaryOperatorKind.Minus && IsIntegral(u.Type):
                    return Arith("-", KLit.Zero, Expr(u.Operand), u.Type, u.Syntax, u.IsChecked);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a binary: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfBinary(Operator x)
        {
            switch (x)
            {
                case { } en when ComparedByKey(en) is { } entity:
                {
                    var v = Operands(en.LeftOperand, en.RightOperand);
                    var same = SameByKey(v[0], v[1], entity);
                    return en.OperatorKind == BinaryOperatorKind.Equals ? same : Not(same);
                }
                case { } bo when UserOperator(bo.OperatorMethod) && !bo.IsLifted:
                    return OperatorCall(bo.OperatorMethod, bo.Syntax, bo.LeftOperand, bo.RightOperand);
                case { } b when b.OperatorMethod == null && !(IsString(b.Type) && b.OperatorKind == BinaryOperatorKind.Add) && (InSubset(b.LeftOperand.Type) && InSubset(b.RightOperand.Type) ||
                                             b.OperatorKind is BinaryOperatorKind.Equals or BinaryOperatorKind.NotEquals && (RefOperand(b.LeftOperand) || RefOperand(b.RightOperand))):
                    return Binary(b);
                // (a record compared with null by its own ==: is it null?)
                case { OperatorKind: BinaryOperatorKind.Equals or BinaryOperatorKind.NotEquals, OperatorMethod: { IsImplicitlyDeclared: true, ContainingType: { IsRecord: true, TypeKind: TypeKind.Class } record } } rn
                    when IsClass(record) && (IsNullLiteral(rn.LeftOperand) || IsNullLiteral(rn.RightOperand)):
                {
                    var isNull = IsNull(Expr(Unconverted(IsNullLiteral(rn.LeftOperand) ? rn.RightOperand : rn.LeftOperand)));
                    return rn.OperatorKind == BinaryOperatorKind.Equals ? isNull : Not(isNull);
                }
                // (a string + something else, "line " + n: the other's text, ToString's, is a string not known)
                case { } so when so.OperatorKind == BinaryOperatorKind.Add && IsString(so.Type) &&
                                              IsString(Unconverted(so.LeftOperand).Type) != IsString(Unconverted(so.RightOperand).Type):
                    return StringConcatenation(so);
                case { } sb when IsString(sb.LeftOperand.Type) && IsString(sb.RightOperand.Type) &&
                                             (sb.OperatorMethod == null || IsString(sb.OperatorMethod.ContainingType)) &&
                                             sb.OperatorKind is BinaryOperatorKind.Equals or BinaryOperatorKind.NotEquals or BinaryOperatorKind.Add:
                    return StringOperator(sb);
                // (anonymous objects compared as objects: their references, not known (the kernel's values are one per contents))
                case { } ac when ac.OperatorKind is BinaryOperatorKind.Equals or BinaryOperatorKind.NotEquals && AnonymousAsObject(ac.LeftOperand) && AnonymousAsObject(ac.RightOperand):
                    return AnonymousObjectsCompared(ac);
                // (a library's own operator of values, which the kernel has no model of: TimeSpan * double)
                case { IsLifted: false, OperatorMethod: { } library } lb when LibraryOperatorOfValues(library, lb.LeftOperand, lb.RightOperand):
                    return LibraryOperator(library, lb.LeftOperand, lb.RightOperand);
                default: return ExprOther(x.Operation);
            }
        }

        private static bool IsNullLiteral(IOperation op) => Unconverted(op).ConstantValue is { HasValue: true, Value: null };

        /// <summary>An operator the program declares (not a record's ==, which is its fields').</summary>
        private static bool UserOperator(IMethodSymbol m) =>
            m is { IsImplicitlyDeclared: false, MethodKind: MethodKind.UserDefinedOperator } && m.DeclaringSyntaxReferences.Length > 0 || UserConversion(m);

        /// <summary>A conversion the program declares (not CsVerify's own: a Ghost&lt;T&gt;'s is its value).</summary>
        internal static bool UserConversion(IMethodSymbol m) =>
            m is { MethodKind: MethodKind.Conversion } && m.DeclaringSyntaxReferences.Length > 0 && m.ContainingNamespace?.ToDisplayString() != SpecSymbols.Namespace;

        /// <summary>a + b of a user-defined operator: a call of its method, op_Addition(a, b), by its contract.</summary>
        private KExpr OperatorCall(IMethodSymbol op, SyntaxNode at, params IOperation[] operands) =>
            Invoke(op, null, operands.Select((x, i) => (IArgumentOperation)new OperatorArgument(op.Parameters[i], x)).ToList(), at, null);

        /// <summary>Expr of a array element reference: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfArrayElementReference(IOperation e)
        {
            switch (e)
            {
                case IArrayElementReferenceOperation el when IsArray(el.ArrayReference.Type) && el.Indices.Length == 1:
                    return ArrayElement(el);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a compound assignment: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfCompoundAssignment(IOperation e)
        {
            switch (e)
            {
                // (x += y as a value: assigned, as a statement assigns it, then its value)
                case ICompoundAssignmentOperation ca when InSubset(ca.Type) && ca.Target is ILocalReferenceOperation or IParameterReferenceOperation or IFieldReferenceOperation or IArrayElementReferenceOperation:
                    return AssignmentValue(ca);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a increment or decrement: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfIncrementOrDecrement(IOperation e)
        {
            switch (e)
            {
                // (n++ and ++n as values: stored, as a statement stores it; the value before, or after)
                case IIncrementOrDecrementOperation iv when IsIntegral(iv.Type):
                    return IncrementValue(iv);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a array creation: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfArrayCreation(IOperation e)
        {
            switch (e)
            {
                // (a rectangular array: each size not negative (CSV1003), its lengths, and its initializer's cells)
                case IArrayCreationOperation mc when IsMultiArray(mc.Type) && mc.DimensionSizes.Length == ((IArrayTypeSymbol)mc.Type).Rank:
                    return NewRectangularArray(mc);
                case IArrayCreationOperation ac when IsArray(ac.Type) && ac.DimensionSizes.Length == 1:
                    return NewArray(ac);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a await: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfAwait(IOperation e)
        {
            switch (e)
            {
                case IAwaitOperation aw:
                    return Await(aw) ?? throw new NotTranslated("an await of nothing, as a value");
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a is null: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfIsNull(IOperation e)
        {
            switch (e)
            {
                // (an enumerator, where its loop's finally disposes of it: MoveNext was called on it)
                case IIsNullOperation { Operand: var en } when EnumeratorOf(en) is IFlowCaptureReferenceOperation er && _forEach.TryGetValue(er.Id, out var fe) && fe.Opaque:
                    return KLit.False;
                case IIsNullOperation isNull:
                    return IsNull(Expr(Unconverted(isNull.Operand)));
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a delegate creation: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfDelegateCreation(IOperation e)
        {
            if (_p.IsCtor && e is IDelegateCreationOperation { Target: var target })
            {
                HandsOverThis(target is IMethodReferenceOperation { Method: { MethodKind: MethodKind.LocalFunction } local }
                    ? local.DeclaringSyntaxReferences.Select(r => OperationAt(r.GetSyntax())).FirstOrDefault() : LambdaOf(target) ?? target);
            }
            switch (e)
            {
                // (a method group made a delegate of a contract: its contract checked against the type's, CSV1029;
                // the delegate a new reference, its code not known)
                case IDelegateCreationOperation cg when Contracted(cg.Type) && cg.Target is IMethodReferenceOperation cgm:
                    return MethodGroupOfContractType(cg, cgm);
                case IDelegateCreationOperation cd when Contracted(cd.Type) && LambdaOf(cd.Target) != null:
                    return LambdaOfContractType(cd);
                // (a library's delegate type, which says nothing of what it is given: a lambda that needs nothing of it)
                case IDelegateCreationOperation ld when IsLibraryDelegate(ld.Type) && LambdaOf(ld.Target) is { } lf && _contractOf?.Invoke(lf.Symbol) is not { OwnRequires.Count: > 0 }:
                    return LambdaOfContractType(ld);
                case IDelegateCreationOperation dc when IsFunc(dc.Type) && LambdaOf(dc.Target) is IAnonymousFunctionOperation af:
                    return Lambda(dc, af);
                case IDelegateCreationOperation mg when IsFunc(mg.Type) && mg.Target is IMethodReferenceOperation mr &&
                                                       (!mr.Method.IsGenericMethod || mr.Method.IsStatic && mr.Method.DeclaringSyntaxReferences.Length == 0 || mr.Method.IsStatic && mr.Method.OriginalDefinition.TypeParameters.All(IsGenericParameter) &&
                                                        mr.Method.OriginalDefinition.TypeParameters.Zip(mr.Method.TypeArguments).All(x => Instantiates(x.First, x.Second))) &&
                                                       (mr.Method.IsStatic || mr.Instance != null && IsRef(mr.Instance.Type)) &&
                                                       !SymbolEqualityComparer.Default.Equals(mr.Method.OriginalDefinition, _m.OriginalDefinition):
                    if (mr.Method.Parameters.Any(x => FilledParameter(x) != null))
                    {
                        Emit(KCheck.Of(KLit.False, "CSV1014", mg.Syntax, $"'{mg.Syntax}' takes a params array whose elements are not nullable, which a call of the delegate doesn't check: use a lambda"));
                    }
                    // (what a method gives of a type parameter's isn't checked: a default(T) may be returned)
                    if (mr.Method.OriginalDefinition.ReturnType is ITypeParameterSymbol { IsValueType: false } && MathTypes.SaysHeld(((INamedTypeSymbol)mg.Type).DelegateInvokeMethod.ReturnType))
                    {
                        Emit(KCheck.Of(KLit.False, "CSV1014", mg.Syntax, $"'{mg.Syntax}' might return null, which {mg.Type.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)} says it doesn't: its result is a type parameter's"));
                    }
                    return MethodGroup(mg, mr.Method, mr.Method.IsStatic ? null : mr.Instance);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of a interpolated string: its forms, in order; any other as ExprOther.</summary>
        private KExpr ExprOfInterpolatedString(IOperation e)
        {
            switch (e)
            {
                // ($"...{x}...": its holes evaluated, in order, as they'd throw; a string, not null, of contents not known)
                case IInterpolatedStringOperation istr:
                    return InterpolatedString(istr);
                default: return ExprOther(e);
            }
        }

        /// <summary>Expr of an operation none of the forms above is.</summary>
        private KExpr ExprOther(IOperation e)
        {
            if (e.ConstantValue.HasValue && e.ConstantValue.Value == null && (e.Type == null || IsNullable(e.Type) || IsRefParameter(e.Type)))
            {
                return KLit.Null;
            }
            // (a query on a context's set, as a value: an object, not null; what it reads is read where it runs, #129)
            if (QueryValue(e) is KExpr query)
            {
                return query;
            }
            // (a ?? [], a?.B ?? [], where nothing is run to make the other: what is there, else the other, new)
            if (e is ICoalesceOperation { Value: var maybe, WhenNull: var otherwise } && MakesNew(otherwise))
            {
                var there = Hoisted(MaybeNull(maybe), maybe.Type);
                return Ite(NotNull(there), there, Hoisted(Expr(otherwise), e.Type));
            }
            // (a library's own operator of a value, which the kernel has no model of: -TimeSpan)
            if (e is IUnaryOperation { IsLifted: false, OperatorMethod: { } unary } lu && LibraryOperatorOfValues(unary, lu.Operand))
            {
                return LibraryOperator(unary, lu.Operand);
            }
            throw new NotTranslated(e.Kind + " '" + e.Syntax + "'");
        }

        /// <summary>An empty collection made on the spot: making it where it isn't needed changes nothing.</summary>
        private static bool MakesNew(IOperation e) => Unconverted(e) is ICollectionExpressionOperation { Elements.Length: 0 };

        /// <summary>The value of a, or of a?.B: null where a is, whose member is read by place.</summary>
        private KExpr MaybeNull(IOperation e)
        {
            if (Unconverted(e) is not IConditionalAccessOperation ca)
            {
                return Expr(e);
            }
            if (ca.WhenNotNull is not IPropertyReferenceOperation { Instance: IConditionalAccessInstanceOperation } and not IFieldReferenceOperation { Instance: IConditionalAccessInstanceOperation } ||
                !IsNullable(ca.Operation.Type) || !IsNullable(ca.Type))
            {
                throw new NotTranslated(ca.Kind + " '" + ca.Syntax + "'");
            }
            var of = Hoisted(MaybeNull(ca.Operation), ca.Operation.Type);
            _conditionalInstances.Push(of);
            try
            {
                return Ite(NotNull(of), Spec(ca.WhenNotNull, null), Null);
            }
            finally
            {
                _conditionalInstances.Pop();
            }
        }

        /// <summary>A library's operator given values and strings only, which gives one: it reaches none of the program's objects.</summary>
        private static bool LibraryOperatorOfValues(IMethodSymbol op, params IOperation[] operands) =>
            op.MethodKind is MethodKind.UserDefinedOperator or MethodKind.Conversion && op.DeclaringSyntaxReferences.Length == 0 &&
            operands.Select(x => x.Type).Append(op.ReturnType).All(t => t != null && (t.IsValueType || IsString(t)) && InSubset(t));

        /// <summary>
        /// Such an operator applied: its operands evaluated; it changes nothing the program reads, what it gives is a
        /// value not known (nor that it gives the same again), and it may throw.
        /// </summary>
        private KExpr LibraryOperator(IMethodSymbol op, params IOperation[] operands)
        {
            var values = Operands(operands);
            for (int k = 0; k < values.Length; k++)
            {
                // (each kept in a variable: a value nothing reads is checked of nothing)
                if (!(values[k] is KLit || values[k] is KVar))
                {
                    Emit(KAssign.Of(Declare("t$" + _temps++, operands[k].Type), values[k]));
                }
            }
            MayThrow();
            var r = Declare("t$" + _temps++, op.ReturnType);
            Emit(KHavoc.Of(r));
            if (MathTypes.SaysNotNull(op.ReturnType))
            {
                Emit(KAssume.Of(NoNulls(new KVar(r), op.ReturnType), Why.Contract));
            }
            return new KVar(r);
        }

        /// <summary>A lock's object read as a value: some object, not null where declared so (no state of the kernel's).</summary>
        private KExpr LockObjectRead(IFieldReferenceOperation lockRead)
        {
            if (lockRead.Instance != null && !(lockRead.Instance is IInstanceReferenceOperation))
            {
                Evaluate(lockRead.Instance);
            }
            var lt = Declare("t$" + _temps++, lockRead.Type);
            Emit(KHavoc.Of(lt));
            if (NotNullable(lockRead.Field.Type) && (!lockRead.Field.IsStatic || StaticInitialization.IsKnownNotNull(lockRead.Field)))
            {
                Emit(KAssume.Of(NotNull(new KVar(lt)), Why.Stored));
            }
            return new KVar(lt);
        }

        /// <summary>A cancellation token of whatever state.</summary>
        private KExpr AnyToken(IOperation e)
        {
            var tt = Declare("t$" + _temps++, e.Type);
            Emit(KHavoc.Of(tt));
            return new KVar(tt);
        }

        /// <summary>A context's table: its context not null; a reference, not null, that changes nothing.</summary>
        private KExpr ContextTable(IOperation e, IOperation ctx)
        {
            var cv = Expr(ctx);
            Emit(KCheck.Of(NotNull(cv), "CSV1013", ctx.Syntax, $"'{ctx.Syntax}' might be null in '{e.Syntax}'"));
            var table = Declare("t$" + _temps++, e.Type);
            Emit(KHavoc.Of(table));
            Emit(KAssume.Of(NotNull(new KVar(table)), Why.Library));
            return new KVar(table);
        }

        private KExpr MethodGroupOfContractType(IDelegateCreationOperation cg, IMethodReferenceOperation cgm)
        {
            var receiver = cgm.Instance != null && !(cgm.Instance is IInstanceReferenceOperation) ? Expr(cgm.Instance) : null;
            // (its contract against the delegate type's, behavioural subtyping: it accepts all the type does, and
            // gives what the type says where the type's precondition holds)
            if (Refines(cgm.Method, ((INamedTypeSymbol)cg.Type).DelegateInvokeMethod, receiver) is (KExpr accepts, KExpr gives))
            {
                Emit(KCheck.Of(
                    accepts,
                    "CSV1029",
                    cg.Syntax,
                    notAssumedAfter: true,
                    message: $"'{cgm.Method.Name}' made a '{cg.Type.Name}': its precondition might not accept every argument the delegate type's does"));
                Emit(KCheck.Of(
                    gives,
                    "CSV1029",
                    cg.Syntax,
                    notAssumedAfter: true,
                    message: $"'{cgm.Method.Name}' made a '{cg.Type.Name}': its postcondition might not give what the delegate type's says"));
            }
            else
            {
                Emit(KCheck.Of(
                    KLit.False,
                    "CSV1029",
                    cg.Syntax,
                    notAssumedAfter: true,
                    message: $"'{cgm.Method.Name}' made a '{cg.Type.Name}': its contract, or the delegate type's, depends on state, so it isn't known to keep the type's (use a lambda)"));
            }
            var t = Declare("t$" + _temps++, cg.Type);
            Emit(KHavoc.Of(t));
            Emit(KAssume.Of(NotNull(new KVar(t)), Why.Made));
            return new KVar(t);
        }

        private KExpr Boxed(IConversionOperation bx)
        {
            var value = Declare("t$" + _temps++, bx.Operand.Type);
            Emit(KAssign.Of(value, Expr(bx.Operand)));
            // (a box is of a value of its type: ghost code's may not be one)
            if (IsGhostCode(_m))
            {
                Emit(new KInRange { Value = new KVar(value), Type = bx.Operand.Type, At = bx.Syntax });
            }
            var boxed = Declare("t$" + _temps++, bx.Type);
            Emit(KHavoc.Of(boxed));
            // (a nullable value's box: null where it has no value, else the box of its value)
            if (IsNullableValue(bx.Operand.Type))
            {
                var some = NotNull(new KVar(value));
                Emit(KAssume.Of(Eq(NotNull(new KVar(boxed)), some), Why.Made));
                if (Unboxed(new KVar(boxed), Underlying(bx.Operand.Type)) is var (isValueBox, valueHeld))
                {
                    Emit(KAssume.Of(Implies(some, AndAlso(isValueBox, Eq(valueHeld, NullableValue(new KVar(value), bx.Operand.Type)))), Why.Made));
                }
                return new KVar(boxed);
            }
            Emit(KAssume.Of(NotNull(new KVar(boxed)), Why.Made));
            // (a box of its type, holding the value: what a pattern that unboxes it reads, Unboxed)
            if (Unboxed(new KVar(boxed), bx.Operand.Type) is var (isBox, held))
            {
                Emit(KAssume.Of(AndAlso(isBox, Eq(held, new KVar(value))), Why.Made));
            }
            return new KVar(boxed);
        }

        private KExpr NewOpaqueValue(IObjectCreationOperation ov)
        {
            foreach (var a in ov.Arguments.OrderBy(a => a.Parameter.Ordinal))
            {
                Emit(KAssign.Of(Declare("t$" + _temps++, a.Value.Type), Expr(a.Value)));
            }
            // (a library's code, where there is any: DateTime(2000, 13, 1))
            if (ov.Constructor?.IsImplicitlyDeclared == false)
            {
                MayThrow();
            }
            var made = Declare("t$" + _temps++, ov.Type);
            Emit(KHavoc.Of(made));
            return new KVar(made);
        }

        private KExpr AnonymousObjectsCompared(Operator ac)
        {
            Evaluate(Unconverted(ac.LeftOperand));
            Evaluate(Unconverted(ac.RightOperand));
            var same = Declare("t$" + _temps++, ac.Type);
            Emit(KHavoc.Of(same));
            return new KVar(same);
        }

        private KExpr InterpolatedString(IInterpolatedStringOperation istr)
        {
            foreach (var part in istr.Parts.OfType<IInterpolationOperation>())
            {
                if (!InSubset(part.Expression.Type) && !(Unconverted(part.Expression) is var u && InSubset(u.Type)))
                {
                    throw new NotTranslated("a hole of " + part.Expression.Type);
                }
                // (read into a variable: its checks are where it's read)
                var hole = InSubset(part.Expression.Type) ? part.Expression : Unconverted(part.Expression);
                Emit(KAssign.Of(Declare("t$" + _temps++, hole.Type), Expr(hole)));
                MadeString(hole);
                if (part.Alignment != null)
                {
                    Evaluate(part.Alignment);
                }
            }
            var str = Declare("t$" + _temps++, istr.Type);
            Emit(KHavoc.Of(str));
            Emit(KAssume.Of(NotNull(new KVar(str)), Why.Library));
            return new KVar(str);
        }

        private KExpr LambdaOfContractType(IDelegateCreationOperation cd)
        {
            // (a lambda made a delegate with a contract: proved against it on its own; here, a new reference)
            var t = Declare("t$" + _temps++, cd.Type);
            Emit(new KNewObj
            {
                Var = t,
                Type = cd.Type,
                At = cd.Syntax,
                Args = new KExpr[0],
                ArgsAt = new SyntaxNode[0],
            });
            return new KVar(t);
        }

        /// <summary>
        /// The program writes out a sequence of so many elements (a display, in Dafny a literal): its length is a
        /// literal, though no number in the text, and a running value over that many elements unfolds without fuel
        /// (Lowering.Linq's Recurs).
        /// </summary>
        private void WrittenOut(int elements) => Emit(KAssume.Of(Eq(Literal(Number(elements)), Number(elements)), Why.Made));

        /// <summary>A term marked a literal, Dafny's LitInt: the term itself, for the triggers that ask for one.</summary>
        private static KExpr Literal(KExpr term) => new KOp("$lit", term);

        private KExpr NewArray(IArrayCreationOperation ac)
        {
            var v = Operands(new[] { ac.DimensionSizes[0] }.Concat(ac.Initializer?.ElementValues ?? Enumerable.Empty<IOperation>()).ToArray());
            var size = v[0];
            var elements = ac.Initializer == null ? null : v.Skip(1).ToArray();
            // (each element is stored in the array: a null, as any store of one, is reported; an implicit params array's
            // where the call hands it over)
            var element = ((IArrayTypeSymbol)ac.Type).ElementType;
            for (int k = 0; elements != null && !ac.IsImplicit && !_p.Ghost && !InSpec(ac.Syntax) && MathTypes.SaysHeld(element) && k < elements.Length; k++)
            {
                var given = ac.Initializer.ElementValues[k];
                if (Unconverted(given) is not (IObjectCreationOperation or { ConstantValue: { HasValue: true, Value: not null } }))
                {
                    Emit(KCheck.Of(Held(elements[k], element), "CSV1014", given.Syntax, $"'{given.Syntax}' might store null in an array of {element.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)}, which is not nullable"));
                }
            }
            var t = Declare("t$" + _temps++, ac.Type);
            // (a negative size throws an OverflowException)
            if (ac.DimensionSizes[0].ConstantValue is not { HasValue: true, Value: >= 0 } && OverflowTarget() is string to)
            {
                Emit(new KFork { Overflow = Le(KLit.Zero, size), Target = to });
            }
            Emit(KNew.Of(t, ac.Type, size, elements: elements));
            if (elements != null)
            {
                WrittenOut(elements.Length);
            }
            return new KVar(t);
        }

        private KExpr NewRectangularArray(IArrayCreationOperation mc)
        {
            var sizes = Operands(mc.DimensionSizes.ToArray());
            foreach (var s in sizes)
            {
                Emit(KCheck.Of(Le(KLit.Zero, s), "CSV1003", mc.Syntax, $"array size in '{mc.Syntax}' might be negative"));
            }
            var t = Declare("t$" + _temps++, mc.Type);
            Emit(KNew.Of(t, mc.Type, Product(sizes)));
            for (int d = 0; d < sizes.Length; d++)
            {
                Emit(KAssume.Of(Eq(new KOp("$dim", new KVar(t), KLit.Of(d)), sizes[d]), Why.Made));
            }
            if (mc.Initializer != null)
            {
                Fill(mc.Initializer, new List<KExpr>(), sizes, t, mc);
            }
            return new KVar(t);
        }

        private void Fill(IArrayInitializerOperation init, List<KExpr> prefix, KExpr[] sizes, string t, IArrayCreationOperation mc)
        {
            for (int i = 0; i < init.ElementValues.Length; i++)
            {
                var at = new List<KExpr>(prefix) { KLit.Of(i) };
                if (at.Count < sizes.Length)
                {
                    Fill((IArrayInitializerOperation)init.ElementValues[i], at, sizes, t, mc);
                }
                else
                {
                    Emit(new KStore
                    {
                        Unchecked = true,
                        Array = new KVar(t),
                        Index = CellOf(at),
                        Value = Expr(init.ElementValues[i]),
                        ArrayType = mc.Type,
                        At = mc.Syntax,
                        ArrayAt = mc.Syntax,
                    });
                }
            }
        }

        private KExpr StringOperator(Operator sb)
        {
            var v = Operands(sb.LeftOperand, sb.RightOperand);
            return RelationalStrings(sb, StringBinary(sb.OperatorKind, v[0], v[1]), v[0], v[1]);
        }

        /// <summary>A value made a string runs its ToString: one that may be the program's may throw, and where it may write is a call that may change anything.</summary>
        private void MadeString(IOperation value)
        {
            if (Unconverted(value).Type is { SpecialType: SpecialType.None or SpecialType.System_Object } shown && !(shown.IsValueType && shown.DeclaringSyntaxReferences.Length == 0) && shown.TypeKind != TypeKind.Enum)
            {
                MayThrow();
            }
            if (KernelTypes.StringOfWrites?.Invoke(Unconverted(value).Type) == true && !_p.Ghost && !_contract.IsPure && !_contract.IsLemma)
            {
                _p.HavocsAll = true;
                _p.CallsDelegates = true;
                Emit(new KHavocAll { At = value.Syntax });
            }
        }

        private KExpr StringConcatenation(Operator so)
        {
            var stringLeft = IsString(Unconverted(so.LeftOperand).Type);
            var str = Expr(stringLeft ? so.LeftOperand : so.RightOperand);
            var other = Unconverted(stringLeft ? so.RightOperand : so.LeftOperand);
            if (!InSubset(other.Type))
            {
                throw new NotTranslated("a string + " + other.Type);
            }
            Evaluate(other);
            MadeString(other);
            var text = Declare("t$" + _temps++, so.Type);
            Emit(KHavoc.Of(text));
            Emit(KAssume.Of(NotNull(new KVar(text)), Why.Library));
            return stringLeft ? StringBinary(BinaryOperatorKind.Add, str, new KVar(text)) : StringBinary(BinaryOperatorKind.Add, new KVar(text), str);
        }

        private KExpr IncrementValue(IIncrementOrDecrementOperation iv)
        {
            var before = Declare("t$" + _temps++, iv.Type);
            var after = Declare("t$" + _temps++, iv.Type);
            AssignTo(iv.Target, () =>
            {
                Emit(KAssign.Of(before, Expr(iv.Target)));
                Emit(KAssign.Of(
                    after,
                    Arith(iv.Kind == OperationKind.Increment ? "+" : "-", new KVar(before), KLit.One, iv.Type, iv.Syntax, iv.IsChecked)));
                return new KVar(after);
            });
            return new KVar(iv.IsPostfix ? before : after);
        }

        private KExpr StringChar(IPropertyReferenceOperation sc)
        {
            var v = Operands(sc.Instance, sc.Arguments[0].Value);
            return new KElem
            {
                String = true,
                Array = v[0],
                Index = v[1],
                At = sc.Syntax,
                ArrayAt = sc.Instance.Syntax,
            };
        }

        private KExpr GivenTaskResult(IPropertyReferenceOperation tr)
        {
            Evaluate(tr.Instance);
            var r = Declare("t$" + _temps++, tr.Type);
            Emit(KHavoc.Of(r));
            return new KVar(r);
        }

        private KExpr ArrayElement(IArrayElementReferenceOperation el)
        {
            var v = Operands(el.ArrayReference, el.Indices[0]);
            HeldCell(v[0], el.Syntax, write: false);
            return Read(new KElem
            {
                Array = v[0],
                Index = v[1],
                ArrayType = el.ArrayReference.Type,
                At = el.Syntax,
                ArrayAt = el.ArrayReference.Syntax,
                Alongside = InSpec(el.Syntax) ? null : Concurrent ? KLit.True : Running(),
            }, el.Type);
        }

        private KExpr AsCollectionInterface(IConversionOperation ci)
        {
            var t = Declare("t$" + _temps++, ci.Type);
            Emit(KAssign.Of(t, Expr(ci.Operand)));
            Emit(KAssume.Of(OrElse(IsNull(new KVar(t)), OfKind(new KVar(t), ci.Operand.Type)), Why.Typed));
            return new KVar(t);
        }

        private KExpr DataAsObject(IConversionOperation dobj)
        {
            return DataObject(Expr(dobj.Operand), dobj.Operand.Type, dobj.Type);
        }

        /// <summary>A data value as an object of this type (object, a type parameter): a reference of its own, which holds it.</summary>
        private KExpr DataObject(KExpr data, ITypeSymbol of, ITypeSymbol type)
        {
            var value = Declare("t$" + _temps++, of);
            Emit(KAssign.Of(value, data));
            var t = Declare("t$" + _temps++, type);
            Emit(KHavoc.Of(t));
            Emit(KAssume.Of(Eq(IsNull(new KVar(t)), IsNull(new KVar(value))), Why.Made));
            // (it holds the value: what a cast back gives)
            if (Unboxed(new KVar(t), of) is var (isOne, held))
            {
                Emit(KAssume.Of(Implies(NotNull(new KVar(t)), AndAlso(isOne, Eq(held, new KVar(value)))), Why.Made));
            }
            return new KVar(t);
        }

        /// <summary>
        /// A binary operator applied to two operands: x op y, or the x op y that x op= y assigns (C# 12.21.4), at the
        /// assignment's type.
        /// </summary>
        private sealed class Operator
        {
            public BinaryOperatorKind OperatorKind;
            public IMethodSymbol OperatorMethod;
            public bool IsLifted, IsChecked;
            public IOperation LeftOperand, RightOperand, Operation;
            public ITypeSymbol Type;
            public SyntaxNode Syntax;

            public static Operator Of(IOperation e) => e switch
            {
                IBinaryOperation b => new Operator
                {
                    OperatorKind = b.OperatorKind, OperatorMethod = b.OperatorMethod, IsLifted = b.IsLifted, IsChecked = b.IsChecked,
                    LeftOperand = b.LeftOperand, RightOperand = b.RightOperand, Operation = b, Type = b.Type, Syntax = b.Syntax,
                },
                ICompoundAssignmentOperation c => new Operator
                {
                    OperatorKind = c.OperatorKind, OperatorMethod = c.OperatorMethod, IsLifted = c.IsLifted, IsChecked = c.IsChecked,
                    LeftOperand = c.Target, RightOperand = c.Value, Operation = c, Type = c.Type, Syntax = c.Syntax,
                },
                _ => null,
            };
        }

        /// <summary>What x op= y assigns: x op y, lowered as that binary expression is.</summary>
        private KExpr Application(ICompoundAssignmentOperation ca)
        {
            // (through a conversion of the program's, x = (T)((U)x op y): the conversions are calls no operand stands for)
            if (ca.InConversion.IsUserDefined || ca.OutConversion.IsUserDefined)
            {
                throw new NotTranslated("a compound assignment through a user-defined conversion");
            }
            var x = Operator.Of(ca);
            return DataExprOfBinary(x) ?? ExprOfBinary(x);
        }

        private KExpr AssignmentValue(ICompoundAssignmentOperation ca)
        {
            var t = Declare("t$" + _temps++, ca.Type);
            AssignTo(ca.Target, () => Once(t, Application(ca)));
            return new KVar(t);
        }

        private KExpr AssignmentValue(ISimpleAssignmentOperation sa)
        {
            var t = Declare("t$" + _temps++, sa.Type);
            AssignTo(sa.Target, () => Once(t, Expr(sa.Value)));
            return new KVar(t);
        }

        private KExpr ReferenceEqualsCall(IInvocationOperation re)
        {
            var ordered = re.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            var a0 = Declare("t$" + _temps++, ordered[0].Value.Type);
            Emit(KAssign.Of(a0, Expr(ordered[0].Value)));
            return Eq(new KVar(a0), Expr(ordered[1].Value));
        }

        private KExpr NewObject(IObjectCreationOperation oc)
        {
            var ctor = oc.Constructor.OriginalDefinition;
            bool isImplicit = ctor.IsImplicitlyDeclared;
            if (!isImplicit && !_isProcedure(ctor))
            {
                throw new NotTranslated("a call of " + oc.Type.Name + "'s constructor" + (_contractOf?.Invoke(ctor) is Contract c && BoogieTranslator.WhyNot(ctor, c) is string why ? ": " + why : ""));
            }
            if (!isImplicit)
            {
                _p.AddCall(ctor);
            }
            var ordered = oc.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            var args = Operands(ordered.Select(a => a.Value).ToArray());
            // (a generic class's constructor takes boxes for its T: new Box<int>(3))
            for (int k = 0; k < args.Length; k++)
            {
                NotNullTypeArgument(args[k], ordered[k].Parameter, ordered[k].Value.Syntax);
                args[k] = Box(args[k], ctor.Parameters[ordered[k].Parameter.Ordinal].Type, ordered[k].Parameter.Type);
            }
            var t = Declare("t$" + _temps++, oc.Type);
            foreach (var f in InstanceFields(oc.Type))
            {
                _p.AddField(f);
            }
            // (a constructor nobody wrote: what it does is done here, as it has no contract to be called by)
            bool inline = isImplicit && ctor.ContainingType.DeclaringSyntaxReferences.Length > 0 && ctor.ContainingType.TypeKind == TypeKind.Class;
            bool initialized = HasObjectInvariant(oc.Type) && (oc.Syntax is BaseObjectCreationExpressionSyntax { Initializer: not null } || BuiltByInitializer(ctor));
            Emit(new KNewObj
            {
                Var = t,
                Type = oc.Type,
                Ctor = isImplicit ? null : ctor,
                Args = args,
                ArgsAt = ordered.Select(a => a.Value.Syntax).ToArray(),
                At = oc.Syntax,
                Given = inline ? new HashSet<ISymbol>(InstanceFields(oc.Type), SymbolEqualityComparer.Default) : null,
                Initialized = initialized,
                ThrowsTo = isImplicit ? null : ThrownTo(ctor),
                Unguarded = !isImplicit && ExpectsGuards(ctor),
                Passes = OwnGuard(oc.Syntax),
            });
            if (inline)
            {
                ImplicitConstructor(new KVar(t), (INamedTypeSymbol)oc.Type, oc.Syntax, made: true);
            }
            // (its invariant: the constructor's to prove, where one is written; here, of one nobody wrote; and where an
            // initializer sets members after either, once that has run)
            if (initialized)
            {
                Initializing(oc, oc.Type);
            }
            else if (inline)
            {
                Emit(new KConstructed { Var = t, Type = oc.Type, Prove = true, At = oc.Syntax });
            }
            // (exactly a C)
            if (IsModeledClass(oc.Type))
            {
                _p.AddClassType(oc.Type.OriginalDefinition);
                Emit(KAssume.Of(Eq(new KOp("dtype", new KVar(t)), new KLit(TypeConst(oc.Type))), Why.Made));
            }
            // (a context made: it tracks nothing, and has nothing open)
            if (IsContext(oc.Type))
            {
                NewContext(new KVar(t));
            }
            NewEntity(oc.Type, new KVar(t), oc.Syntax);
            return new KVar(t);
        }

        /// <summary>What a collection's constructor copies: a collection, an array, a sequence or a dictionary behind its interface; else null.</summary>
        private static IOperation Copied(IOperation argument) =>
            Unconverted(argument) is { Type: { } t } source && (IsCollection(t) || IsArray(t) || IsCollectionInterface(t) || IsSequence(t) || IsDictionaryInterface(t)) ? source : null;

        /// <summary>
        /// A collection made of another's elements (new Dictionary&lt;K, V&gt;(other), new HashSet&lt;T&gt;(xs)): a new one. Of a
        /// collection of its own type, what that one holds now; of anything else, what isn't said here, and it may throw
        /// (a key given twice). A sequence that is no collection is enumerated: its code runs, which may change anything.
        /// </summary>
        private KExpr CollectionCopy(IObjectCreationOperation made, IOperation source, bool otherComparer = false)
        {
            var type = (INamedTypeSymbol)made.Type;
            var from = Declare("t$" + _temps++, source.Type);
            Emit(KAssign.Of(from, Expr(source)));
            Emit(KCheck.Of(NotNull(new KVar(from)), "CSV1013", source.Syntax, $"'{source.Syntax}' might be null: '{made.Syntax}' would throw ArgumentNullException"));
            // (of another comparer: two elements may be one key of it)
            bool same = !otherComparer && SymbolEqualityComparer.Default.Equals(source.Type.WithNullableAnnotation(NullableAnnotation.None), type.WithNullableAnnotation(NullableAnnotation.None));
            if (!same)
            {
                if (IsSequence(source.Type))
                {
                    _p.HavocsAll = true;
                    _p.CallsDelegates = true;
                    Emit(new KHavocAll { At = source.Syntax, Enumerates = true });
                }
                MayThrow();
            }
            foreach (var model in ModelsOf(type))
            {
                _p.Models[model.Name] = model;
            }
            var t = Declare("t$" + _temps++, type);
            Emit(KNewCollection.Of(t, ModelsOf(type).Select(model =>
                (model.Name, !same ? new KVar(LinqMap(model.Row))
                    // (of one that compares otherwise, the same elements answer for other keys)
                    : model.KeyKind != null && OtherComparers ? Ite(ByDefault(new KVar(from)), Sel(model.Name, new KVar(from)), new KVar(LinqMap(model.Row))) : (KExpr)Sel(model.Name, new KVar(from)))).ToArray()));
            if (ModelsOf(type).Any(model => model.Name == SizeMap))
            {
                Emit(KAssume.Of(Ge(Sel(SizeMap, new KVar(t)), KLit.Zero), Why.Library));
            }
            return otherComparer ? new KVar(t) : ComparesByDefault(new KVar(t));
        }

        /// <summary>A dictionary's GetValueOrDefault: a query of it, as its TryGetValue is, which writes nothing.</summary>
        internal static bool IsValueOrDefault(IMethodSymbol m) =>
            (m.ReducedFrom ?? m) is { Name: "GetValueOrDefault", IsStatic: true, ContainingType.Name: "CollectionExtensions" } of && of.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic";

        /// <summary>One of a dictionary the kernel has a model of.</summary>
        private static bool IsValueOrDefault(IInvocationOperation call, out INamedTypeSymbol dictionary)
        {
            dictionary = IsValueOrDefault(call.TargetMethod) && call.Arguments.Length is 2 or 3
                ? Unconverted(call.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value).Type as INamedTypeSymbol : null;
            return dictionary != null && CollectionKind(dictionary) == "Dictionary" && IsCollection(dictionary);
        }

        /// <summary>d.GetValueOrDefault(key) and d.GetValueOrDefault(key, otherwise): the dictionary's value of the key where it has it.</summary>
        private KExpr ValueOrDefault(IInvocationOperation call, INamedTypeSymbol dictionary)
        {
            var args = call.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            var (keyType, valueType) = (dictionary.TypeArguments[0], dictionary.TypeArguments[1]);
            var values = Operands(new[] { Unconverted(args[0].Value) }.Concat(args.Skip(1).Select(a => a.Value)).ToArray());
            Emit(KCheck.Of(NotNull(values[0]), "CSV1013", args[0].Value.Syntax, $"'{args[0].Value.Syntax}' might be null in '{call.Syntax}'"));
            if (IsNullable(keyType))
            {
                Emit(KCheck.Of(NotNull(values[1]), "CSV1013", args[1].Value.Syntax, $"'{args[1].Value.Syntax}' might be null: '{call.TargetMethod.Name}' would throw ArgumentNullException"));
            }
            foreach (var m in ModelsOf(dictionary))
            {
                _p.Models[m.Name] = m;
            }
            var otherwise = args.Count == 3 ? values[2] : Default(valueType) ?? throw new NotTranslated("a default of " + valueType);
            var key = Key(values[1], keyType);
            return Ite(Sel(ModelOf("Domain", dictionary).Name, values[0], key), FromItem(Sel(ModelOf("Entries", dictionary).Name, values[0], key), valueType), otherwise);
        }

        /// <summary>
        /// A with expression's copy of an object of a sealed record class: a new object of that class, each member the
        /// original's, as the copy constructor C# writes makes it. What the expression sets is stored in it after.
        /// </summary>
        private KExpr CopyOf(IInvocationOperation copy)
        {
            var type = (INamedTypeSymbol)copy.Instance.Type.WithNullableAnnotation(NullableAnnotation.NotAnnotated);
            // (a copy constructor the program wrote may do anything)
            if (type.InstanceConstructors.Any(c => !c.IsImplicitlyDeclared && c.Parameters.Length == 1 && SymbolEqualityComparer.Default.Equals(c.Parameters[0].Type.OriginalDefinition, type.OriginalDefinition)))
            {
                throw new NotTranslated("a with expression of " + type.Name + ", which has a copy constructor of its own");
            }
            var from = Declare("t$" + _temps++, type);
            Emit(KAssign.Of(from, Expr(copy.Instance)));
            Emit(KCheck.Of(NotNull(new KVar(from)), "CSV1013", copy.Instance.Syntax, $"'{copy.Instance.Syntax}' might be null in a with expression"));
            var t = Declare("t$" + _temps++, type);
            var fields = InstanceFields(type).ToList();
            foreach (var f in fields)
            {
                _p.AddField(f);
            }
            Emit(new KNewObj
            {
                Var = t,
                Type = type,
                Ctor = null,
                Args = new KExpr[0],
                ArgsAt = new SyntaxNode[0],
                At = copy.Syntax,
                Given = new HashSet<ISymbol>(fields, SymbolEqualityComparer.Default),
            });
            foreach (var f in fields)
            {
                Emit(new KFieldStore
                {
                    Field = f,
                    Instance = new KVar(t),
                    Value = new KField { Field = f, Instance = new KVar(from), NoNull = true, At = copy.Syntax, InstanceAt = copy.Instance.Syntax },
                    Initial = true,
                    At = copy.Syntax,
                    InstanceAt = copy.Syntax,
                });
            }
            // (what the expression sets is stored after: the copy's invariant is proved then)
            if (HasObjectInvariant(type) && copy.Parent is IFlowCaptureOperation)
            {
                Initializing(copy, type);
            }
            else
            {
                Emit(new KConstructed { Var = t, Type = type });
            }
            if (IsModeledClass(type))
            {
                _p.AddClassType(type.OriginalDefinition);
                Emit(KAssume.Of(Eq(new KOp("dtype", new KVar(t)), new KLit(TypeConst(type))), Why.Made));
            }
            return new KVar(t);
        }

        /// <summary>
        /// Does a library constructor's stub say something of a call of it? One that only marks a parameter
        /// ([TakesOwnership]) doesn't, nor what it needs of a delegate (Spec.Pre, Spec.Total), which StoredInLibrary proves.
        /// </summary>
        private bool ConstructorSays(IMethodSymbol ctor) =>
            _contractOf?.Invoke(ctor.OriginalDefinition) is Contract { Header.ChangesState: true } ||
            _contractOf?.Invoke(ctor.OriginalDefinition) is Contract { IsStub: true } c &&
            (c.Ensures.Count > 0 || c.ThrowEnsures.Count > 0 || c.Modifies != null ||
             c.Requires.Any(r => !(Unconverted(r) is IInvocationOperation i && SpecSymbols.IsSpecClass(i.TargetMethod.ContainingType) && i.TargetMethod.Name is "Pre" or "Total")));

        private KExpr NewLibraryObject(IObjectCreationOperation lob)
        {
            // (a struct made without a constructor of its own: its default value)
            if (IsLibraryStruct(lob.Type) && lob.Constructor.IsImplicitlyDeclared && lob.Arguments.Length == 0)
            {
                return LibraryStructDefault(lob.Type);
            }
            // (by its stub's contract, as a collection's: a constructor outside what the kernel takes a stub of is not
            // translated, and never passed over)
            if (ConstructorSays(lob.Constructor))
            {
                return Invoke(lob.Constructor, null, lob.Arguments, lob.Syntax, null);
            }
            foreach (var x in lob.Arguments.OrderBy(x => x.Parameter.Ordinal))
            {
                var xv = Expr(x.Value);
                if (IsFunc(x.Parameter.Type))
                {
                    StoredInLibrary(lob.Constructor, x, xv);
                }
            }
            // (a library's code, as a call of it; object's own does nothing)
            if (lob.Type.SpecialType != SpecialType.System_Object)
            {
                MayThrow();
            }
            var t = Declare("t$" + _temps++, lob.Type);
            if (IsLibraryStruct(lob.Type))
            {
                Emit(KHavoc.Of(t));
                return new KVar(t);
            }
            Emit(new KNewObj
            {
                Var = t,
                Type = lob.Type,
                Ctor = null,
                Args = new KExpr[0],
                ArgsAt = new SyntaxNode[0],
                At = lob.Syntax,
            });
            return new KVar(t);
        }

        private KExpr NewString(IObjectCreationOperation ns)
        {
            var vs = ns.Arguments.OrderBy(x => x.Parameter.Ordinal).Select(x => Operand(x.Value, LowerMode.Code)).ToList();
            var t = Declare("t$" + _temps++, ns.Type);
            Emit(KHavoc.Of(t));
            Emit(KAssume.Of(NotNull(new KVar(t)), Why.Library));
            if (ns.Arguments.Length == 2 && IsIntegral(ns.Arguments[1].Value.Type) && ns.Arguments[0].Value.Type?.SpecialType == SpecialType.System_Char)
            {
                Emit(KCheck.Of(Ge(vs[1], KLit.Zero), "CSV1001", ns.Syntax, $"'{ns.Syntax}' might throw: its count might be negative"));
                Emit(KAssume.Of(Eq(new KOp("slen", new KVar(t)), vs[1]), Why.Library));
            }
            return new KVar(t);
        }

        /// <summary>An object of the library's the program makes and only hands on: some reference, not null.</summary>
        private KExpr LibraryObject()
        {
            var t = "t$" + _temps++;
            _p.AddLocal(KLocal.Of(t, "Ref"));
            Emit(KHavoc.Of(t));
            Emit(KAssume.Of(NotNull(new KVar(t)), Why.Made));
            return new KVar(t);
        }

        private KExpr LibraryPropertyRead(IPropertyReferenceOperation lp)
        {
            if (lp.Instance != null && IsLibraryStruct(lp.Property.ContainingType) && lp.Property.GetMethod?.IsReadOnly != true)
            {
                throw new NotTranslated($"a read of {lp.Property.Name}, which has no stub, and whose getter may change the {lp.Property.ContainingType.Name} it is read of");
            }
            if (lp.Instance != null)
            {
                var iv = Expr(lp.Instance);
                if (IsNullable(lp.Instance.Type) && !(lp.Instance is IInstanceReferenceOperation))
                {
                    Emit(KCheck.Of(NotNull(iv), "CSV1013", lp.Syntax, $"'{lp.Instance.Syntax}' might be null in '{lp.Syntax}'"));
                }
            }
            foreach (var a in lp.Arguments)
            {
                Evaluate(a.Value);
            }
            var prop = lp.Property;
            var ns = prop.ContainingType.ContainingNamespace?.ToDisplayString();
            bool shared = prop.ContainingType.IsValueType && ns is "System.Threading" or "System.Threading.Tasks" or "System.Runtime.CompilerServices";
            var span = lp.Syntax.GetLocation().GetLineSpan();
            // (nor of one with a stub, a [Pure] one that says nothing more: Channel.Writer, a token source's Token)
            bool stubbed = _contractOf?.Invoke(prop.GetMethod.OriginalDefinition) is Contract sc && sc.IsStub;
            if (!shared && !stubbed && !(prop.Name == "Current" && prop.ContainingType.Name == "IAsyncEnumerator") && !_p.Warnings.Any(w => w.Span.Equals(span)))
            {
                _p.AddWarning(new VerificationDiagnostic("CSV1900", false, $"property '{prop.Name}' of {prop.ContainingType.Name} is not modeled; its value is unknown", span));
            }
            if (_p.Result != null)
            {
                lock (_p.Result.LibraryCalls) _p.Result.AddLibraryCall((prop.OriginalDefinition.ToDisplayString(), lp.Syntax.SyntaxTree.FilePath + ":" + lp.Syntax.SpanStart));
            }
            var lv = Declare("t$" + _temps++, lp.Type);
            Emit(KHavoc.Of(lv));
            // (a group's Key: what the key selector gave its elements, of TKey's nullability, which its return is checked against)
            if (IsNullable(lp.Type) && (NotNullable(prop.OriginalDefinition.Type) || prop.Name == "Key" && IsLinqGroup(prop.ContainingType) && NotNullable(lp.Type)))
            {
                Emit(KAssume.Of(NotNull(new KVar(lv)), Why.Library));
            }
            return new KVar(lv);
        }

        /// <summary>
        /// this as a value in its constructor: whoever gets it takes it for an object of its class, so it must be one
        /// already (KBuilt). An object of a derived class isn't while its base's constructor runs, where its own
        /// constructor is yet to set a field or establish an invariant.
        /// </summary>
        private KExpr ThisInConstructor(SyntaxNode at)
        {
            var type = _m.ContainingType;
            if (BuiltLater(type) is INamedTypeSymbol derived)
            {
                Emit(KCheck.Of(KLit.False, "CSV1015", at, notAssumedAfter: true,
                    message: $"'this' escapes the constructor of {type.Name} before the constructor of {derived.Name}, which derives from it, has built the object"));
            }
            // (and one whose initializer may yet set what its invariants read)
            else if (ObjectInvariants(type).SelectMany(i => FieldReads?.Invoke(i.OriginalDefinition) ?? Enumerable.Empty<ISymbol>())
                         .FirstOrDefault(f => f is IPropertySymbol { SetMethod.IsInitOnly: true }) is ISymbol later)
            {
                Emit(KCheck.Of(KLit.False, "CSV1015", at, notAssumedAfter: true,
                    message: $"'this' escapes the constructor of {type.Name}, whose invariant reads '{later.Name}', which the object's initializer may set after"));
            }
            else if (GoesDownItsFields?.Invoke(type) == true && InstanceFields(type).FirstOrDefault(f => SetByInitializers(f) && IsRef(FieldType(f))) is ISymbol set)
            {
                Emit(KCheck.Of(KLit.False, "CSV1015", at, notAssumedAfter: true,
                    message: $"'this' escapes the constructor of {type.Name}, whose '{set.Name}' the object's initializer may set after: what it holds is taken to be built before the object"));
            }
            // (where there is something to have built, or the constructor keeps its object to itself till then, OwnTillHanded)
            else if (ReliedOnOnceBuilt(type) || InstanceFields(type).Any(f => MathTypes.SaysNotNull(FieldType(f))) || _p.OwnTillHanded)
            {
                _p.ThisEscapes = true;
                Emit(new KBuilt { Type = type, At = at });
            }
            return new KVar("this");
        }

        /// <summary>In a constructor, a lambda or a local function that uses this: it takes it for a built object, as any code of its own does.</summary>
        private void HandsOverThis(IOperation code)
        {
            if (_p.IsCtor && code != null && code.DescendantsAndSelf().Any(o => o is IInstanceReferenceOperation { ReferenceKind: InstanceReferenceKind.ContainingTypeInstance }))
            {
                ThisInConstructor(code.Syntax);
            }
        }

        private KExpr NewLibraryException(IObjectCreationOperation ne)
        {
            foreach (var a in ne.Arguments.Where(a => InSubset(a.Value.Type) && !(a.Value is IInterpolatedStringOperation)))
            {
                Evaluate(a.Value);
            }
            var t = Declare("t$" + _temps++, ne.Type);
            _p.AddExceptionType(ne.Type);
            Emit(new KNewExc
            {
                Var = t,
                Type = ne.Type,
            });
            return new KVar(t);
        }

        private KExpr EnumeratorCurrent(IPropertyReferenceOperation ecur)
        {
            var v = Declare("t$" + _temps++, ecur.Type);
            Emit(KHavoc.Of(v));
            return new KVar(v);
        }

        private KExpr MoveNextOfAnyEnumerable(IInvocationOperation om, ForEach fe)
        {
            CodeOfAnyEnumerable(om.Syntax, fe);
            var more = Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Boolean));
            Emit(KHavoc.Of(more));
            return new KVar(more);
        }

        /// <summary>A loop's enumerator, where its finally casts it to IDisposable.</summary>
        private IOperation EnumeratorOf(IOperation op)
        {
            for (;;)
            {
                switch (op)
                {
                    case IConversionOperation { OperatorMethod: null } c:
                        op = c.Operand;
                        break;
                    case IFlowCaptureReferenceOperation r when _asDisposable.TryGetValue(r.Id, out var enumerator):
                        op = enumerator;
                        break;
                    default:
                        return op;
                }
            }
        }

        /// <summary>The sequence's code runs, called from here: it may change anything code called may.</summary>
        private void CodeOfAnyEnumerable(SyntaxNode at, ForEach fe)
        {
            // (an array's enumerator is .NET's own, which runs none)
            if (IsSomeArray(fe.Type) || IsArrayOfParameter(fe.Type))
            {
                return;
            }
            _p.HavocsAll = true;
            _p.CallsDelegates = true;
            // (a sequence handed on writes nothing: the collections the loops around enumerate are as they were)
            bool quiet = Unconverted(fe.Sequence) is IParameterReferenceOperation or IMemberReferenceOperation or IInvocationOperation && KernelTypes.WritesAsEnumerated?.Invoke(_contract, fe.Sequence) == false;
            // (a list, an array and an empty sequence run none)
            var runs = fe.Views.Count > 0 && fe.Views.Count == fe.InnerOf.Count ? If(Not(AndAll(fe.Views))) : null;
            KeepingVersions(quiet ? _forEachAt.Values : Enumerable.Empty<ForEach>(), () => Emit(new KHavocAll { At = at, Enumerates = true }));
            if (runs != null)
            {
                Else(runs);
                EndIf(runs);
            }
        }

        private KExpr IntegerMathCall(IInvocationOperation im)
        {
            var v = Operands(im.Arguments.OrderBy(a => a.Parameter.Ordinal).Select(a => a.Value).ToArray());
            return im.TargetMethod.Name == "Abs"
                // (a decimal's range is the same on both sides of zero)
                ? Ite(Ge(v[0], KLit.Zero), v[0], IsDecimal(im.Type) ? Minus(KLit.Zero, v[0]) : Arith("-", KLit.Zero, v[0], im.Type, im.Syntax, isChecked: true))
                : MinMax(im.TargetMethod.Name, v[0], v[1]);
        }

        /// <summary>
        /// A reference made an object (to compare it with ==, or null): the same reference. Comparing two objects as
        /// objects is reference equality.
        /// </summary>
        private static bool Upcast(IConversionOperation conv) =>
            conv.IsImplicit && conv.Conversion.IsReference && ReferenceUpcast(conv) ||
            // (a type parameter whose values are references, to object: C# calls it boxing, as T might be a struct; here it can't)
            conv.IsImplicit && conv.OperatorMethod == null && IsRefParameter(conv.Operand.Type) && conv.Type.SpecialType == SpecialType.System_Object;

        /// <summary>An implicit reference conversion the kernel's references keep: of an object, of an exception (to one, or object), of a task to object, of null.</summary>
        private static bool ReferenceUpcast(IConversionOperation conv) =>
            IsRef(conv.Operand.Type) || IsException(conv.Operand.Type) && (IsException(conv.Type) || conv.Type.SpecialType == SpecialType.System_Object) ||
            IsGivenTask(conv.Operand.Type) && conv.Type.SpecialType == SpecialType.System_Object || conv.Operand.ConstantValue is { HasValue: true, Value: null };

        private static bool RefOperand(IOperation op) => IsRef(op.Type) || op is IConversionOperation c && Upcast(c) && IsRef(c.Operand.Type);

        /// <summary>A static member's collection that holds the same constants for good (EnumeratedCollections.Constants): how many, and each.</summary>
        private void HeldConstants(ISymbol member, KExpr value)
        {
            if (KernelTypes.Enumerated?.Constants(member) is not { } constants)
            {
                return;
            }
            var element = ((INamedTypeSymbol)(member is IFieldSymbol f ? f.Type : ((IPropertySymbol)member).Type)).TypeArguments[0];
            foreach (var m in ModelsOf((INamedTypeSymbol)KernelTypes.Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(element)))
            {
                _p.Models[m.Name] = m;
            }
            _p.UsesState = true;
            Emit(KAssume.Of(AndAll(new[] { NotNull(value), Eq(IfcRead(value, null, element), KLit.Of(constants.Count)) }
                .Concat(constants.Select((c, i) => Eq(IfcRead(value, KLit.Of(i), element), Constant(c.ConstantValue.Value, element)))).ToArray()), Why.Made));
        }

        private KExpr Constant(object v, ITypeSymbol type)
        {
            if (v is float or double && IsFloating(type))
            {
                return FloatLiteral(v, type);
            }
            if (v is bool x)
            {
                return new KLit(x ? "true" : "false");
            }
            if (v == null && IsNullable(type))
            {
                return KLit.Null;
            }
            // (a string literal: one value per contents)
            if (v is string str)
            {
                return new KVar(_literal?.Invoke(str) ?? throw new NotTranslated("a string literal"));
            }
            System.Numerics.BigInteger n;
            switch (v)
            {
                case char c:
                    n = c;
                    break;
                case sbyte b:
                    n = b;
                    break; case byte b:
                        n = b;
                        break;
                case short h:
                    n = h;
                    break; case ushort h:
                        n = h;
                        break;
                case int i:
                    n = i;
                    break; case uint i:
                        n = i;
                        break;
                case long l:
                    n = l;
                    break; case ulong l:
                        n = l;
                        break;
                default: throw new NotTranslated("a constant " + v);
            }
            // (a number the program writes: a literal, as Dafny's LitInt)
            return KLit.Of(n, written: true);
        }

        private KExpr Binary(Operator b)
        {
            var v = Operands(b.LeftOperand, b.RightOperand);
            var (l, r) = (v[0], v[1]);
            switch (b.OperatorKind)
            {
                // (x op= y of a type smaller than int is (T)(x op y), of ints: it might not fit, or fit where the type's own
                // operator would not. A sum, a difference and a product fit where that does; so do &, |, ^ and >>)
                case BinaryOperatorKind.Divide or BinaryOperatorKind.Remainder or BinaryOperatorKind.LeftShift or BinaryOperatorKind.UnsignedRightShift
                    when IsIntegral(b.Type) && WidthOf(b.Type).width < 32:
                {
                    var wide = _model.Compilation.GetSpecialType(SpecialType.System_Int32);
                    return Converted(
                        IsBitwise(b.OperatorKind) ? Bitwise(b.OperatorKind, l, r, wide, inSpec: false) : Arith(Op(b.OperatorKind), l, r, wide, b.Syntax, b.IsChecked),
                        wide,
                        b.Type,
                        b.Syntax,
                        b.IsChecked);
                }
                case BinaryOperatorKind.Add: case BinaryOperatorKind.Subtract: case BinaryOperatorKind.Multiply:
                case BinaryOperatorKind.Divide: case BinaryOperatorKind.Remainder:
                    return Arith(Op(b.OperatorKind), l, r, b.Type, b.Syntax, b.IsChecked);
                case var bk when IsBitwise(bk) && IsIntegral(b.Type):
                    return Bitwise(bk, l, r, b.Type, inSpec: false);
                case BinaryOperatorKind.Equals: return Eq(l, r);
                case BinaryOperatorKind.NotEquals: return Ne(l, r);
                case BinaryOperatorKind.LessThan: return Lt(l, r);
                case BinaryOperatorKind.LessThanOrEqual: return Le(l, r);
                case BinaryOperatorKind.GreaterThan: return Gt(l, r);
                case BinaryOperatorKind.GreaterThanOrEqual: return Ge(l, r);
                case BinaryOperatorKind.And when b.Type.SpecialType == SpecialType.System_Boolean:
                case BinaryOperatorKind.ConditionalAnd: return AndAlso(l, r);
                case BinaryOperatorKind.Or when b.Type.SpecialType == SpecialType.System_Boolean:
                case BinaryOperatorKind.ConditionalOr: return OrElse(l, r);
                case BinaryOperatorKind.ExclusiveOr when b.Type.SpecialType == SpecialType.System_Boolean: return Ne(l, r);
                default: throw new NotTranslated("the operator " + b.OperatorKind);
            }
        }

        /// <summary>== != and + of strings: equality of values (characters), and concatenation (null counts as empty).</summary>
        /// <summary>== and != of strings (in a lambda the database evaluates, by its collation: Lowering.Ef), and +.</summary>
        private KExpr StringBinary(BinaryOperatorKind k, KExpr l, KExpr r) => k switch
        {
            BinaryOperatorKind.Equals => StringEqual(l, r),
            BinaryOperatorKind.NotEquals => Not(StringEqual(l, r)),
            _ => new KOp("scat", l, r),
        };

        /// <summary>string.Equals(a, b), a.Equals(b), ordinally (StringComparison.Ordinal, or none); null for any other call.</summary>
        private (IOperation a, IOperation b)? StringEquals(IInvocationOperation inv)
        {
            var m = inv.TargetMethod;
            if (m.Name != "Equals" || !IsString(m.ContainingType))
            {
                return null;
            }
            var strings = m.Parameters.TakeWhile(p => IsString(p.Type)).Count();
            var rest = m.Parameters.Skip(strings).ToList();
            if (rest.Count > 1 || rest.Count == 1 && !(rest[0].Type.Name == "StringComparison" &&
                inv.Arguments.First(a => a.Parameter.Ordinal == rest[0].Ordinal).Value.ConstantValue is { HasValue: true, Value: 4 }))
            {
                return null;
            }
            if (m.IsStatic && strings == 2)
            {
                return (inv.Arguments.First(a => a.Parameter.Ordinal == 0).Value, inv.Arguments.First(a => a.Parameter.Ordinal == 1).Value);
            }
            if (!m.IsStatic && strings == 1 && inv.Instance != null)
            {
                return (inv.Instance, inv.Arguments.First(a => a.Parameter.Ordinal == 0).Value);
            }
            return null;
        }

        /// <summary>The same in every state: of its own parameters, constants, this, and variables never written after they're declared.</summary>
        private bool Steady(IOperation op, ISet<ISymbol> own) => op.DescendantsAndSelf().All(o => o.ConstantValue.HasValue || o switch
        {
            IBinaryOperation or IUnaryOperation or IParenthesizedOperation or IConditionalOperation or IInstanceReferenceOperation => true,
            IConversionOperation conv => !IsFunc(conv.Type),
            // (sets of objects made of what's steady: ObjSet.Of(o), .Add, .Union, ObjSet.Empty)
            IInvocationOperation set when IsObjSet(set.TargetMethod.ContainingType) && set.TargetMethod.Name is "Of" or "Add" or "Union" => true,
            IArgumentOperation _ => true,
            IFieldReferenceOperation { Field.Name: "Empty", Instance: null } empty when IsObjSet(empty.Type) => true,
            IPropertyReferenceOperation { Property.Name: "Empty", Instance: null } emptyp when IsObjSet(emptyp.Type) => true,
            IParameterReferenceOperation p => own.Contains(p.Parameter) || NeverWritten(p.Parameter),
            ILocalReferenceOperation l => NeverWritten(l.Local),
            _ => false,
        });
    }
}
