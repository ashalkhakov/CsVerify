using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>float and double: Math's members and conversions, as IEEE 754.</summary>
    internal sealed partial class Lowering
    {
        /// <summary>A Math, MathF, double or float member on floats, by what it is (null for any other).</summary>
        private static string FloatMember(IMethodSymbol m)
        {
            var owner = m.ContainingType?.ToDisplayString();
            if (m.Parameters.Length == 0 || !IsFloating(m.Parameters[0].Type))
            {
                return null;
            }
            if (owner is "double" or "float" or "System.Double" or "System.Single")
            {
                return m.Name is "IsNaN" or "IsInfinity" or "IsFinite" or "IsPositiveInfinity" or "IsNegativeInfinity" or "IsNormal" or "IsSubnormal" ? m.Name : null;
            }
            return owner is "System.Math" or "System.MathF" ? m.Name : null;
        }

        /// <summary>.NET's float members as IEEE's: Min and Max NaN if either is (and -0.0 below 0.0); Sin, Exp and the like unknown values.</summary>
        private KExpr FloatCall(string name, ITypeSymbol t, KExpr[] a, ITypeSymbol result, bool inSpec)
        {
            var n = FloatSize(t);
            switch (name)
            {
                case "IsNaN": return FloatOp("isNaN", n, a[0]);
                case "IsInfinity": return FloatOp("isInf", n, a[0]);
                case "IsFinite": return Not(OrElse(FloatOp("isNaN", n, a[0]), FloatOp("isInf", n, a[0])));
                case "IsPositiveInfinity": return AndAlso(FloatOp("isInf", n, a[0]), FloatOp("isPos", n, a[0]));
                case "IsNegativeInfinity": return AndAlso(FloatOp("isInf", n, a[0]), FloatOp("isNeg", n, a[0]));
                case "IsNormal": return FloatOp("isNormal", n, a[0]);
                case "IsSubnormal": return FloatOp("isSubnormal", n, a[0]);
                case "Abs" when a.Length == 1: return FloatOp("abs", n, a[0]);
                case "Sqrt" when a.Length == 1: return FloatOp("sqrt", n, a[0]);
                case "Floor" when a.Length == 1: return FloatOp("floor", n, a[0]);
                case "Ceiling" when a.Length == 1: return FloatOp("ceil", n, a[0]);
                case "Truncate" when a.Length == 1: return FloatOp("trunc", n, a[0]);
                case "Round" when a.Length == 1: return FloatOp("round", n, a[0]);
                case "FusedMultiplyAdd" when a.Length == 3: return FloatOp("fma", n, a[0], a[1], a[2]);
                case "Min" or "Max" when a.Length == 2:
                {
                    bool min = name == "Min";
                    var nan = OrElse(FloatOp("isNaN", n, a[0]), FloatOp("isNaN", n, a[1]));
                    var less = FloatOp(min ? "lt" : "gt", n, a[0], a[1]);
                    var more = FloatOp(min ? "lt" : "gt", n, a[1], a[0]);
                    var keepA = FloatOp(min ? "isNeg" : "isPos", n, a[0]);
                    return Ite(nan, FloatLiteral(t.SpecialType == SpecialType.System_Single ? (object)float.NaN : double.NaN, t),
                        Ite(less, a[0], Ite(more, a[1], Ite(keepA, a[0], a[1]))));
                }
                default:
                    if (inSpec || !InSubset(result))
                    {
                        throw new NotTranslated("Math." + name + " of floats");
                    }
                    var r = Declare("t$" + _temps++, result);
                    Emit(KHavoc.Of(r));
                    return new KVar(r);
            }
        }

        private KExpr FloatOp(string f, string n, params KExpr[] xs) => new KOp("$fp." + f + n, xs);

        /// <summary>
        /// An integer rounded to a float: of the bit-vector of its type's width, as the processor converts it. Of its real
        /// value the solver works through rationals, and a division of it was undecided. A specification's integer may be
        /// one its type hasn't (its arithmetic is mathematics): the real's then.
        /// </summary>
        private static KExpr FloatOfInteger(KExpr v, (System.Numerics.BigInteger lo, System.Numerics.BigInteger hi) range, string n, bool inSpec)
        {
            var (lo, hi) = range;
            var ofReal = new KOp("$fp.ofReal" + n, new KOp("$toreal", v));
            int width = (int)((hi - lo + 1).GetBitLength() - 1);
            if (width is not (8 or 16 or 32 or 64))
            {
                return ofReal;
            }
            var ofBits = new KOp($"$fp.of{(lo < 0 ? "s" : "u")}{width}to{n}", new KOp("$fp.natbv" + width, v));
            return inSpec && v is not KLit ? Ite(AndAlso(Le(Number(lo), v), Le(v, Number(hi))), ofBits, ofReal) : ofBits;
        }

        /// <summary>
        /// A conversion to or from a float type: integer to float and float to float round to nearest; float to an
        /// integer type truncates, and must fit (CSV1010), or its value isn't known.
        /// </summary>
        private KExpr FloatConversion(IConversionOperation c, KExpr v, bool inSpec)
        {
            ITypeSymbol from = c.Operand.Type, to = c.Type;
            if (IsFloating(from) && IsFloating(to))
            {
                return from.SpecialType == to.SpecialType ? v : to.SpecialType == SpecialType.System_Double ? new KOp("$fp.widen", v) : new KOp("$fp.narrow", v);
            }
            if (IsFloating(to))
            {
                if (!IsIntegral(from))
                {
                    throw new NotTranslated("a conversion of " + from + " to " + to);
                }
                return FloatOfInteger(v, Range(from), FloatSize(to), inSpec);
            }
            if (!IsIntegral(to))
            {
                throw new NotTranslated("a conversion of " + from + " to " + to);
            }
            var n = FloatSize(from);
            var (lo, hi) = Range(to);
            if (Scaled(v) is var (scaled, whole))
            {
                return Truncated(c, scaled, AndAlso(whole, Between(Number(lo), scaled, Plus(Number(hi), KLit.One))), to, inSpec);
            }
            var t = new KOp("$fp.trunc" + n, v);
            var fits = AndAlso(AndAlso(Not(new KOp("$fp.isNaN" + n, v)), Not(new KOp("$fp.isInf" + n, v))),
                AndAlso(new KOp("$fp.geq" + n, t, new KOp("$fp.ofReal" + n, new KLit(lo + ".0"))), new KOp("$fp.lt" + n, t, new KOp("$fp.ofReal" + n, new KLit((hi + 1) + ".0")))));
            // (its value: the float as a bit-vector of the type's width, truncated, as a number)
            int width = (int)((hi - lo + 1).GetBitLength() - 1);
            var value = width == 8 || width == 16 || width == 32 || width == 64
                ? new KOp($"$fp.{(lo < 0 ? "s" : "u")}{width}of{n}", v)
                : new KOp("$toint", new KOp("$fp.real" + n, t));
            return Truncated(c, value, fits, to, inSpec);
        }

        /// <summary>
        /// An int times or divided by a constant double, truncated (32 + (int)(c / 0.5556)): the integer it is, by its
        /// linear facts (BoogiePrinter.ScaledFacts), and what they are said of (an integer of 32 bits, in a specification).
        /// Of the doubles' bits the solver takes minutes, whether the cast fits or not. Null for any other double.
        /// </summary>
        private static (KExpr value, KExpr whole)? Scaled(KExpr v)
        {
            static KExpr Integer(KExpr e, out KExpr whole)
            {
                whole = KLit.True;
                // (a specification's: where its type has it, FloatOfInteger)
                if (e is KOp { Op: "ite", Args: [var inRange, var bits, _] })
                {
                    whole = inRange;
                    e = bits;
                }
                return e is KOp { Op: "$fp.ofs32to64" or "$fp.ofu32to64" or "$fp.ofs16to64" or "$fp.ofu16to64" or "$fp.ofs8to64" or "$fp.ofu8to64", Args: [KOp { Args: [var i] }] } ? i : null;
            }
            static ulong? Constant(KExpr e) =>
                e is KOp { Op: "$fp.bits64", Args: [KLit { Text: var text }] } && text.EndsWith("bv64") ? ulong.Parse(text.Substring(0, text.Length - "bv64".Length)) : null;
            if (v is not KOp { Op: "$fp.div64" or "$fp.mul64", Args: [var l, var r] } op)
            {
                return null;
            }
            bool quotient = op.Op == "$fp.div64";
            if (!quotient && Constant(l) != null)
            {
                (l, r) = (r, l);
            }
            if (Integer(l, out var whole) is not KExpr i || Constant(r) is not ulong bits || !IsScale(bits))
            {
                return null;
            }
            bool negative = bits >> 63 != 0;
            var value = new KOp((quotient ? ScaledQuotient : ScaledProduct) + (bits & ~(1UL << 63)), i);
            return (negative ? Minus(KLit.Zero, value) : value, whole);
        }

        /// <summary>The functions of an int (Scaled): its quotient by a double, or its product with it, truncated; the double's bits their name's end.</summary>
        internal const string ScaledQuotient = "$fp.quotient.", ScaledProduct = "$fp.product.";

        /// <summary>A double whose quotients and products with 32-bit integers are below 2^52 and no subnormals: where ScaledFacts are so.</summary>
        private static bool IsScale(ulong bits) => System.Math.Abs(System.BitConverter.Int64BitsToDouble((long)bits)) is > 1.0 / (1 << 19) and < 1 << 19;

        /// <summary>The value of a cast to an integer type, that it fits an obligation, or its overflow, by the context's mode.</summary>
        private KExpr Truncated(IConversionOperation c, KExpr value, KExpr fits, ITypeSymbol to, bool inSpec)
        {
            var (lo, hi) = Range(to);
            // (in a specification, a cast that doesn't fit has no value: it must be shown to fit, as a divisor isn't zero)
            // (where it doesn't, a value of the type all the same, which nothing is then concluded from)
            if (inSpec)
            {
                return new KOp("$need", fits, Ite(AndAlso(fits, AndAlso(Le(Number(lo), value), Le(value, Number(hi)))), value, Number(lo)));
            }
            var mode = Mode(c.Syntax, c.IsChecked);
            // (checked: where it doesn't fit, it throws an OverflowException, which the handlers may catch; in a proof, it may not)
            if (mode == KMode.Checked)
            {
                if (_contract.IsPure || _contract.IsLemma)
                {
                    Emit(KCheck.Of(
                        fits,
                        "CSV1010",
                        c.Syntax,
                        $"conversion '{c.Syntax}' to {to.Name} might not fit (it might be NaN, infinite, or out of range)"));
                }
                else
                {
                    if (_cfgBlock != null && ThrowTarget(_cfgBlock.EnclosingRegion) is string overflowTo)
                    {
                        Emit(new KFork
                        {
                            Overflow = fits,
                            Target = overflowTo,
                            Exception = null,
                        });
                    }
                    Emit(KAssume.Of(fits, Why.Path));
                }
                return value;
            }
            if (mode == KMode.Default)
            {
                Emit(KCheck.Of(
                    fits,
                    "CSV1010",
                    c.Syntax,
                    $"conversion '{c.Syntax}' to {to.Name} might not fit (it might be NaN, infinite, or out of range)"));
            }
            if (mode == KMode.Default)
            {
                return value;
            }
            var r = Declare("t$" + _temps++, to);
            Emit(KHavoc.Of(r));
            return Ite(fits, value, new KVar(r));
        }
    }
}
