namespace CsVerify
{
    using System.Diagnostics;

    /// <summary>
    /// Facts of products and quotients, for a proof to state. The solver reasons about linear arithmetic only: it
    /// isn't given what a product of two variables or a quotient by one is (as ATS's constraint solver isn't), so
    /// a proof that needs a fact of one says which, by calling its lemma here, as ATS's proofs call the prelude's
    /// (<c>mul_gte_gte_gte</c>, <c>divmod_istot</c>). Each is trusted where it is called and proved once, by the
    /// solver's own nonlinear arithmetic (the verifier's tests, as Dafny's library is verified with it on and used
    /// with it off): it holds of the integers (a contract's arithmetic is mathematical), with C#'s quotient, which
    /// truncates toward zero, and its remainder, of the dividend's sign. Each is erased from a normal build, as
    /// every lemma is. A product or a quotient by a
    /// constant is linear, and needs none of them.
    /// </summary>
    public static class Arith
    {
        /// <summary>A product's sign is its factors': zero if one is, positive if they are of one sign, negative if not.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void MulSign(long a, long b)
        {
            Spec.Ensures((a != 0 && b != 0) || a * b == 0);
            Spec.Ensures(!((a > 0 && b > 0) || (a < 0 && b < 0)) || a * b > 0);
            Spec.Ensures(!((a > 0 && b < 0) || (a < 0 && b > 0)) || a * b < 0);
        }

        /// <summary>Of factors that aren't negative, a product is no more than one of factors no less: a * b &lt;= c * d.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void MulMonotone(long a, long b, long c, long d)
        {
            Spec.Requires(0 <= a && a <= c && 0 <= b && b <= d);
            Spec.Ensures(a * b <= c * d);
        }

        /// <summary>Factors within c and d of zero have a product within c * d of it: for a bound on a product of factors of either sign.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void MulBounded(long a, long b, long c, long d)
        {
            Spec.Requires(-c <= a && a <= c && -d <= b && b <= d);
            Spec.Ensures(-(c * d) <= a * b && a * b <= c * d);
        }

        /// <summary>a * (b + c) == a * b + a * c.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void MulDistributes(long a, long b, long c)
        {
            Spec.Ensures(a * (b + c) == a * b + a * c);
        }

        /// <summary>(a * b) * c == a * (b * c).</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void MulAssociates(long a, long b, long c)
        {
            Spec.Ensures((a * b) * c == a * (b * c));
        }

        /// <summary>A quotient and a remainder make up the dividend: a == b * (a / b) + a % b.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void DivRem(long a, long b)
        {
            Spec.Requires(b != 0);
            Spec.Ensures(a == b * (a / b) + a % b);
        }

        /// <summary>A multiple of b divided by b: (q * b) / b == q, and nothing remains.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void DivOfMultiple(long q, long b)
        {
            Spec.Requires(b != 0);
            Spec.Ensures((q * b) / b == q && (q * b) % b == 0);
        }

        /// <summary>A positive number divided by more than one is less: a / b &lt; a.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void DivDecreases(long a, long b)
        {
            Spec.Requires(a > 0 && b > 1);
            Spec.Ensures(a / b < a);
        }

        /// <summary>By a positive divisor, the quotient of the smaller is no more: a &lt;= c gives a / b &lt;= c / b.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void DivMonotone(long a, long c, long b)
        {
            Spec.Requires(b > 0 && a <= c);
            Spec.Ensures(a / b <= c / b);
        }
    }
}
