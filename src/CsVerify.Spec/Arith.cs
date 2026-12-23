namespace CsVerify
{
    using System.Diagnostics;

    /// <summary>
    /// Facts of products and quotients, for a proof to state. The solver reasons about linear arithmetic only: it
    /// isn't given what a product of two variables or a quotient by one is (as ATS's constraint solver isn't), so
    /// a proof that needs a fact of one says which, by calling its lemma here, as ATS's proofs call the prelude's
    /// (<c>mul_gte_gte_gte</c>, <c>divmod_istot</c>). Each is trusted where it is called and proved once, by the
    /// solver's own nonlinear arithmetic (the verifier's tests, as Dafny's library is verified with it on and used
    /// with it off): it holds of the integers, of any size (a
    /// contract's arithmetic is mathematical; its parameters are ghost values, which an integer converts to), with C#'s quotient, which
    /// truncates toward zero, and its remainder, of the dividend's sign. Each is erased from a normal build, as
    /// every lemma is. A product or a quotient by a
    /// constant is linear, and needs none of them.
    /// </summary>
    public static class Arith
    {
        /// <summary>A product's sign is its factors': zero if one is, positive if they are of one sign, negative if not.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void MulSign(Ghost<long> a, Ghost<long> b)
        {
            Spec.Ensures((a.Value != 0 && b.Value != 0) || a.Value * b.Value == 0);
            Spec.Ensures(!((a.Value > 0 && b.Value > 0) || (a.Value < 0 && b.Value < 0)) || a.Value * b.Value > 0);
            Spec.Ensures(!((a.Value > 0 && b.Value < 0) || (a.Value < 0 && b.Value > 0)) || a.Value * b.Value < 0);
        }

        /// <summary>Of factors that aren't negative, a product is no more than one of factors no less: a * b &lt;= c * d.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void MulMonotone(Ghost<long> a, Ghost<long> b, Ghost<long> c, Ghost<long> d)
        {
            Spec.Requires(0 <= a.Value && a.Value <= c.Value && 0 <= b.Value && b.Value <= d.Value);
            Spec.Ensures(a.Value * b.Value <= c.Value * d.Value);
        }

        /// <summary>Factors within c and d of zero have a product within c * d of it: for a bound on a product of factors of either sign.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void MulBounded(Ghost<long> a, Ghost<long> b, Ghost<long> c, Ghost<long> d)
        {
            Spec.Requires(-c.Value <= a.Value && a.Value <= c.Value && -d.Value <= b.Value && b.Value <= d.Value);
            Spec.Ensures(-(c.Value * d.Value) <= a.Value * b.Value && a.Value * b.Value <= c.Value * d.Value);
        }

        /// <summary>a * (b + c) == a * b + a * c.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void MulDistributes(Ghost<long> a, Ghost<long> b, Ghost<long> c)
        {
            Spec.Ensures(a.Value * (b.Value + c.Value) == a.Value * b.Value + a.Value * c.Value);
        }

        /// <summary>(a * b) * c == a * (b * c).</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void MulAssociates(Ghost<long> a, Ghost<long> b, Ghost<long> c)
        {
            Spec.Ensures((a.Value * b.Value) * c.Value == a.Value * (b.Value * c.Value));
        }

        /// <summary>A quotient and a remainder make up the dividend: a == b * (a / b) + a % b.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void DivRem(Ghost<long> a, Ghost<long> b)
        {
            Spec.Requires(b.Value != 0);
            Spec.Ensures(a.Value == b.Value * (a.Value / b.Value) + a.Value % b.Value);
        }

        /// <summary>A multiple of b divided by b: (q * b) / b == q, and nothing remains.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void DivOfMultiple(Ghost<long> q, Ghost<long> b)
        {
            Spec.Requires(b.Value != 0);
            Spec.Ensures((q.Value * b.Value) / b.Value == q.Value && (q.Value * b.Value) % b.Value == 0);
        }

        /// <summary>A positive number divided by more than one is less: a / b &lt; a.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void DivDecreases(Ghost<long> a, Ghost<long> b)
        {
            Spec.Requires(a.Value > 0 && b.Value > 1);
            Spec.Ensures(a.Value / b.Value < a.Value);
        }

        /// <summary>By a positive divisor, the quotient of the smaller is no more: a &lt;= c gives a / b &lt;= c / b.</summary>
        [Lemma, Trusted, Conditional(Spec.Symbol)]
        public static void DivMonotone(Ghost<long> a, Ghost<long> c, Ghost<long> b)
        {
            Spec.Requires(b.Value > 0 && a.Value <= c.Value);
            Spec.Ensures(a.Value / b.Value <= c.Value / b.Value);
        }
    }
}
