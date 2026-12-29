#nullable enable
namespace CsVerify.Bcl
{
    using System;

    /// <summary>Contracts for <see cref="string"/>: lengths (a string's characters are not modeled).</summary>
    [ContractsFor(typeof(string))]
    public static class StringContracts
    {
        [Pure]
        public static bool IsNullOrEmpty(string? value)
        {
            Spec.Ensures<bool>(r => r == (value == null || value.Length == 0));
            throw null!;
        }

        [Pure]
        public static bool IsNullOrWhiteSpace(string? value)
        {
            Spec.Ensures<bool>(r => r == (value == null || Spec.Forall(0, value.Length, i => char.IsWhiteSpace(value[i]))));
            throw null!;
        }

        [Pure]
        public static string Substring(string @this, int startIndex)
        {
            Spec.Requires(0 <= startIndex && startIndex <= @this.Length);
            Spec.Ensures<string>(r => r.Length == @this.Length - startIndex);
            Spec.Ensures<string>(r => Spec.Forall(0, @this.Length - startIndex, i => r[i] == @this[startIndex + i]));
            throw null!;
        }

        [Pure]
        public static string Substring(string @this, int startIndex, int length)
        {
            Spec.Requires(0 <= startIndex && 0 <= length && startIndex <= @this.Length - length);
            Spec.Ensures<string>(r => r.Length == length);
            Spec.Ensures<string>(r => Spec.Forall(0, length, i => r[i] == @this[startIndex + i]));
            throw null!;
        }

        public static string Concat(string? str0, string? str1)
        {
            Spec.Ensures<string>(r => r.Length == (str0 == null ? 0 : str0.Length) + (str1 == null ? 0 : str1.Length));
            Spec.Ensures<string>(r => str0 == null || Spec.Forall(0, str0.Length, i => r[i] == str0[i]));
            Spec.Ensures<string>(r => str1 == null || Spec.Forall(0, str1.Length, i => r[(str0 == null ? 0 : str0.Length) + i] == str1[i]));
            throw null!;
        }

        // (StartsWith, EndsWith and IndexOf of a string without a StringComparison compare by culture, where a character
        // may be ignorable: "a".StartsWith("a\u00AD") holds. Nothing is known of them, not even of the lengths.)
        [Pure]
        public static bool StartsWith(string @this, string value)
        {
            throw null!;
        }

        [Pure]
        public static bool EndsWith(string @this, string value)
        {
            throw null!;
        }

        [Pure]
        public static bool StartsWith(string @this, string value, StringComparison comparisonType)
        {
            Spec.Ensures<bool>(r => comparisonType != StringComparison.Ordinal ||
                r == (value.Length <= @this.Length && Spec.Forall(0, value.Length, i => @this[i] == value[i])));
            throw null!;
        }

        [Pure]
        public static bool EndsWith(string @this, string value, StringComparison comparisonType)
        {
            Spec.Ensures<bool>(r => comparisonType != StringComparison.Ordinal ||
                r == (value.Length <= @this.Length && Spec.Forall(0, value.Length, i => @this[@this.Length - value.Length + i] == value[i])));
            throw null!;
        }

        [Pure]
        public static bool StartsWith(string @this, char value)
        {
            Spec.Ensures<bool>(r => r == (@this.Length > 0 && @this[0] == value));
            throw null!;
        }

        [Pure]
        public static bool EndsWith(string @this, char value)
        {
            Spec.Ensures<bool>(r => r == (@this.Length > 0 && @this[@this.Length - 1] == value));
            throw null!;
        }

        // (Contains compares ordinally, unlike StartsWith)
        [Pure]
        public static bool Contains(string @this, string value)
        {
            Spec.Ensures<bool>(r => !r || value.Length <= @this.Length);
            Spec.Ensures<bool>(r => r == Spec.Exists(0, @this.Length - value.Length + 1, i => Spec.Forall(0, value.Length, j => @this[i + j] == value[j])));
            throw null!;
        }

        [Pure]
        public static bool Contains(string @this, char value)
        {
            Spec.Ensures<bool>(r => r == Spec.Exists(0, @this.Length, i => @this[i] == value));
            throw null!;
        }

        [Pure]
        public static int IndexOf(string @this, char value)
        {
            Spec.Ensures<int>(r => -1 <= r && r < @this.Length);
            Spec.Ensures<int>(r => r == -1 || @this[r] == value);
            Spec.Ensures<int>(r => Spec.Forall(0, r == -1 ? @this.Length : r, i => @this[i] != value));
            throw null!;
        }

        [Pure]
        public static int LastIndexOf(string @this, char value)
        {
            Spec.Ensures<int>(r => -1 <= r && r < @this.Length);
            Spec.Ensures<int>(r => r == -1 || @this[r] == value);
            Spec.Ensures<int>(r => Spec.Forall(r + 1, @this.Length, i => @this[i] != value));
            throw null!;
        }

        public static string Trim(string @this)
        {
            Spec.Ensures<string>(r => r.Length <= @this.Length);
            throw null!;
        }

        // (invariant casing maps character by character)
        public static string ToUpperInvariant(string @this)
        {
            Spec.Ensures<string>(r => r.Length == @this.Length);
            throw null!;
        }

        public static string ToLowerInvariant(string @this)
        {
            Spec.Ensures<string>(r => r.Length == @this.Length);
            throw null!;
        }
    }

    /// <summary>Contracts for <see cref="int"/>'s parsing.</summary>
    [ContractsFor(typeof(int))]
    public static class Int32Contracts
    {
        // (it throws FormatException or OverflowException on bad input: when it returns, there were digits)
        public static int Parse(string s)
        {
            Spec.Ensures(s.Length > 0);
            throw null!;
        }

        public static bool TryParse(string? s, out int result)
        {
            result = 0; // (C# wants it set before the postconditions name it; a stub's body never runs)
            Spec.Ensures(!Spec.Result<bool>() || s != null && s.Length > 0);
            Spec.Ensures(Spec.Result<bool>() || result == 0);
            throw null!;
        }
    }

    /// <summary>
    /// Contracts for <see cref="char"/>'s tests of a character's Unicode category: each is a function of the character
    /// alone (no culture is read); of which characters it holds for, only white space's says.
    /// </summary>
    [ContractsFor(typeof(char))]
    public static class CharContracts
    {
        /// <summary>Unicode's separators, and the control characters that .NET counts as white space.</summary>
        [Pure]
        public static bool IsWhiteSpace(char c)
        {
            Spec.Ensures<bool>(r => r == ('\t' <= c && c <= '\r' || c == ' ' || c == '\u0085' || c == '\u00A0' || c == '\u1680' || '\u2000' <= c && c <= '\u200A' ||
                                          c == '\u2028' || c == '\u2029' || c == '\u202F' || c == '\u205F' || c == '\u3000'));
            throw null!;
        }

        [Pure]
        public static bool IsLetter(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsDigit(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsLetterOrDigit(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsNumber(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsUpper(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsLower(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsPunctuation(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsSymbol(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsSeparator(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsControl(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsSurrogate(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsHighSurrogate(char c)
        {
            throw null!;
        }

        [Pure]
        public static bool IsLowSurrogate(char c)
        {
            throw null!;
        }
    }

    /// <summary>
    /// Contracts for <see cref="Math"/>'s functions of integers and decimals beyond Min, Max and Abs (which the verifier builds in:
    /// it must see their definitions everywhere, inside the definitions of [Pure] functions too).
    /// </summary>
    [ContractsFor(typeof(Math))]
    public static class MathContracts
    {
        [Pure]
        public static int Clamp(int value, int min, int max)
        {
            Spec.Requires(min <= max);
            Spec.Ensures<int>(r => r == (value < min ? min : value > max ? max : value));
            throw null!;
        }

        [Pure]
        public static long Clamp(long value, long min, long max)
        {
            Spec.Requires(min <= max);
            Spec.Ensures<long>(r => r == (value < min ? min : value > max ? max : value));
            throw null!;
        }

        [Pure]
        public static int Sign(int value)
        {
            Spec.Ensures<int>(r => r == (value < 0 ? -1 : value > 0 ? 1 : 0));
            throw null!;
        }

        [Pure]
        public static int Sign(long value)
        {
            Spec.Ensures<int>(r => r == (value < 0 ? -1 : value > 0 ? 1 : 0));
            throw null!;
        }

        // A decimal rounded: its sign, how near it is, and the side its mode rounds to.

        [Pure]
        public static decimal Round(decimal d)
        {
            Spec.Ensures<decimal>(r => d >= 0m ? r >= 0m : r <= 0m);
            Spec.Ensures<decimal>(r => r - d <= 1m && d - r <= 1m);
            Spec.Ensures<decimal>(r => r % 1m == 0m);
            throw null!;
        }

        [Pure]
        public static decimal Round(decimal d, int decimals)
        {
            Spec.Requires(0 <= decimals && decimals <= 28);
            Spec.Ensures<decimal>(r => d >= 0m ? r >= 0m : r <= 0m);
            Spec.Ensures<decimal>(r => r - d <= 1m && d - r <= 1m);
            Spec.Ensures<decimal>(r => decimals < 1 || (r - d <= 0.1m && d - r <= 0.1m));
            Spec.Ensures<decimal>(r => decimals < 2 || (r - d <= 0.01m && d - r <= 0.01m));
            Spec.Ensures<decimal>(r => decimals < 4 || (r - d <= 0.0001m && d - r <= 0.0001m));
            throw null!;
        }

        [Pure]
        public static decimal Round(decimal d, MidpointRounding mode)
        {
            Spec.Requires(mode >= MidpointRounding.ToEven && mode <= MidpointRounding.ToPositiveInfinity);
            Spec.Ensures<decimal>(r => d >= 0m ? r >= 0m : r <= 0m);
            Spec.Ensures<decimal>(r => r - d <= 1m && d - r <= 1m);
            Spec.Ensures<decimal>(r => r % 1m == 0m);
            Spec.Ensures<decimal>(r => (mode != MidpointRounding.ToZero || (d >= 0m ? r <= d : r >= d)) && (mode != MidpointRounding.ToNegativeInfinity || r <= d) && (mode != MidpointRounding.ToPositiveInfinity || r >= d));
            throw null!;
        }

        [Pure]
        public static decimal Round(decimal d, int decimals, MidpointRounding mode)
        {
            Spec.Requires(0 <= decimals && decimals <= 28);
            Spec.Requires(mode >= MidpointRounding.ToEven && mode <= MidpointRounding.ToPositiveInfinity);
            Spec.Ensures<decimal>(r => d >= 0m ? r >= 0m : r <= 0m);
            Spec.Ensures<decimal>(r => r - d <= 1m && d - r <= 1m);
            Spec.Ensures<decimal>(r => decimals < 1 || (r - d <= 0.1m && d - r <= 0.1m));
            Spec.Ensures<decimal>(r => decimals < 2 || (r - d <= 0.01m && d - r <= 0.01m));
            Spec.Ensures<decimal>(r => decimals < 4 || (r - d <= 0.0001m && d - r <= 0.0001m));
            Spec.Ensures<decimal>(r => (mode != MidpointRounding.ToZero || (d >= 0m ? r <= d : r >= d)) && (mode != MidpointRounding.ToNegativeInfinity || r <= d) && (mode != MidpointRounding.ToPositiveInfinity || r >= d));
            throw null!;
        }

        [Pure]
        public static decimal Ceiling(decimal d)
        {
            Spec.Ensures<decimal>(r => r >= d && r - d < 1m);
            Spec.Ensures<decimal>(r => r % 1m == 0m);
            throw null!;
        }

        [Pure]
        public static decimal Floor(decimal d)
        {
            Spec.Ensures<decimal>(r => r <= d && d - r < 1m);
            Spec.Ensures<decimal>(r => r % 1m == 0m);
            throw null!;
        }

        [Pure]
        public static decimal Truncate(decimal d)
        {
            Spec.Ensures<decimal>(r => d >= 0m ? 0m <= r && r <= d && d - r < 1m : d <= r && r <= 0m && r - d < 1m);
            Spec.Ensures<decimal>(r => r % 1m == 0m);
            throw null!;
        }
    }

    /// <summary>Contracts for <see cref="decimal"/>'s own rounding: <see cref="Math"/>'s.</summary>
    [ContractsFor(typeof(decimal))]
    public static class DecimalContracts
    {
        [Pure]
        public static decimal Round(decimal d)
        {
            Spec.Ensures<decimal>(r => d >= 0m ? r >= 0m : r <= 0m);
            Spec.Ensures<decimal>(r => r - d <= 1m && d - r <= 1m);
            Spec.Ensures<decimal>(r => r % 1m == 0m);
            throw null!;
        }

        [Pure]
        public static decimal Round(decimal d, int decimals)
        {
            Spec.Requires(0 <= decimals && decimals <= 28);
            Spec.Ensures<decimal>(r => d >= 0m ? r >= 0m : r <= 0m);
            Spec.Ensures<decimal>(r => r - d <= 1m && d - r <= 1m);
            Spec.Ensures<decimal>(r => decimals < 1 || (r - d <= 0.1m && d - r <= 0.1m));
            Spec.Ensures<decimal>(r => decimals < 2 || (r - d <= 0.01m && d - r <= 0.01m));
            Spec.Ensures<decimal>(r => decimals < 4 || (r - d <= 0.0001m && d - r <= 0.0001m));
            throw null!;
        }

        [Pure]
        public static decimal Round(decimal d, MidpointRounding mode)
        {
            Spec.Requires(mode >= MidpointRounding.ToEven && mode <= MidpointRounding.ToPositiveInfinity);
            Spec.Ensures<decimal>(r => d >= 0m ? r >= 0m : r <= 0m);
            Spec.Ensures<decimal>(r => r - d <= 1m && d - r <= 1m);
            Spec.Ensures<decimal>(r => r % 1m == 0m);
            Spec.Ensures<decimal>(r => (mode != MidpointRounding.ToZero || (d >= 0m ? r <= d : r >= d)) && (mode != MidpointRounding.ToNegativeInfinity || r <= d) && (mode != MidpointRounding.ToPositiveInfinity || r >= d));
            throw null!;
        }

        [Pure]
        public static decimal Round(decimal d, int decimals, MidpointRounding mode)
        {
            Spec.Requires(0 <= decimals && decimals <= 28);
            Spec.Requires(mode >= MidpointRounding.ToEven && mode <= MidpointRounding.ToPositiveInfinity);
            Spec.Ensures<decimal>(r => d >= 0m ? r >= 0m : r <= 0m);
            Spec.Ensures<decimal>(r => r - d <= 1m && d - r <= 1m);
            Spec.Ensures<decimal>(r => decimals < 1 || (r - d <= 0.1m && d - r <= 0.1m));
            Spec.Ensures<decimal>(r => decimals < 2 || (r - d <= 0.01m && d - r <= 0.01m));
            Spec.Ensures<decimal>(r => decimals < 4 || (r - d <= 0.0001m && d - r <= 0.0001m));
            Spec.Ensures<decimal>(r => (mode != MidpointRounding.ToZero || (d >= 0m ? r <= d : r >= d)) && (mode != MidpointRounding.ToNegativeInfinity || r <= d) && (mode != MidpointRounding.ToPositiveInfinity || r >= d));
            throw null!;
        }

        [Pure]
        public static decimal Ceiling(decimal d)
        {
            Spec.Ensures<decimal>(r => r >= d && r - d < 1m);
            Spec.Ensures<decimal>(r => r % 1m == 0m);
            throw null!;
        }

        [Pure]
        public static decimal Floor(decimal d)
        {
            Spec.Ensures<decimal>(r => r <= d && d - r < 1m);
            Spec.Ensures<decimal>(r => r % 1m == 0m);
            throw null!;
        }

        [Pure]
        public static decimal Truncate(decimal d)
        {
            Spec.Ensures<decimal>(r => d >= 0m ? 0m <= r && r <= d && d - r < 1m : d <= r && r <= 0m && r - d < 1m);
            Spec.Ensures<decimal>(r => r % 1m == 0m);
            throw null!;
        }
    }

    /// <summary>Contracts for <see cref="Random"/>: a number in the range asked for (its sequence is not modeled).</summary>
    [ContractsFor(typeof(Random))]
    public static class RandomContracts
    {
        public static int Next(Random @this)
        {
            Spec.Ensures<int>(r => 0 <= r && r < int.MaxValue);
            throw null!;
        }

        public static int Next(Random @this, int maxValue)
        {
            Spec.Requires(0 <= maxValue);
            Spec.Ensures<int>(r => maxValue == 0 ? r == 0 : 0 <= r && r < maxValue);
            throw null!;
        }

        public static int Next(Random @this, int minValue, int maxValue)
        {
            Spec.Requires(minValue <= maxValue);
            Spec.Ensures<int>(r => minValue == maxValue ? r == minValue : minValue <= r && r < maxValue);
            throw null!;
        }
    }

    /// <summary>Contracts for <see cref="System.Security.Cryptography.RandomNumberGenerator"/>: a number in the range asked for.</summary>
    [ContractsFor(typeof(System.Security.Cryptography.RandomNumberGenerator))]
    public static class RandomNumberGeneratorContracts
    {
        public static int GetInt32(int toExclusive)
        {
            Spec.Requires(0 < toExclusive);
            Spec.Ensures<int>(r => 0 <= r && r < toExclusive);
            throw null!;
        }

        public static int GetInt32(int fromInclusive, int toExclusive)
        {
            Spec.Requires(fromInclusive < toExclusive);
            Spec.Ensures<int>(r => fromInclusive <= r && r < toExclusive);
            throw null!;
        }
    }
}
