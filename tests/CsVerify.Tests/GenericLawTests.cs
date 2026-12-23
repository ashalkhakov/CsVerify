using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A type parameter's Equals, GetHashCode and CompareTo keep to their laws, as every implementation must: Equals an
    /// equivalence, GetHashCode the same of equal values, CompareTo a total order. Of an integer or a bool, they are
    /// its value's.
    /// </summary>
    public class GenericLawTests
    {
        // (with a data type, whose rank is a function of its own)
        private const string Laws = @"using System.Collections.Generic;
public abstract record Chain { private Chain() { } public sealed record End : Chain; public sealed record Link(int N, Chain Next) : Chain; }
public static class Laws
{
    public static bool IsEnd(Chain c) => c is Chain.End;
    public static bool Same<T>(T a, T b) { Spec.Ensures<bool>(r => r == EqualityComparer<T>.Default.Equals(b, a)); return EqualityComparer<T>.Default.Equals(a, b); }
    public static bool Objects<T>(T a, T b) { Spec.Ensures<bool>(r => r == Equals(b, a)); return Equals(a, b); }
    public static bool NotNull<T>(T a, T b) where T : notnull { Spec.Ensures<bool>(r => r == b.Equals(a)); return a.Equals(b); }
    public static bool Equatable<T>(T a, T b) where T : IEquatable<T> { Spec.Ensures<bool>(r => r == EqualityComparer<T>.Default.Equals(b, a)); return a.Equals(b); }
    public static int Hash<T>(T a, T b) where T : notnull { Spec.Requires(a.Equals(b)); Spec.Ensures<int>(h => h == b.GetHashCode()); return a.GetHashCode(); }
    public static T Max<T>(T a, T b) where T : IComparable<T> { Spec.Ensures<T>(m => m.CompareTo(a) >= 0 && m.CompareTo(b) >= 0); return a.CompareTo(b) >= 0 ? a : b; }
    public static T Max3<T>(T a, T b, T c) where T : IComparable<T> { Spec.Ensures<T>(m => m.CompareTo(a) >= 0 && m.CompareTo(c) >= 0); return Max(Max(a, b), c); }
    public static int Compare<T>(T a, T b) { Spec.Ensures<int>(r => (r < 0) == (Comparer<T>.Default.Compare(b, a) > 0)); return Comparer<T>.Default.Compare(a, b); }
    public static void Transitive<T>(T a, T b, T c) { Spec.Requires(EqualityComparer<T>.Default.Equals(a, b) && EqualityComparer<T>.Default.Equals(b, c)); Spec.Assert(EqualityComparer<T>.Default.Equals(a, c)); }
    public static void Ints() { var x = Same(1, 2); var y = Same(3, 3); Spec.Assert(!x && y); }
    public static void IntMax() { var m = Max(1, 5); Spec.Assert(m >= 5); }
    public static void Strings(string s) { var x = Same(s, s); Spec.Assert(x); }
    public static void WrongEqual<T>(T a, T b) { Spec.Assert(EqualityComparer<T>.Default.Equals(a, b)); }
    public static void WrongHash<T>(T a, T b) where T : notnull { Spec.Assert(a.Equals(b) == (a.GetHashCode() == b.GetHashCode())); }
    public static void WrongOrder<T>(T a, T b) where T : IComparable<T> { Spec.Assert((a.CompareTo(b) == 0) == a.Equals(b)); }
    public static void WrongStrings(string s, string t) { var x = Same(s, t); Spec.Assert(x); }
    public static void WrongInts() { var x = Same(1, 2); Spec.Assert(x); }
}";

        [Fact]
        public void AMemberOfATypeParameter_StartsAsTheDefaultOfItsType()
        {
            // (of a class whose constructor nobody wrote, made with a type for the parameter: its own, or its base's. A
            // null its type says it never is isn't said of it: nothing follows from the two together)
            var r = Harness.Verify(@"
public abstract class Keyed<T> { public T Id { get; set; } = default!; }
public abstract class Bare<T> { public T? Id { get; set; } }
public sealed class Number : Keyed<long> { public string Name { get; set; } = """"; }
public sealed class Flag : Bare<bool> { }
public sealed class Text : Keyed<string> { }
public sealed class Maybe : Keyed<string?> { }
public class Middle<U> : Keyed<U> { }
public sealed class Deep : Middle<int> { }
public class Own<T> { public T Value { get; set; } = default!; }
public static class C
{
    public static void OfABase() { var x = new Number { Name = ""a"" }; Spec.Assert(x.Id == 0); }
    public static void NotSet() { var x = new Flag(); Spec.Assert(!x.Id); }
    public static void Null() { var x = new Maybe(); Spec.Assert(x.Id == null); }
    public static void ThroughAnother() { var x = new Deep(); Spec.Assert(x.Id == 0); }
    public static void OfItsOwn() { var x = new Own<int>(); Spec.Assert(x.Value == 0); }
    public static void Set() { var x = new Number { Id = 3 }; Spec.Assert(x.Id == 3); }
    public static void Wrong() { var x = new Number(); Spec.Assert(x.Id == 1); }
    public static void NotFalse() { var x = new Text(); var id = x.Id; Spec.Assert(false); }
    public static void Unknown<V>() { var x = new Own<V>(); var y = x.Value; Spec.Assert(false); }
}");
            foreach (var ok in new[] { "OfABase", "NotSet", "Null", "ThroughAnother", "OfItsOwn", "Set" })
            {
                Assert.True(r.Errors(ok).Length == 0, ok + ": " + r.Explain(ok));
            }
            foreach (var wrong in new[] { "Wrong", "NotFalse", "Unknown" })
            {
                Assert.Equal(new[] { "CSV1004" }, r.Errors(wrong));
            }
        }

        [Fact]
        public void ATypeParametersEqualityAndOrder_KeepToTheirLaws()
        {
            var r = Harness.Verify(Laws);
            foreach (var ok in new[] { "IsEnd", "Same", "Objects", "NotNull", "Equatable", "Hash", "Max", "Max3", "Compare", "Transitive", "Ints", "IntMax", "Strings" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            foreach (var wrong in new[] { "WrongEqual", "WrongHash", "WrongOrder", "WrongStrings", "WrongInts" })
            {
                Assert.Equal(new[] { "CSV1004" }, r.Errors(wrong));
            }
        }
    }
}
