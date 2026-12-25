using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// C# shapes a domain project uses (#139): each one verifies, and beside it what must still fail, so that no shape
    /// verifies for saying nothing.
    /// </summary>
    public class DomainShapesTests
    {
        private static void Verifies(VerificationResult r, params string[] methods)
        {
            var failed = methods.Where(m => r.Errors(m).Length > 0).Select(r.Explain).ToList();
            Assert.True(failed.Count == 0, string.Join("\n", failed));
        }

        private static void Fails(VerificationResult r, string id, params string[] methods)
        {
            var wrong = methods.Where(m => !r.Errors(m).SequenceEqual(new[] { id })).Select(m => m + ": " + string.Join(",", r.Errors(m))).ToList();
            Assert.True(wrong.Count == 0, "expected " + id + " alone: " + string.Join("; ", wrong));
        }

        [Fact]
        public void AFieldOnlyConstructionWrites_IsWhatItWas_AfterCodeCalledFromHere()
        {
            // (S14: a sequence's MoveNext runs code not known, which may change anything code called may. A readonly field
            // of an object that exists isn't one of those: only that object's construction writes it. Across a loop too)
            var r = Harness.Verify(@"using System.Collections.Generic;
public sealed class Tally
{
    private readonly List<int> seen;
    private int last;
    public Tally(IEnumerable<int>? given = null)
    {
        this.seen = new List<int>();
        if (given is not null)
        {
            foreach (var x in given) { Keep(x); }
        }
    }
    private void Keep(int x) => seen.Add(x);
    public int Count => seen.Count;
    public void Fixed(IEnumerable<int> given) { var s = seen; foreach (var x in given) { } Spec.Assert(s == seen); }
    public void Written(IEnumerable<int> given) { last = 1; foreach (var x in given) { } Spec.Assert(last == 1); }
    public void Once(Action act) { Spec.Requires(Spec.Total(act)); var s = seen; act(); Spec.Assert(s == seen); }
    public void OnceWritten(Action act) { Spec.Requires(Spec.Total(act)); last = 1; act(); Spec.Assert(last == 1); }
}");
            Verifies(r, "Tally..ctor", "Keep", "Fixed", "Once");
            Fails(r, "CSV1004", "Written", "OnceWritten");
        }

        [Fact]
        public void InItsConstructor_AnObjectIsNobodyElses_UntilItIsHandedOver()
        {
            // (S14, as the code it was reduced from has it: members with private setters. Until the constructor hands this
            // over, code not known reaches none of the object; once it has, the object is one like any other)
            var r = Harness.Verify(@"using System.Collections.Generic;
using System.Linq;
public sealed record Row(int Units);
public sealed class Sums { public static readonly Sums None = new Sums(); }
public sealed class Ledger
{
    private readonly List<Row> rows;
    public Sums Sums { get; private set; }
    public int Limit { get; private set; }
    public Ledger(Sums? sums, int limit, IEnumerable<Row>? given = null)
    {
        Sums = sums ?? Sums.None;
        Limit = limit;
        this.rows = new List<Row>();
        foreach (var row in given ?? Enumerable.Empty<Row>()) { Take(row); }
    }
    private void Take(Row row) => rows.Add(row);
}
public sealed class Kept
{
    public int Limit { get; private set; }
    public Kept(int limit, IEnumerable<int> given) { Limit = limit; foreach (var x in given) { } Spec.Assert(Limit == limit); }
}
public sealed class Handed
{
    public static Handed? Last;
    public int Limit { get; private set; }
    public Handed(int limit, IEnumerable<int> given) { Limit = limit; Last = this; foreach (var x in given) { } Spec.Assert(Limit == limit); }
}
public sealed class Called
{
    public int Limit { get; private set; }
    public Called(int limit, Action act) { Spec.Requires(Spec.Total(act)); Limit = limit; act(); Spec.Assert(Limit == limit); }
}
public sealed class Caught
{
    public int Limit { get; private set; }
    public Caught(int limit, Action<Caught> act) { Spec.Requires(Spec.Total(act)); Limit = limit; act(this); Spec.Assert(Limit == limit); }
}
public sealed class Wired
{
    public static Action? Later;
    public int Limit { get; private set; }
    public Wired(int limit, IEnumerable<int> given) { Limit = limit; Later = Reset; foreach (var x in given) { } Spec.Assert(Limit == limit); }
    private void Reset() { Limit = 0; }
}");
            Verifies(r, "Ledger..ctor", "Kept..ctor", "Called..ctor");
            Fails(r, "CSV1004", "Handed..ctor", "Caught..ctor", "Wired..ctor");
        }

        [Fact]
        public void AFunctionsValue_IsItsExpressionConvertedToItsType()
        {
            // (S10: b ? Kind.A : default is a Kind, default its first member, and the function gives that as a Kind?;
            // the conversion C# adds was left out of the definition, which then didn't type check)
            var r = Harness.Verify(@"public enum Kind { A, B }
public static class Picks
{
    public static Kind? Pick(bool b) => b ? Kind.B : default;
    public static int? Number(bool b) => b ? 1 : default;
    public static long Wide(int x) => x;
    public static Kind? Block(bool b) { return b ? Kind.B : Kind.A; }
    public static void First() { Spec.Assert(Pick(false) == Kind.A); Spec.Assert(Number(false) == 0); Spec.Assert(Block(true) == Kind.B); }
    public static void NotNull() { Spec.Assert(Pick(false) == null); }
}");
            Verifies(r, "Pick", "Number", "Wide", "Block", "First");
            Fails(r, "CSV1004", "NotNull");
        }

        [Fact]
        public void AValueTypesOwnToString_IsAMethodOfIt()
        {
            // (S01: a record struct's ToString says how a value is written, and is verified as its other methods are)
            var r = Harness.Verify(@"public readonly record struct Tag(Guid Value)
{
    public override string ToString() => Value.ToString();
}
public readonly record struct Span(int From, int To)
{
    public override string ToString() => $""{From}..{To}"";
    public int Next() => To + 1;
}
public static class Texts
{
    public static string Of(Tag t) => t.ToString();
    public static string In(Span s) => $""{s}"";
}");
            Verifies(r, "Tag.ToString", "Span.ToString", "Of", "In");
            Fails(r, "CSV1010", "Next");
        }

        [Fact]
        public void ARecordsConstructorThatChainsToAnother_BuildsThatOnesValue()
        {
            // (S09: the record stays data: a value built by the second constructor is the primary one's, of what it hands
            // on; what it computes on the way is checked in the constructor itself)
            var r = Harness.Verify(@"public abstract record Note
{
    public static readonly Note None = new Blank();
    private sealed record Blank : Note;
}
public sealed record Mark(int At, int Weight, Note Note)
{
    public Mark(int at) : this(at, 1) { }
    public Mark(int at, int weight) : this(at, weight, Note.None) { }
}
public sealed record Step(int From, int To)
{
    public Step(int from) : this(from, 10 / from) { }
}
public static class Marks
{
    public static int Weight(int at) { var m = new Mark(at); Spec.Assert(m.At == at && m.Weight == 1); return m.Weight; }
    public static void Same(int at) { Spec.Assert(new Mark(at) == new Mark(at, 1)); Spec.Assert(new Mark(at, 2).Weight == 2); }
    public static void Heavier(int at) { Spec.Assert(new Mark(at).Weight == 2); }
    public static int Read(Mark m) => m.Note == Note.None ? 0 : m.Weight;
}");
            Verifies(r, "Weight", "Same", "Read");
            Fails(r, "CSV1004", "Heavier");
            // (the division is the constructor's to answer for)
            Assert.Contains("CSV1009", r.Diagnostics.Where(d => d.IsError).Select(d => d.Id));
        }

        [Fact]
        public void AWithExpressionOfARecordClass_IsANewObjectOfTheOriginalsMembers()
        {
            // (S12: a sealed record class with its own constructors is an object; with copies it, then sets what it names)
            var r = Harness.Verify(@"public sealed record Detail
{
    public Detail(int born, string? number) { Spec.Ensures(Born == born && Number == number); Born = born; Number = number; }
    public int Born { get; private init; }
    public string? Number { get; init; }
}
public static class Details
{
    public static Detail Renumber(Detail d, string? number)
    {
        Spec.Ensures<Detail>(r => r.Born == d.Born && r.Number == number);
        return d with { Number = number };
    }
    public static void Kept(Detail d) { var was = d.Number; var e = d with { Number = ""x"" }; Spec.Assert(d.Number == was && e.Number == ""x"" && e.Born == d.Born); }
    public static void Changed(Detail d) { var e = d with { Number = ""x"" }; Spec.Assert(d.Number == ""x""); }
    public static void OfNull(Detail? d) { var e = d with { Number = ""x"" }; }
}");
            Verifies(r, "Renumber", "Kept");
            Fails(r, "CSV1004", "Changed");
            Fails(r, "CSV1013", "OfNull");
        }

        [Fact]
        public void ACharsUnicodeTest_IsAFunctionOfTheCharacter()
        {
            // (S04: char.IsWhiteSpace and the like read no culture: pure, in a LINQ lambda or handed over by name; which
            // characters they hold for isn't said)
            var r = Harness.Verify(@"using System.Linq;
public static class Text
{
    public static bool HasSpace(string s) => s.Any(char.IsWhiteSpace);
    public static bool HasLetter(string s) => s.Any(c => char.IsLetter(c));
    public static void Same(char c) { Spec.Assert(char.IsWhiteSpace(c) == char.IsWhiteSpace(c)); }
    public static void Is(char c) { Spec.Assert(char.IsWhiteSpace(c)); }
}");
            Verifies(r, "HasSpace", "HasLetter", "Same");
            Fails(r, "CSV1004", "Is");
        }

        private const string Owners = @"using System.Collections.Generic;
using System.Linq;
public sealed class Account { public bool IsMain { get; set; } public string? Number { get; init; } }
public sealed class Ring : IReadOnlyList<int>
{
    public int N;
    public int Count => N;
    public int this[int index] => index;
    public IEnumerator<int> GetEnumerator() { for (var i = 0; i < N; i++) { yield return i; } }
    System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
}
";

        [Fact]
        public void APureMemberThatIsAQuery_IsAFunctionOfItsContractAlone()
        {
            // (S08: a [Pure] getter whose expression is a LINQ query no specification reads is still a function of the
            // state: a specification reads it, and what it gives is what its body, verified as code, gives. It moves with
            // what it reads; one that reads a collection behind an interface is of the whole state, as its value is of
            // whatever is behind it)
            var r = Harness.Verify(Owners + @"public sealed class Owner
{
    private readonly List<Account> accounts = new();
    private readonly IReadOnlyList<int> given;
    public Owner(IReadOnlyList<int> given) { this.given = given; }
    public IReadOnlyList<Account> Accounts => accounts;
    [Pure] public Account? Main => Accounts.FirstOrDefault(a => a.IsMain);
    [Pure] public int Mains => accounts.Count(a => a.IsMain);
    [Pure] public int Positive => given.Count(x => x > 0);
    public string? Refusal()
    {
        Spec.Ensures<string?>(r => r != null || (Main != null && Main.Number != null));
        if (Main is not { Number: not null }) { return ""no main account""; }
        return null;
    }
    public void Same() { var a = Main; var b = Main; Spec.Assert(a == b); }
    public void AfterAdd(Account x) { var a = Main; accounts.Add(x); Spec.Assert(a == Main); }
    public void AfterSet(Account x) { var a = Mains; x.IsMain = true; Spec.Assert(a == Mains); }
    public void Known() { Spec.Assert(Main != null); }
    public void Twice() { var a = Positive; var b = Positive; Spec.Assert(a == b); }
    public void Behind(Ring r) { Spec.Requires(r.N < 100); var a = Positive; r.N = r.N + 1; var b = Positive; Spec.Assert(a == b); }
}
public sealed class Holder
{
    public Owner? Inner { get; private set; }
    public int Visits { get; private set; }
    public IReadOnlyList<Account> Accounts => Inner?.Accounts ?? Array.Empty<Account>();
    [Pure] public Account? Main => Accounts.FirstOrDefault(a => a.IsMain);
    public string? Refused()
    {
        Spec.Ensures<string?>(r => r != null || (Main != null && Main.Number != null));
        if (Main is not { Number: not null }) { return ""no main account""; }
        return null;
    }
}");
            Verifies(r, "Owner.get_Main", "get_Mains", "get_Positive", "Refusal", "Same", "Twice", "Holder.get_Main", "Refused");
            Fails(r, "CSV1004", "AfterAdd", "AfterSet", "Known", "Behind");
        }

        [Fact]
        public void PureCode_MayCallAQuery_WhoseLambdasArePure()
        {
            // (the purity analyzer: a LINQ query has the effects of what it is handed; and a property written as one
            // expression is checked as any [Pure] body is)
            const string members = @"using System.Collections.Generic;
using System.Linq;
public sealed class Seen
{
    private readonly List<int> xs = new();
    private int count;
    private bool Mark(int a) { count = 1; return a > 0; }
    [Pure] public bool Clean => xs.Any(a => a > 0);
    BODY
}";
            Assert.DoesNotContain("CSV0013", Harness.Analyze(members.Replace("BODY", "")));
            Assert.Contains("CSV0013", Harness.Analyze(members.Replace("BODY", "[Pure] public bool Named => xs.Any(Mark);")));
            Assert.Contains("CSV0013", Harness.Analyze(members.Replace("BODY", "[Pure] public bool Written => xs.Any(a => { count = 1; return a > 0; });")));
            Assert.Contains("CSV0013", Harness.Analyze(members.Replace("BODY", "[Pure] public bool Called => Mark(1);")));
        }

        [Fact]
        public void AnEmptySequence_IsOne_AndAForEachReadsItsCollectionAsTheFlowGraphHasIt()
        {
            // (S15: xs ?? Enumerable.Empty<T>() and xs ?? Array.Empty<T>() in a foreach; Enumerable.Empty has no elements)
            var r = Harness.Verify(@"using System.Collections.Generic;
using System.Linq;
public sealed record Line(int Units);
public static class Baskets
{
    public static int Total(IEnumerable<Line>? lines)
    {
        var total = 0;
        foreach (var line in lines ?? Enumerable.Empty<Line>()) { total = checked(total + line.Units); }
        return total;
    }
    public static int OfArray(IEnumerable<Line>? lines)
    {
        var total = 0;
        foreach (var line in lines ?? Array.Empty<Line>()) { total = line.Units; }
        return total;
    }
    public static void None() { var n = Enumerable.Empty<int>().Count(); Spec.Assert(n == 0); }
    public static void Some(bool b, List<int> xs)
    {
        Spec.Requires(xs.Count > 0);
        IEnumerable<int> q = b ? xs : Enumerable.Empty<int>();
        var any = q.Any();
        Spec.Assert(any);
    }
}");
            Verifies(r, "Total", "OfArray", "None");
            Fails(r, "CSV1004", "Some");
        }

        [Fact]
        public void ASwitchOverATuple_TestsItsPartsInTurn()
        {
            // (S11: a discard arm of a tuple's switch expression; a part that is a nullable value, { } and null)
            var r = Harness.Verify(@"public enum Phase { Waiting, Done }
public enum Reply { Yes, No }
public static class Holds
{
    public static int Decide(Phase phase, Reply reply)
    {
        Spec.Ensures<int>(r => (phase == Phase.Waiting && reply == Reply.Yes) == (r == 1));
        return (phase, reply) switch
        {
            (Phase.Waiting, Reply.Yes) => 1,
            (Phase.Waiting, Reply.No) => 2,
            (Phase.Done, Reply.Yes or Reply.No) => 0,
            _ => throw new ArgumentOutOfRangeException(nameof(phase), ""no such phase""),
        };
    }
    public static int Parse(string kind, int parts) => (kind, parts) switch
    {
        (""a"", 2) => 1,
        (""b"", 3) => 2,
        _ => throw new InvalidOperationException(""not a kind""),
    };
    public static int Names(Guid? a, Guid? b)
    {
        Spec.Ensures<int>(r => (r == 0) == (a == null && b == null));
        Spec.Ensures<int>(r => (r == 2) == (a != null && b != null));
        return (a, b) switch { (null, { }) => 1, ({ }, { }) => 2, ({ }, null) => 3, _ => 0 };
    }
    public static int Never(Guid? a, Guid? b)
    {
        Spec.Ensures<int>(r => r != 0);
        return (a, b) switch { (null, { }) => 1, ({ }, { }) => 2, ({ }, null) => 3, _ => 0 };
    }
}");
            Verifies(r, "Decide", "Parse", "Names");
            Fails(r, "CSV1002", "Never");
        }

        [Fact]
        public void ATuple_MayHoldATuple()
        {
            // (S13: (a, (b, c)), which a tuple of more than seven parts is too: its parts read, and kept as an object; what
            // Equals of two such objects gives isn't known)
            var r = Harness.Verify(@"public sealed class Entry
{
    public string A { get; init; } = """";
    public string B { get; init; } = """";
    public string C { get; init; } = """";
    public string D { get; init; } = """";
    public string E { get; init; } = """";
    public string F { get; init; } = """";
    public string G { get; init; } = """";
    public decimal H { get; init; }
    public bool I { get; init; }
    public bool ReadsAs(Entry other) => Published.Equals(other.Published);
    private object Published => (A, B, C, D, E, F, G, (H, I));
    public static void Parts(int a, int b, int c)
    {
        var t = (a, (b, c));
        var inner = t.Item2;
        Spec.Assert(t.Item1 == a && inner.Item1 == b && t.Item2.Item2 == c);
    }
    public static void Other(int a, int b, int c) { var t = (a, (b, c)); Spec.Assert(t.Item2.Item2 == b); }
}");
            Verifies(r, "ReadsAs", "get_Published", "Parts");
            Fails(r, "CSV1004", "Other");
        }

        [Fact]
        public void ALibrarysOperatorOfValues_GivesAValueNotKnown_AndMayThrow()
        {
            // (S05: TimeSpan * double, with Math.Pow: no model of it, so nothing is known of the product, and it may throw)
            var r = Harness.Verify(@"public sealed record Backoff(TimeSpan Interval, TimeSpan Max)
{
    public TimeSpan After(int attempt)
    {
        var wait = Interval * Math.Pow(2, Math.Min(attempt, 30));
        return wait < Max ? wait : Max;
    }
    public static TimeSpan Half(TimeSpan t) => t / 2.0;
    public static double Ratio(TimeSpan t, TimeSpan u) => t / u;
    public static void Longer(TimeSpan t) { var a = t * 2.0; Spec.Assert(a >= t); }
    public static void Quiet(TimeSpan t, double f)
    {
        var r = 0;
        try { var a = t * f; r = 1; } catch (OverflowException) { r = 2; }
        Spec.Assert(r == 1);
    }
}");
            Verifies(r, "After", "Half", "Ratio");
            Fails(r, "CSV1004", "Longer", "Quiet");
        }

        [Fact]
        public void AStaticAutoProperty_IsTheStaticFieldItIsKeptIn()
        {
            // (S02: one without a setter is a static readonly field, a value that never changes; one with a setter a
            // static field. A library's call of values and of its own objects (a time zone), in a LINQ predicate: a value
            // of each element as it is read, not known, nor that it is the same again)
            var r = Harness.Verify(@"using System.Collections.Generic;
using System.Linq;
public static class Local
{
    public static TimeZoneInfo Zone { get; } = TimeZoneInfo.FindSystemTimeZoneById(""Europe/Paris"");
    public static int Limit { get; } = 5;
    public static int Count { get; set; }
    public static DateOnly DateAt(DateTime utc) => DateOnly.FromDateTime(TimeZoneInfo.ConvertTimeFromUtc(utc, Zone));
    public static int OnTheDay(List<DateTime> times, DateTime now)
    {
        Spec.Ensures<int>(r => 0 <= r && r <= times.Count);
        var today = DateAt(now);
        return times.Count(t => DateAt(t) == today);
    }
    public static void All(List<DateTime> times, DateTime now)
    {
        Spec.Requires(times.Count == 1 && times[0] == now);
        var today = DateAt(now);
        var n = times.Count(t => DateAt(t) == today);
        Spec.Assert(n == 1);
    }
    public static void Bump() { Spec.Requires(Count < 100); Spec.Ensures(Count == Spec.Old(Count) + 1); Count = Count + 1; }
    public static void Fixed() { Spec.Requires(Count < 100); var a = Limit; Bump(); Spec.Assert(a == Limit); }
    public static void Moved() { Spec.Requires(Count < 100); var a = Count; Bump(); Spec.Assert(a == Count); }
    public static void Which() { Spec.Assert(Limit == 5); }
}");
            Verifies(r, "DateAt", "OnTheDay", "Bump", "Fixed");
            Fails(r, "CSV1004", "All", "Moved", "Which");
        }

        [Fact]
        public void APartialMethodAGeneratorWrites_IsCalledByItsContract()
        {
            // (S03: the body of [GeneratedRegex]'s method is in generated code, which the run compiles and doesn't verify:
            // its callers call it by its contract, and by what that body may change)
            var options = new VerifierOptions();
            var r = Engine.VerifySources(new[]
            {
                ("Codes.cs", Harness.Usings + @"public sealed partial class Codes
{
    public static int made;
    public static bool Known(string code) { made = 3; var ok = Pattern().Length == 3; Spec.Assert(made == 3); return ok; }
    public static bool Counted(string code) { made = 3; var n = Next(); Spec.Assert(made == 3); return n > 0; }
    private static partial string Pattern();
    private static partial int Next();
}"),
                ("Codes.g.cs", @"public sealed partial class Codes
{
    private static partial string Pattern() => ""abc"";
    private static partial int Next() { made = made + 1; return made; }
}"),
            }, options);
            Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
            Verifies(r, "Known");
            Fails(r, "CSV1004", "Counted");
        }

        [Fact]
        public void ADelegateKeptInAField_AcceptsWhatItsObjectsInvariantSays()
        {
            // (S06: a Func of an interface's parameter; what a field's delegate accepts is its object's invariant to say,
            // Spec.Total of a readonly field, proved where the object is made)
            var r = Harness.Verify(@"public sealed class Account { public Guid Id { get; init; } }
public interface IAccounts { Account? ById(Guid id); }
public sealed class Lookup
{
    private readonly Func<IAccounts, Account?> find;
    private Lookup(Func<IAccounts, Account?> find) { Spec.Requires(Spec.Total(find)); this.find = find; }
    [Invariant, Pure] private bool AcceptsAny() => Spec.Total(find);
    public static Lookup ById(Guid id) => new(accounts => accounts.ById(id));
    public Account? FindIn(IAccounts accounts) => find(accounts);
}
public sealed class Scale
{
    private readonly Func<int, int> step;
    public Scale(Func<int, int> step) { Spec.Requires(Spec.Total(step)); this.step = step; }
    [Invariant, Pure] private bool AcceptsAny() => Spec.Total(step);
    public static Scale Picky() => new Scale(x => { Spec.Requires(x > 0); return x; });
}
public sealed class Loose
{
    private readonly Func<int, int> step;
    public Loose(Func<int, int> step) { this.step = step; }
    [Invariant, Pure] private bool AcceptsAny() => Spec.Total(step);
}
public sealed class Silent
{
    private readonly Func<int, int> step;
    public Silent(Func<int, int> step) { Spec.Requires(Spec.Total(step)); this.step = step; }
    public int At(int x) => step(x);
}");
            Verifies(r, "Lookup..ctor", "ById", "FindIn", "Scale..ctor");
            Fails(r, "CSV1001", "Picky", "At");
            Fails(r, "CSV1015", "Loose..ctor");
        }

        [Fact]
        public void APatternThatUnboxes_ReadsWhatTheBoxHolds()
        {
            // (#143 D1: o is 2601 of an object. Whether it is a box of the type, and the value it holds, are the object's;
            // a value boxed here is known to be one, of that value)
            var r = Harness.Verify(@"public enum Kind { A, B }
public static class Codes
{
    public static bool IsDuplicate(object? number) => number is 2601 or 2627;
    public static void OfNull() { object? o = null; var d = IsDuplicate(o); Spec.Assert(!d); }
    public static void Boxed() { object o = 2601; var d = o is 2601; Spec.Assert(d); var e = o is 2627; Spec.Assert(!e); }
    public static void Flag() { object o = true; var t = o is true; Spec.Assert(t); }
    public static int Held(object o) => o is int n && n > 0 ? n : 0;
    public static bool IsB(object o) => o is Kind.B;
    public static void Twice(object o) { var a = o is > 5; var b = o is > 5; Spec.Assert(a == b); }
    public static void Unknown(object o) { var d = o is 2601; Spec.Assert(d); }
}");
            Verifies(r, "IsDuplicate", "OfNull", "Boxed", "Flag", "Held", "IsB", "Twice");
            Fails(r, "CSV1004", "Unknown");
        }

        [Fact]
        public void ANullableValueBoxed_IsNullOrItsValuesBox()
        {
            // (#152: a nullable enum as an exception's object argument; boxed, it is null where it has no value)
            var r = Harness.Verify(@"public enum Standing { Open, Closed }
public static class Boxing
{
    public static int Rank(Standing? standing) => standing switch
    {
        null => 0,
        Standing.Open => 1,
        Standing.Closed => 2,
        _ => throw new ArgumentOutOfRangeException(nameof(standing), standing, ""Not a standing.""),
    };
    public static void OfNone() { int? n = null; object? o = n; Spec.Assert(o == null); }
    public static void OfSome() { int? n = 7; object? o = n; Spec.Assert(o != null); var same = o is 7; Spec.Assert(same); }
    public static void Unknown(int? n) { object? o = n; Spec.Assert(o != null); }
}");
            Verifies(r, "Rank", "OfNone", "OfSome");
            Fails(r, "CSV1004", "Unknown");
        }

        [Fact]
        public void AListsElement_InAQuantifierCodeEvaluates()
        {
            // (#152: a predicate over an object's list, as a ghost function's body: each xs[i] within the list)
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public sealed class Jar { public bool Sealed { get; set; } }
public sealed class Shelf
{
    public List<int> Weights { get; } = new List<int>();
    public List<Jar> Jars { get; } = new List<Jar>();
    [GhostFunction] public bool OneSealed() => Spec.Forall(0, Jars.Count, i => Spec.Forall(0, Jars.Count, j => i == j || !Jars[i].Sealed || !Jars[j].Sealed));
    public Jar? TheSealed()
    {
        Spec.Requires(OneSealed());
        return Jars.SingleOrDefault(x => x.Sealed);
    }
    [GhostFunction] public bool AllLight() => Spec.Forall(0, Weights.Count, i => Weights[i] < 10);
    [GhostFunction] public bool NoTwoAlike() => Spec.Forall(0, Weights.Count, i => Spec.Forall(0, Weights.Count, j => i == j || Weights[i] != Weights[j]));
    [GhostFunction] public bool OneTooMany() => Spec.Forall(0, Weights.Count + 1, i => Weights[i] < 10);
    public int Heaviest()
    {
        Spec.Requires(AllLight() && Weights.Count > 0);
        Spec.Ensures(Spec.Result<int>() < 10);
        return Weights[0];
    }
}");
            Verifies(r, "AllLight", "NoTwoAlike", "Heaviest", "OneSealed", "TheSealed");
            Fails(r, "CSV1003", "OneTooMany");
        }

        [Fact]
        public void AReadOnlyDictionarysValues_AreASequenceNotKnown()
        {
            // (#143 D2: IReadOnlyDictionary's Keys and Values as a LINQ source)
            var r = Harness.Verify(@"using System.Collections.Generic;
using System.Linq;
public sealed record Totals(decimal Total, decimal Units);
public sealed record Pending(decimal Total, IReadOnlyDictionary<long, decimal> UnitsByItem)
{
    public Totals Totals => new(Total, UnitsByItem.Values.Sum());
}
public static class Sums
{
    public static int Count(IReadOnlyDictionary<long, int> d) { Spec.Ensures<int>(r => r >= 0); return d.Keys.Count(); }
    public static void None(IReadOnlyDictionary<long, int> d) { var n = d.Values.Count(); Spec.Assert(n == 0); }
}");
            Verifies(r, "get_Totals", "Count");
            Fails(r, "CSV1004", "None");
        }

        [Fact]
        public void AnInterfaceOfThePrograms_MayExtendIAsyncDisposable()
        {
            // (#143 D3: an interface that extends IAsyncDisposable, a class of it, a Task of it; its delegate's call is
            // still what its precondition says)
            var r = Harness.Verify(@"using System.Threading;
using System.Threading.Tasks;
public interface IUnit : IAsyncDisposable { Task CommitAsync(CancellationToken cancellationToken = default); }
public interface IInner : IAsyncDisposable { Task CommitAsync(CancellationToken cancellationToken = default); }
public sealed class Units
{
    public async Task<IUnit> BeginAsync(Func<Task<IInner>> begin) { Spec.Requires(Spec.Pre(begin)); return new Unit(await begin()); }
    public async Task<IUnit> Unsaid(Func<Task<IInner>> begin) => new Unit(await begin());
    public static async Task Use(IUnit unit) { await unit.CommitAsync(); await unit.DisposeAsync(); }
    public static async Task Scoped(Units units, Func<Task<IInner>> begin)
    {
        Spec.Requires(Spec.Pre(begin));
        await using var unit = await units.BeginAsync(begin);
        await unit.CommitAsync();
    }
    private sealed class Unit : IUnit
    {
        private readonly IInner inner;
        public Unit(IInner inner) => this.inner = inner;
        public Task CommitAsync(CancellationToken cancellationToken = default) => inner.CommitAsync(cancellationToken);
        public ValueTask DisposeAsync() => inner.DisposeAsync();
    }
}");
            Verifies(r, "BeginAsync", "Use", "Scoped", "Unit..ctor", "Unit.CommitAsync", "Unit.DisposeAsync");
            Fails(r, "CSV1001", "Unsaid");
        }

        [Fact]
        public void AFoldOverAnAccumulatorThatIsNoScalar_GivesAValueNotKnown()
        {
            // (#143 D4: Aggregate building a string; Enumerable.Range and Repeat as sequences, with what they throw for)
            var r = Harness.Verify(@"using System.Linq;
public static class Codes
{
    private const string Characters = ""ABCDEFGH"";
    public static string Make(int length, int seed)
    {
        Spec.Requires(0 <= length && length <= 100);
        return Enumerable.Range(1, length).Select(i => Characters[(int)((((long)i + seed) % 8 + 8) % 8)]).Aggregate("""", (s, c) => s + c);
    }
    public static void Counted(int n)
    {
        Spec.Requires(0 <= n && n <= 10);
        var c = Enumerable.Range(5, n).Count();
        var total = Enumerable.Range(1, 3).Sum();
        var r = Enumerable.Repeat(7, n).Count();
        Spec.Assert(c == n && total == 6 && r == n);
    }
    public static int Below(int n) => Enumerable.Range(0, n).Count();
    public static void Text(int n)
    {
        Spec.Requires(0 <= n && n <= 10);
        var s = Enumerable.Range(0, n).Aggregate("""", (a, i) => a + ""x"");
        Spec.Assert(s.Length == n);
    }
}");
            Verifies(r, "Make", "Counted");
            Fails(r, "CSV1001", "Below");
            Fails(r, "CSV1004", "Text");
        }

        [Fact]
        public void ThisCapturedBeforeAnArgumentThatBranches_IsThis()
        {
            // (#141: M(a ?? b) in a constructor. The flow graph captures the receiver, this, before the argument's branch;
            // the capture was kept and never read back, so the call's receiver was a variable nothing had set)
            var r = Harness.Verify(@"public sealed record Part(int N);
public sealed class Late
{
    public string Name { get; private set; }
    private int n;
    private string? label;
    public Late(string name, Part? part, string? label)
    {
        Name = name;
        Set(part ?? new Part(7));
        Label(label ?? throw new ArgumentNullException(nameof(label)));
        Spec.Assert(part != null || n == 7);
    }
    private void Set(Part part) { Spec.Ensures(n == part.N); n = part.N; }
    private void Label(string label) { this.label = label; }
    public void Again(Part? part) { Set(part ?? new Part(7)); Spec.Assert(part != null || n == 7); }
    public void Other(Part? part) { Set(part ?? new Part(7)); Spec.Assert(n == 7); }
}
public sealed class Early
{
    public string Name { get; private set; }
    private int n;
    public Early(string name, Part? part) { Set(part ?? new Part(0)); Name = name; }
    private void Set(Part part) { n = part.N; }
}
public sealed class Passed
{
    public int Limit { get; private set; }
    public Passed(int limit, Part? part) { Limit = limit; Keep(this, part ?? new Part(1)); Spec.Assert(Limit == limit); }
    private static void Keep(Passed p, Part part) { p.Limit = part.N; }
}");
            Verifies(r, "Late..ctor", "Again");
            Fails(r, "CSV1004", "Other", "Passed..ctor");
            Fails(r, "CSV1015", "Early..ctor");
        }

        [Fact]
        public void AnArrayALibraryHandsBack_HoldsWhatItsTypeSays()
        {
            // (Split's string[]: no element null, as the library's type says of it, where it is handed back; an array the
            // program makes, or stores a null in, holds what it holds)
            var r = Harness.Verify(@"public static class Parts
{
    public static Guid Third(string column)
    {
        var parts = column.Split(':');
        if (parts.Length != 3) { throw new ArgumentException(""not three""); }
        return Guid.Parse(parts[2]);
    }
    public static Guid Stored(string column)
    {
        var parts = column.Split(':');
        if (parts.Length != 3) { throw new ArgumentException(""not three""); }
        parts[2] = null!;
        return Guid.Parse(parts[2]);
    }
    public static Guid Made(int n) { Spec.Requires(n == 3); var parts = new string[n]; return Guid.Parse(parts[2]); }
}");
            Verifies(r, "Third");
            Fails(r, "CSV1014", "Stored", "Made");
        }

        [Fact]
        public void ASourceThatBranches_IsWhicheverItIs()
        {
            // (a ?? b, c ? a : b as a LINQ source: the flow graph keeps it in one capture written on each path, which was
            // read as the last path's expression, so (c ? a : b).First() was b's first)
            var r = Harness.Verify(@"using System.Collections.Generic;
using System.Linq;
public static class Either
{
    public static void Lists(List<int>? a, List<int> b) { var n = (a ?? b).Count(); Spec.Assert(n == b.Count); }
    public static void Chosen(bool c, List<int> a, List<int> b) { var n = (c ? a : b).Count(); Spec.Assert(n == b.Count); }
    public static void First(bool c, int[] a, int[] b) { Spec.Requires(a.Length > 0 && b.Length > 0); var n = (c ? a : b).First(); Spec.Assert(n == b[0]); }
    public static void Given(IEnumerable<int>? xs) { var n = (xs ?? Enumerable.Empty<int>()).Count(); Spec.Assert(n == 0); }
    public static void Both(bool c, List<int> a, List<int> b) { Spec.Requires(a.Count == 2 && b.Count == 2); var n = (c ? a : b).Count(); Spec.Assert(n == 2); }
    public static int Counted(IEnumerable<int>? xs) { Spec.Ensures<int>(r => r >= 0); return (xs ?? Enumerable.Empty<int>()).Count(); }
}");
            Verifies(r, "Both", "Counted");
            Fails(r, "CSV1004", "Lists", "Chosen", "First", "Given");
        }

        [Fact]
        public void AQueryKeptAsAValue_IsSomeSequence_ReadWhenItIsEnumerated()
        {
            // (a query returned or handed to a method, not read here: an object of the library's; a lambda in it that
            // takes a value by a var pattern, a library's call of values in its predicate. Sorted by the elements
            // themselves, Order(); the greatest by a date)
            var r = Harness.Verify(@"using System.Collections.Generic;
using System.Linq;
public sealed record Stamp(DateTime At, decimal Amount, int N);
public sealed record Text(int Kind, DateOnly From);
public static class Queries
{
    public static TimeZoneInfo Here { get; } = TimeZoneInfo.FindSystemTimeZoneById(""Europe/Paris"");
    public static DateOnly DateAt(DateTime utc) => DateOnly.FromDateTime(TimeZoneInfo.ConvertTimeFromUtc(utc, Here));
    public static int Of(IEnumerable<(DateTime, decimal)> made) => 0;
    public static int In(IEnumerable<Stamp> stamps, DateTime now)
    {
        var month = DateAt(now);
        return Of(stamps.Where(t => DateAt(t.At) is var day && day.Year == month.Year && day.Month == month.Month).Select(t => (t.At, t.Amount)));
    }
    public static IEnumerable<int> Numbers(IEnumerable<Stamp> stamps) => stamps.Select(t => t.N);
    public static int Kept(IEnumerable<Stamp> stamps) { var q = stamps.Select(t => t.N); return Sum(q); }
    public static int Sum(IEnumerable<int> xs) => 0;
    public static void Known(List<Stamp> stamps) { Spec.Requires(stamps.Count == 1); var q = Numbers(stamps); var n = q.Count(); Spec.Assert(n == 1); }
    public static List<int> Sorted(List<int> xs)
    {
        Spec.Ensures<List<int>>(r => r.Count == xs.Count && Spec.Forall(0, r.Count - 1, i => r[i] <= r[i + 1]));
        return xs.Order().ToList();
    }
    public static List<int> Down(List<int> xs)
    {
        Spec.Ensures<List<int>>(r => Spec.Forall(0, r.Count - 1, i => r[i] <= r[i + 1]));
        return xs.OrderDescending().ToList();
    }
    public static Text? Current(List<Text> texts, int kind, DateOnly today) => texts.Where(t => t.Kind == kind && t.From <= today).MaxBy(t => t.From);
}");
            Verifies(r, "In", "Numbers", "Kept", "Sorted", "Current");
            Fails(r, "CSV1004", "Known");
            Fails(r, "CSV1002", "Down");
        }

        [Fact]
        public void ACollectionMadeOfAnother_IsACopy_AndASetterIsCalledWhereItsValueBranches()
        {
            // (new Dictionary<K, V>(other): of a dictionary, what that one holds; of anything else, what isn't said. A
            // property with a setter of its own assigned x ?? throw; a typed id's equality in Distinct; a source that is
            // xs ?? none in a foreach)
            var r = Harness.Verify(@"using System.Collections.Generic;
using System.Linq;
public readonly record struct Year(int Start);
public sealed record Fund(string Code);
public sealed record Mark(Year Year);
public sealed record Mail(string Value);
public sealed class Book
{
    private Mail? mail;
    private readonly List<Mark> marks = new();
    private readonly Dictionary<string, Fund> funds;
    private readonly Dictionary<int, int> goals;
    public Book(Mail mail, IEnumerable<Fund>? funds = null, IEnumerable<Mark>? marks = null, IReadOnlyDictionary<int, int>? goals = null)
    {
        this.goals = new Dictionary<int, int>(goals ?? new Dictionary<int, int>());
        var offered = new List<Fund>();
        this.funds = new Dictionary<string, Fund>();
        foreach (var fund in (funds ?? Enumerable.Empty<Fund>()).Concat(offered)) { this.funds[fund.Code] = fund; }
        foreach (var mark in marks ?? Enumerable.Empty<Mark>()) { this.marks.Add(mark); }
        if (this.marks.Select(a => a.Year).Distinct().Count() != this.marks.Count) { throw new ArgumentException(""a year twice""); }
        Mail = mail ?? throw new ArgumentNullException(nameof(mail));
    }
    public Mail Mail
    {
        get => mail ?? throw new InvalidOperationException(""no mail"");
        private set => mail = value;
    }
    public static void Same(Dictionary<int, int> d)
    {
        Spec.Requires(d.ContainsKey(1));
        var e = new Dictionary<int, int>(d);
        var has = e.ContainsKey(1);
        Spec.Assert(has && e.Count == d.Count);
    }
    public static void Other(IReadOnlyDictionary<int, int> d) { var e = new Dictionary<int, int>(d); var has = e.ContainsKey(1); Spec.Assert(has); }
}");
            Verifies(r, "Book..ctor", "Same");
            Fails(r, "CSV1004", "Other");
        }

        [Fact]
        public void ADictionary_GivesItsValuesAndKeys_AndIsReadThroughItsInterface()
        {
            // (S07: GetValueOrDefault, of the dictionary's models; Values and Keys as sequences and as collections; MaxBy
            // of no elements gives null where their type has one; IReadOnlyDictionary, whose members say nothing)
            var r = Harness.Verify(@"using System.Collections.Generic;
using System.Linq;
public sealed record Part(string Code, int Version);
public sealed class Catalogue
{
    private readonly Dictionary<int, Part> parts = new();
    private readonly IReadOnlyDictionary<string, int> limits;
    public Catalogue(IReadOnlyDictionary<string, int> limits) { this.limits = limits; }
    public static Catalogue Of(Dictionary<string, int> limits) => new Catalogue(limits);
    public IReadOnlyCollection<Part> Parts => parts.Values;
    public void Put(int key, Part part) { parts[key] = part; var found = parts.GetValueOrDefault(key); Spec.Assert(found == part); }
    public void Missing(int key) { Spec.Requires(!parts.ContainsKey(key)); var found = parts.GetValueOrDefault(key); Spec.Assert(found == null); }
    public void Any(int key) { var found = parts.GetValueOrDefault(key); Spec.Assert(found != null); }
    public int LimitOf(string code) => limits.TryGetValue(code, out var limit) ? limit : 0;
    public void Limited(string code) { var has = limits.ContainsKey(code); Spec.Assert(has); }
    public Part? Latest() => parts.Values.MaxBy(p => p.Version);
    public void OfSome() { Spec.Requires(parts.Count > 0); var latest = parts.Values.MaxBy(p => p.Version); Spec.Assert(latest != null); }
    public void OfNone() { Spec.Requires(parts.Count == 0); var latest = parts.Values.MaxBy(p => p.Version); Spec.Assert(latest == null); }
    public void OfAny() { var latest = parts.Values.MaxBy(p => p.Version); Spec.Assert(latest != null); }
    public int Versions() { var n = 0; foreach (var p in parts.Values) { n = p.Version; } return n; }
    public void Keys() { var n = parts.Keys.Count(); Spec.Assert(n == parts.Count); }
    public static int Least(List<int> xs) => xs.MinBy(x => x);
}");
            Verifies(r, "Catalogue..ctor", "Of", "get_Parts", "Put", "Missing", "LimitOf", "Latest", "OfSome", "OfNone", "Versions", "Keys");
            Fails(r, "CSV1004", "Any", "Limited", "OfAny");
            // (of a value type there is no null to give: an empty source throws)
            Fails(r, "CSV1001", "Least");
        }

        [Fact]
        public void APartOfADate_IsWithinItsRange()
        {
            var r = Harness.Verify(@"
public static class Days
{
    public static DateOnly WeekStart(DateOnly d) => d.AddDays(-(((int)d.DayOfWeek + 6) % 7));
    public static int Years(DateOnly t, DateOnly b) { var a = checked(t.Year - b.Year); return -a; }
    public static int Hours(TimeSpan t) { Spec.Ensures<int>(r => r >= -23 && r <= 23); return t.Hours; }
    public static int NoSign(TimeSpan t) { Spec.Ensures<int>(r => r >= 0); return t.Hours; }
    public static int Short(DateTime t) { Spec.Ensures<int>(r => r <= 30); return t.Day; }
}");
            foreach (var m in new[] { "WeekStart", "Years", "Hours" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1002" }, r.Errors("NoSign"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Short"));
        }

        [Fact]
        public void ADefaultKey_InAPrecondition_IsTheKeysDefault()
        {
            var r = Harness.Verify(@"
public readonly record struct RowKey(long Value);
public sealed class Row { public RowKey Id { get; } public Row(RowKey id) { Spec.Ensures(Id == id); Id = id; } }
public static class Rows
{
    public static int Add(Row r) { Spec.Requires(r.Id == default); Spec.Assert(r.Id.Value == 0); return 1; }
    public static int New() => Add(new Row(default));
    public static int Kept() => Add(new Row(new RowKey(1)));
}");
            foreach (var m in new[] { "Rows.Add", "Rows.New" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Rows.Kept"));
        }

        [Fact]
        public void AnInterfaceWithAConstant_IsOfTheSubset()
        {
            var r = Harness.Verify(@"
public interface IShelf { const int Most = 5; const string Label = ""shelf""; int Take(int n); }
public sealed class Shelf : IShelf
{
    public int Take(int n) { Spec.Ensures<int>(r => r <= IShelf.Most); return n > IShelf.Most ? IShelf.Most : n; }
    public int Over(int n) { Spec.Ensures<int>(r => r <= IShelf.Most); return IShelf.Most + 1; }
    public static int Through(IShelf s) => s.Take(1);
}");
            foreach (var m in new[] { "Shelf.Take", "Shelf.Through" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Shelf.Over"));
        }
    }
}
