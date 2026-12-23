using Xunit;

namespace CsVerify.Tests
{
    /// <summary>Closed positional record hierarchies as algebraic data types, and object invariants.</summary>
    public class DataTypeTests
    {
        // ---- a cast or a pattern under a guard says nothing where the guard is false (found by the random programs)

        private const string DeadCases = "public abstract record Shape { private Shape() { } public sealed record Dot(int X) : Shape; public sealed record Seg(int Lo, int Hi) : Shape; } " +
            "public sealed class Frac { public readonly int N, D; [Invariant, Pure] public bool Valid() => D > 0; public Frac(int n, int d) { Spec.Requires(d > 0); N = n; D = d; } } " +
            "public sealed record Range(int Lo, int Hi) { [Invariant, Pure] public bool Valid() => Lo <= Hi; } ";

        private static string[] DeadErrors(string body) => Harness.Verify("using CsVerify; " + DeadCases + "public static class C { " + body + " }").Errors("M");

        [Theory]
        [InlineData("static void M(int b) { Shape s = new Shape.Dot(b); Spec.Assert((s switch { Shape.Dot q => q.X, Shape.Seg q => q.Lo, _ => -1 }) == b + 1); }")]
        [InlineData("static void M(int b) { Shape s = new Shape.Dot(b); Spec.Assert((s switch { Shape.Dot q => q.X, Shape.Seg q => q.Lo, _ => -1 }) == b); Spec.Assert(false); }")]
        [InlineData("static void M(int b) { Shape s = new Shape.Dot(b); Spec.Assert(s is Shape.Seg q ? q.Lo == 1 : true); Spec.Assert(false); }")]
        [InlineData("static void M(int b) { Shape s = new Shape.Dot(b); Spec.Assert(!(s is Shape.Seg) || ((Shape.Seg)s).Lo == 1); Spec.Assert(false); }")]
        [InlineData("static void M(int b) { Shape s = new Shape.Dot(b); Spec.Assert((s is Shape.Seg q && q.Lo == 1) || true); Spec.Assert(false); }")]
        [InlineData("static void M(int b) { Shape s = new Shape.Dot(b); Spec.Assert(Spec.Forall(0, 1, i => !(s is Shape.Seg) || ((Shape.Seg)s).Lo == i || true)); Spec.Assert(false); }")]
        [InlineData("static void M(int[] xs, int b) { Shape s = new Shape.Dot(b); for (int i = 0; i < xs.Length; i++) { Spec.Invariant(1 != (s switch { Shape.Seg q => q.Lo, _ => -1 })); } Spec.Assert(false); }")]
        [InlineData("static void M(object o) { Spec.Requires(o is string); Spec.Assert(!(o is Frac) || ((Frac)o).D > 0); Spec.Assert(false); }")]
        [InlineData("static void M(object o) { Spec.Requires(o is string); Spec.Assert(o is Range r ? r.Lo <= r.Hi : true); Spec.Assert(false); }")]
        // (a constructor's argument outside its field's type: in ghost code, int.MaxValue + 1; a Dot of it isn't one whose X is that)
        [InlineData("[Lemma, Conditional(\"CSVERIFY_SPEC\")] static void M(int b) { Spec.Requires(b == int.MaxValue); Shape s = new Shape.Dot(b + 1); Spec.Assert(false); }")]
        [InlineData("[Lemma, Conditional(\"CSVERIFY_SPEC\")] static void M(int b) { Spec.Requires(b == int.MaxValue); Spec.Assert(new Shape.Dot(b + 1).X == b + 1); }")]
        public void ADeadCaseProvesNothing(string m) => Assert.Contains("CSV1004", DeadErrors(m));

        [Theory]
        [InlineData("static void M(int b) { Shape s = new Shape.Dot(b); Spec.Assert((s switch { Shape.Dot q => q.X, Shape.Seg q => q.Lo, _ => -1 }) == b); }")]
        [InlineData("static void M(Shape s) { if (s is Shape.Seg q) Spec.Assert(s is Shape.Seg && q.Lo == q.Lo); }")]
        [InlineData("static void M(Range r) { Spec.Assert(r.Lo <= r.Hi); }")]
        [InlineData("static void M(Range? r) { if (r != null) Spec.Assert(r.Lo <= r.Hi); }")]
        [InlineData("static void M(Frac f) { Spec.Assert(f.D > 0); }")]
        [InlineData("static void M(object o) { if (o is Frac f) Spec.Assert(f.D > 0); }")]
        [InlineData("static void M(object o) { if (o is Range r) Spec.Assert(r.Lo <= r.Hi); }")]
        // (in its field's type, a constructor's argument is its field's value)
        [InlineData("[Lemma, Conditional(\"CSVERIFY_SPEC\")] static void M(int b) { Spec.Requires(b < int.MaxValue); Spec.Assert(new Shape.Dot(b + 1).X == b + 1); }")]
        public void ALiveCaseStillProves(string m) => Assert.Empty(DeadErrors(m));

        private const string ListType = @"
public abstract record List
{
    private List() { }
    public sealed record Nil() : List;
    public sealed record Cons(int Head, List Tail) : List;
}
";
        private const string LemmaAttrs = "[Lemma, Conditional(\"CSVERIFY_SPEC\")] ";

        private const string ListFunctions = @"
    [GhostFunction] public static int Length(List xs)
    {
        Spec.Decreases(xs);
        Spec.Ensures((int r) => r >= 0);
        return xs switch { List.Nil => 0, List.Cons c => 1 + Length(c.Tail) };
    }
    [Pure] public static List Append(List xs, List ys)
    {
        Spec.Decreases(xs);
        return xs switch { List.Nil => ys, List.Cons c => new List.Cons(c.Head, Append(c.Tail, ys)) };
    }
";

        private static string[] Errors(string method, string source) =>
            Harness.Verify(ListType + "public static class C { " + ListFunctions + source + " }").Errors(method);

        // (found by the fuzzer: a pattern on a value of another case assumed the value was of the pattern's case,
        // so the code after it was unreachable, and anything provable there)
        // (#42: a case without a parameter list is the zero-field case, as Started() is)
        [Fact]
        public void ACaseWithoutAParameterList_IsTheZeroFieldCase()
        {
            const string Event = "public abstract record Event { private Event() { } public sealed record Started : Event; public sealed record Stopped(int At) : Event; } ";
            var r = Harness.Verify(Event + "public static class C { " +
                "static int Code(Event e) => e is Event.Started ? 1 : 2; " +
                "static Event Make(bool b) { Spec.Ensures<Event>(x => (x is Event.Started) == b); return b ? new Event.Started() : new Event.Stopped(3); } " +
                "static void Same() { Spec.Assert(new Event.Started() == new Event.Started()); Spec.Assert(new Event.Started() != (Event)new Event.Stopped(1)); } " +
                "static void Wrong() { Spec.Assert(new Event.Started() != new Event.Started()); } }");
            Assert.Empty(r.Errors("Code"));
            Assert.Empty(r.Errors("Make"));
            Assert.Empty(r.Errors("Same"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Wrong"));
        }

        [Fact]
        public void Patterns_OfAnotherCase_LeaveTheRestReachable()
        {
            Assert.Equal(new[] { "CSV1004" }, Errors("Prop", "static void Prop(int h) { List xs = new List.Nil(); bool t = xs is List.Cons { Tail: List.Nil }; Spec.Assert(false); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("Deconstructed", "static void Deconstructed(int h) { List xs = new List.Nil(); bool t = xs is List.Cons(var a, var b) && a > 0; Spec.Assert(false); }"));
            // and they still mean what they say
            Assert.Empty(Errors("Matches", "static void Matches(int h) { List xs = new List.Cons(h, new List.Nil()); Spec.Assert(xs is List.Cons { Tail: List.Nil }); Spec.Assert(xs is List.Cons(var a, _) && a == h); }"));
            Assert.Empty(Errors("Misses", "static void Misses(int h) { List xs = new List.Nil(); Spec.Assert(!(xs is List.Cons { Tail: List.Nil })); }"));
        }

        [Fact]
        public void StructuralRecursion_Terminates()
        {
            Assert.Empty(Errors("Length", ""));
            Assert.Empty(Errors("Append", ""));
            // recursing on the whole value is not structural
            Assert.Equal(new[] { "CSV1008" }, Errors("Bad", "[Pure] static int Bad(List xs) { Spec.Decreases(xs); return xs is List.Cons ? Bad(xs) : 0; }"));
        }

        [Fact]
        public void StructuralInduction_ProvesLemmas()
        {
            const string lemma = LemmaAttrs + @"static void AppendLength(List xs, List ys)
            {
                Spec.Decreases(xs);
                Spec.Ensures(Length(Append(xs, ys)) == Length(xs) + Length(ys));
                if (xs is List.Cons c) CALL;
            }";
            Assert.Empty(Errors("AppendLength", lemma.Replace("CALL", "AppendLength(c.Tail, ys)")));
            Assert.Equal(new[] { "CSV1002" }, Errors("AppendLength", lemma.Replace("CALL", "Spec.Assert(true)")));
        }

        [Fact]
        public void Switch_MustCoverEveryCase()
        {
            // in a definition, falling off the switch throws (CSV1011); in a specification it is ill-defined (CSV1012)
            Assert.Equal(new[] { "CSV1011" }, Errors("Head", "[Pure] static int Head(List xs) { return xs switch { List.Cons c => c.Head }; }"));
            Assert.Empty(Errors("Head", "[Pure] static int Head(List xs) { Spec.Requires(xs is List.Cons); return xs switch { List.Cons c => c.Head }; }"));
            Assert.Equal(new[] { "CSV1012" }, Errors("M", "static void M(List xs) { Spec.Requires((xs switch { List.Nil => 0 }) == 0); }"));
        }

        [Fact]
        public void Downcasts_InProofs_MustBeShown()
        {
            // in code a failed cast throws, so what follows may assume it; a definition or lemma may not throw
            Assert.Equal(new[] { "CSV1011" }, Errors("Head", "[Pure] static int Head(List xs) => ((List.Cons)xs).Head;"));
            Assert.Empty(Errors("Head", "[Pure] static int Head(List xs) { Spec.Requires(xs is List.Cons); return ((List.Cons)xs).Head; }"));
            Assert.Empty(Errors("M", "static int M(List xs) { var c = (List.Cons)xs; Spec.Assert(xs is List.Cons); return c.Head; }"));
        }

        [Fact]
        public void Construction_IsAValue()
        {
            Assert.Empty(Errors("M", @"static void M() {
                var l = new List.Cons(1, new List.Nil());
                Spec.Assert(l.Head == 1 && l.Tail is List.Nil);
                Spec.Assert(Length(l.Tail) == 0 && Length(l) == 1); // [Pure] unfolds one level per use
                Spec.Assert(l == new List.Cons(1, new List.Nil()));
                Spec.Assert(l != new List.Cons(2, new List.Nil()));
                Spec.Assert(new List.Nil() != (List)l); }"));
            Assert.Empty(Errors("M", "static void M(List.Cons a, List.Cons b) { Spec.Requires(a.Head == b.Head && a.Tail == b.Tail); Spec.Assert(a == b); }"));
            Assert.Empty(Errors("M", "static int M(List xs) => xs is List.Cons(var h, List.Nil) ? h : 0;"));
        }

        [Fact]
        public void DataValues_HaveNoIdentity()
        {
            // two allocations are different objects at run time: only value equality is modeled, never reference equality
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M() { object a = new List.Nil(); object b = new List.Nil(); Spec.Assert(a == b); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M() { object a = new List.Nil(); object b = new List.Nil(); Spec.Assert(a != b); }"));
        }

        [Fact]
        public void OpenHierarchy_HasNoKnownCases() =>
            Assert.Equal(new[] { "CSV1011" }, Harness.Verify(@"
public abstract record Shape { public sealed record Dot() : Shape; }
public static class C { [Pure] static int K(Shape s) => s switch { Shape.Dot => 0 }; }").Errors("K"));

        [Fact]
        public void PositionalFields_KeepTheirNullability()
        {
            const string named = "public sealed record Named(string Name); public static class C { BODY }";
            Assert.Empty(Harness.Verify(named.Replace("BODY", "static int L(Named n) => n.Name.Length;")).Errors("L"));
            Assert.Equal(new[] { "CSV1014" }, Harness.Verify(named.Replace("BODY", "static Named M() => new Named(null!);")).Errors("M"));
        }

        private const string Range = @"
public sealed record Range(int Lo, int Hi)
{
    [Invariant, Pure] public bool Valid() => Lo <= Hi;
    [Pure] public long Width() { Spec.Ensures((long r) => r >= 0); return (long)Hi - Lo; }
}
";

        [Fact]
        public void Invariant_IsProvedAtConstruction()
        {
            string Check(string body) => string.Join(",", Harness.Verify(Range + "public static class C { " + body + " }").Errors("M"));
            Assert.Equal("CSV1015", Check("static Range M() => new Range(2, 1);"));
            Assert.Equal("", Check("static Range M(int a) { Spec.Requires(a >= 0); return new Range(-a, a); }"));
        }

        [Fact]
        public void Invariant_HoldsOfEveryObject()
        {
            var r = Harness.Verify(Range + "public static class C { static long M(Range r) { Spec.Ensures((long w) => w >= 0); return (long)r.Hi - r.Lo; } }");
            Assert.Empty(r.Errors("M"));
            Assert.Empty(r.Errors("Width"));
        }

        [Fact]
        public void Invariant_CannotProveItself()
        {
            // Check is what the invariant is made of: verifying it may not assume the invariant
            var r = Harness.Verify(@"
public sealed record Range(int Lo, int Hi)
{
    [Invariant, Pure] public bool Valid() => Check();
    [Pure] public bool Check() { Spec.Ensures((bool b) => b); return Lo <= Hi; }
}");
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Check"));
        }

        [Fact]
        public void Invariants_MayNotReadMutableState()
        {
            // a mutable cell can be changed after the record is built, by anyone holding it: the invariant would lie
            var r = Harness.Verify(@"
public sealed class Cell { public int Val; }
public sealed record Holder(Cell C) { [Invariant, Pure] public bool Pos() => C.Val > 0; }
public static class C { static void Use(Holder h) { Spec.Assert(h.C.Val > 0); } }");
            Assert.Equal(new[] { "CSV1015" }, r.Errors("Pos"));
            // positional fields and pure functions of them are fine (the trees, Interval, FACT rely on it)
            Assert.Empty(Harness.Verify(Range).Errors("Valid"));
        }

        [Fact]
        public void ConstructorPreconditions_AreCheckedAtNew()
        {
            const string box = "public sealed class Box { public Box(int x) { Spec.Requires(x > 0); } } public static class C { BODY }";
            Assert.Equal(new[] { "CSV1001" }, Harness.Verify(box.Replace("BODY", "static Box M() => new Box(0);")).Errors("M"));
            Assert.Empty(Harness.Verify(box.Replace("BODY", "static Box M() => new Box(1);")).Errors("M"));
        }
    
        private const string Generic = @"
public abstract record List<T>
{
    private List() { }
    public sealed record Nil() : List<T>;
    public sealed record Cons(T Head, List<T> Tail) : List<T>;
}
internal abstract record Option<T>;
internal sealed record None<T>() : Option<T>;
internal sealed record Some<T>(T Value) : Option<T>;
internal static class C {
    [GhostFunction] public static int Length<T>(List<T> xs) { Spec.Decreases(xs); Spec.Ensures((int r) => r >= 0); return xs switch { List<T>.Nil => 0, List<T>.Cons c => 1 + Length(c.Tail) }; }
    [Pure] public static List<T> Append<T>(List<T> xs, List<T> ys) { Spec.Decreases(xs); return xs switch { List<T>.Nil => ys, List<T>.Cons c => new List<T>.Cons(c.Head, Append(c.Tail, ys)) }; }
    [Lemma, Conditional(""CSVERIFY_SPEC"")] static void AppendLength<T>(List<T> xs, List<T> ys) { Spec.Decreases(xs); Spec.Ensures(Length(Append(xs, ys)) == Length(xs) + Length(ys)); if (xs is List<T>.Cons c) AppendLength(c.Tail, ys); }
    [Pure] static Option<T> Nth<T>(List<T> xs, int n) { Spec.Decreases(xs); return xs switch { List<T>.Cons c => n == 0 ? new Some<T>(c.Head) : Nth(c.Tail, n - 1), _ => new None<T>() }; }
    BODY
}";

        private static string[] GenericErrors(string method, string body) => Harness.Verify(Generic.Replace("BODY", body)).Errors(method);

        [Fact]
        public void GenericDataTypes_AreOneTypeForAllInstantiations()
        {
            var r = Harness.Verify(Generic.Replace("BODY", ""));
            Assert.Empty(r.Errors("Length"));
            Assert.Empty(r.Errors("Append"));
            Assert.Empty(r.Errors("AppendLength"));
            // a List<int> built here is what the generic functions and lemmas take apart
            Assert.Empty(GenericErrors("M", @"static void M() {
                var l = new List<int>.Cons(5, new List<int>.Nil());
                Spec.Assert(Length(l.Tail) == 0 && Length(l) == 1);
                AppendLength(l, l);
                Spec.Assert(Length(Append(l, l)) == 2); }"));
        }

        [Fact]
        public void GenericCases_NeedNotBeNested()
        {
            Assert.Empty(GenericErrors("NthInRange", @"[Lemma, Conditional(""CSVERIFY_SPEC"")] static void NthInRange<T>(List<T> xs, int n) {
                Spec.Requires(0 <= n && n < Length(xs)); Spec.Decreases(xs); Spec.Ensures(Nth(xs, n) is Some<T>);
                if (xs is List<T>.Cons c && n > 0) NthInRange(c.Tail, n - 1); }"));
            Assert.Empty(GenericErrors("Get", "static int Get(Option<int> o) => o switch { Some<int> s => s.Value, None<int> => 0 };"));
        }

        [Fact]
        public void GenericEquality_FollowsTheTypeArgument()
        {
            Assert.Empty(GenericErrors("M", @"static void M() {
                Spec.Assert(new List<int>.Cons(5, new List<int>.Nil()) == new List<int>.Cons(5, new List<int>.Nil()));
                Spec.Assert(new List<int>.Cons(5, new List<int>.Nil()) != new List<int>.Cons(6, new List<int>.Nil())); }"));
            // strings compare by contents, which the verifier does not model: unknown, not wrong
            Assert.Equal(new[] { "CSV1002" }, GenericErrors("M", "static bool M(List<string> a, List<string> b) { Spec.Ensures((bool r) => r == (a == b)); return a == b; }"));
        }

        [Fact]
        public void GenericElements_AreMaybeNull()
        {
            // generic code can build a List<string> holding null (T is unconstrained), so Head is not known non-null
            Assert.Equal(new[] { "CSV1013" }, GenericErrors("M", "static int M(List<string>.Cons c) => c.Head.Length;"));
            Assert.Empty(GenericErrors("M", "static int M(List<string?>.Cons c) => c.Head == null ? 0 : c.Head.Length;"));
        }

        [Fact]
        public void ACaseWhoseConstructorChecksItsArguments_IsData()
        {
            // (a case's one constructor that checks its arguments and stores them: its value where no check throws)
            var r = Harness.Verify(@"using System.Collections.Generic;
public abstract record Report
{
    private Report() { }
    public sealed record Filled : Report
    {
        public Filled(IReadOnlyList<int> fills, string note)
        {
            if (note.Length > 10) { throw new ArgumentException(""long"", nameof(note)); }
            Fills = fills is { Count: > 0 } ? fills : throw new ArgumentException(""No fills."", nameof(fills));
            Note = note ?? throw new ArgumentNullException(nameof(note));
        }
        public IReadOnlyList<int> Fills { get; }
        public string Note { get; }
    }
    public sealed record Empty : Report;
    public sealed record Counted : Report
    {
        public Counted(int n) { N = n + 1; }
        public int N { get; }
    }
}
public static class Reports
{
    public static int Fills(Report.Filled f) { Spec.Ensures<int>(r => r == f.Fills.Count); return f.Fills.Count; }
    public static int Kind(Report r) { Spec.Ensures<int>(k => (k == 1) == (r is Report.Filled)); return r is Report.Filled ? 1 : 0; }
    public static Report Make(IReadOnlyList<int> fills) { Spec.Ensures<Report>(r => r is Report.Filled f && f.Fills == fills && fills.Count > 0); return new Report.Filled(fills, ""ok""); }
    public static Report Caught(IReadOnlyList<int> fills)
    {
        Spec.Ensures<Report>(r => fills.Count > 0 || r is Report.Empty);
        try { return new Report.Filled(fills, ""ok""); } catch (ArgumentException) { return new Report.Empty(); }
    }
    public static Report Wrong(IReadOnlyList<int> fills) { Spec.Ensures<Report>(r => r is Report.Filled f && f.Fills.Count > 1); return new Report.Filled(fills, ""ok""); }
}");
            foreach (var ok in new[] { "Reports.Fills", "Kind", "Make", "Caught" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Wrong"));
            // (one that computes what it stores is no data record)
            Assert.Contains(r.Diagnostics, d => d.Id == "CSV1902" && d.Message.Contains("Counted"));
        }

        [Fact]
        public void AnAsCastOfARecord_IsNull_WhereItIsntOfTheCase()
        {
            // (it never throws: on 0.5.28 it was assumed to succeed, and Absurd verified)
            var r = Harness.Verify(@"public abstract record Verdict
{
    private Verdict() { }
    public sealed record Yes(int Count) : Verdict;
    public sealed record No(string Reason) : Verdict;
}
public sealed record Outcome(Verdict? Verdict)
{
    public string? Why => (Verdict as Verdict.No)?.Reason;
}
public static class Casts
{
    public static string? Reason(Verdict v) { Spec.Ensures<string?>(r => (r != null) == (v is Verdict.No)); var no = v as Verdict.No; return no?.Reason; }
    public static bool Why(Outcome o) { Spec.Ensures<bool>(r => r == (o.Verdict is Verdict.No)); return o.Why != null; }
    public static int Absurd(Verdict v) { Spec.Requires(v is Verdict.Yes); Spec.Ensures<int>(r => r == 1); var no = v as Verdict.No; return 0; }
}");
            foreach (var ok in new[] { "Reason", "Why", "get_Why" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Absurd"));
        }

        [Fact]
        public void ARecord_IsEqualToItself_WhateverItsFieldsAre()
        {
            // (a field the kernel doesn't compare, a list's: two records are a relation not known, one is itself)
            var r = Harness.Verify(@"using System.Collections.Generic;
public sealed record Line(int Qty);
public sealed record Basket(IReadOnlyList<Line> Lines);
public sealed record Placed(Basket Basket, DateTime At);
public static class Use
{
    public static Placed Place(Basket b, DateTime now) { Spec.Ensures<Placed>(r => r.Basket == b); return new Placed(b, now); }
    public static bool Same(Basket b) { Spec.Ensures<bool>(r => r); return b == b; }
    public static bool Two(Basket a, Basket b) { Spec.Ensures<bool>(r => r); return a == b; }
    public static bool TwoNot(Basket a, Basket b) { Spec.Ensures<bool>(r => r); return a != b; }
}");
            Assert.True(r.Errors("Place").Length == 0, r.Explain("Place"));
            Assert.True(r.Errors("Same").Length == 0, r.Explain("Same"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Two"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("TwoNot"));
        }

        // ---- an abstract base whose constructor stores its parameters (#135)

        [Fact]
        public void ABaseThatStoresItsParameters_IsData()
        {
            var r = Harness.Verify(@"public abstract record Command
{
    private protected Command(DateTime now, Guid by)
    {
        this.Now = now;
        By = by;
    }
    public DateTime Now { get; }
    public Guid By { get; }
}
public sealed record Start(int Amount, DateTime Now, Guid By) : Command(Now, By);
public sealed record Stop(DateTime At, Guid By) : Command(At, By);
public static class Use
{
    public static int Decide(Start c) { Spec.Ensures<int>(r => r == c.Amount); return c.Amount; }
    public static Start Make(int a, DateTime now, Guid by) { Spec.Ensures<Start>(r => r.Amount == a && r.Now == now && r.By == by); return new Start(a, now, by); }
    public static DateTime When(Command c) { Spec.Ensures<DateTime>(r => r == c.Now); return c switch { Start s => s.Now, Stop s => s.At, _ => c.Now }; }
    public static Start More(Start c) { Spec.Requires(c.Amount < 100); Spec.Ensures<Start>(r => r.Amount == c.Amount + 1 && r.Now == c.Now && r.By == c.By); return c with { Amount = c.Amount + 1 }; }
    public static bool Same(Start a, Start b) { Spec.Requires(a.Amount == b.Amount && a.Now == b.Now && a.By == b.By); Spec.Ensures<bool>(r => r); return a == b; }
    public static int Parts(Start c) { Spec.Ensures<int>(r => r == c.Amount); var (amount, now, by) = c; return amount; }
    public static bool StopRight(Stop s, DateTime t) { Spec.Requires(s.At == t); Spec.Ensures<bool>(r => r); return s.Now == t; }
    public static bool StopWrong(Stop s, DateTime t) { Spec.Requires(s.At == t); Spec.Ensures<bool>(r => r); return s.Now != t; }
    public static bool Unrelated(Start a, Start b) { Spec.Ensures<bool>(r => r); return a.Now == b.Now; }
}");
            foreach (var ok in new[] { "Command..ctor", "Decide", "Make", "When", "More", "Same", "Parts", "StopRight" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1002" }, r.Errors("StopWrong"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Unrelated"));
        }

        [Fact]
        public void ABaseWhoseConstructorDoesMore_IsNotData()
        {
            // (one that checks its argument: no value's definition, so the record is an object, whose constructor runs)
            var r = Harness.Verify(@"public abstract record Checked
{
    protected Checked(int n) { if (n < 0) { throw new ArgumentOutOfRangeException(nameof(n)); } N = n; }
    public int N { get; }
}
public sealed record One(int N) : Checked(N);
public static class Use
{
    public static int Of(One c) { Spec.Ensures<int>(r => r == c.N); return c.N; }
    public static void Other() { var o = new One(3); Spec.Assert(o.N == 4); }
    public static void Zero() { var o = new One(3); Spec.Assert(o.N == 0); }
    public static void Same(One a, One b) { Spec.Requires(a.N == b.N); Spec.Assert(a == b); }
    public static void Unlike(One a, One b) { Spec.Assert(a == b); }
}");
            Assert.Empty(r.Errors("Of"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Other"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Zero"));
            // (its == compares its fields)
            Assert.Empty(r.Errors("Same"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Unlike"));
        }

        [Fact]
        public void ABasesField_IsWhatTheHeaderGivesIt_AtEveryLevel()
        {
            // (each was proved before: an argument computed two records up read by its name, a with's arguments in the
            // fields' order, and a parameter read back from a field that doesn't hold it)
            var r = Harness.Verify(@"public abstract record A(int N);
public abstract record B(int N) : A(N * 2);
public sealed record C(int X) : B(X + 1);
public sealed record D(int N) : A(N + 1);
public abstract record Clock(int Now);
public sealed record Timed(int Amount, int Now) : Clock(Now);
public sealed record Kept(int Y) : A(Y);
public static class Use
{
    public static int Twice(int x) { Spec.Requires(0 <= x && x < 100); Spec.Ensures<int>(r => r == (x + 1) * 2); return new C(x).N; }
    public static int TwiceWrong(int x) { Spec.Requires(0 <= x && x < 100); Spec.Ensures<int>(r => r == x + 1); return new C(x).N; }
    public static Timed Later(Timed c) { Spec.Ensures<Timed>(r => r.Now == 7 && r.Amount == c.Amount); return c with { Now = 7 }; }
    public static Timed LaterWrong(Timed c) { Spec.Ensures<Timed>(r => r.Amount == 7); return c with { Now = 7 }; }
    public static int Absurd(D d) { Spec.Ensures<int>(r => r == 1); return 0; }
    public static int OfD(int n) { Spec.Requires(0 <= n && n < 100); Spec.Ensures<int>(r => r == n + 1); return new D(n).N; }
    public static int First(Timed c) { Spec.Ensures<int>(r => r == c.Amount); var (amount, now) = c; return amount; }
    public static int FirstWrong(Timed c) { Spec.Ensures<int>(r => r == c.Now); var (amount, now) = c; return amount; }
    public static Kept Copied(Kept k) { return k with { N = 5 }; }
}");
            foreach (var ok in new[] { "Twice", "Later", "OfD", "First" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            foreach (var wrong in new[] { "TwiceWrong", "LaterWrong", "Absurd", "FirstWrong" })
            {
                Assert.Equal(new[] { "CSV1002" }, r.Errors(wrong));
            }
            // (a copy whose base's field is set apart from the parameter it was given: no construction's value)
            Assert.Equal(new[] { "CSV1902" }, r.Errors("Copied"));
        }

        [Fact]
        public void AnInvariant_IsProvedOnceTheInitializerHasRun()
        {
            var r = Harness.Verify(@"
public sealed record Span(int Low, int High) { public int Step { get; init; } = 1; [Invariant] [Pure] private bool Ordered() => Low <= High && Step > 0; }
public static class C
{
    static Span Made() { return new Span(1, 2) { Step = 3 }; }
    // (the invariant is of the whole value: what a step on the way to it is doesn't matter)
    static Span Moved(Span s) { Spec.Requires(s.Low < 1000 && s.High < 1000); Spec.Ensures<Span>(r => r.Low == s.Low + 1000 && r.High == s.High + 1000); return s with { Low = s.Low + 1000, High = s.High + 1000 }; }
    static Span Backwards() { return new Span(2, 1) { High = 5 }; }
    static Span MadeWrong() { return new Span(1, 2) { Step = 0 }; }
    static Span SetWrong() { return new Span(1, 2) { Low = 3 }; }
    static Span CopiedWrong(Span s) { return s with { Step = -1 }; }
    static Span CopiedMaybe(Span s, int low) { return s with { Low = low }; }
    static Span CopiedChecked(Span s, int low) { return low <= s.High ? s with { Low = low } : s; }
    static void InLoop(Span s) { for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i && i <= 3 && s != null && s.Low <= s.High); s = s with { Step = 2 }; } Spec.Assert(s.Low <= s.High); }
    static void InLoopWrong(Span s) { for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i && i <= 3); s = s with { Step = -i }; } }
}");
            foreach (var m in new[] { "C.Made", "C.Moved", "C.Backwards", "C.CopiedChecked", "C.InLoop" })
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            foreach (var m in new[] { "C.MadeWrong", "C.SetWrong", "C.CopiedWrong", "C.CopiedMaybe", "C.InLoopWrong" })
                Assert.Contains("CSV1015", r.Errors(m));
        }
    }
}
