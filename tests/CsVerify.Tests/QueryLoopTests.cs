using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A foreach over a query runs it a step at each MoveNext: its lambdas run, and its elements are read, in the state
    /// the body has left. What the body may change isn't known of the elements to come; what it doesn't change is, as is
    /// everything of a query that has been read before the loop (ToList) or before its first element (OrderBy).
    /// </summary>
    public class QueryLoopTests
    {
        private const string Types = @"using System.Collections; using System.Collections.Generic; using System.Linq; using System.Threading.Tasks;
public sealed class Cell { public int V; public int W; }
public sealed class Shelf { public int Id; public List<Cell> Cells = new List<Cell>(); public int[] Marks = new int[1]; }
public static class Change
{
    public static void Zeros(int[] a) { Spec.Modifies(ObjSet.Of(a)); for (int k = 0; k < a.Length; k++) { a[k] = 0; } }
    public static void Zero(Cell c) { Spec.Modifies(ObjSet.Of(c)); c.V = 0; }
}
";

        /// <summary>Methods of one class, each on a line of its own, verified in one run: the errors on a line are its method's and its lambdas'.</summary>
        private static void Check(params (string name, string expected, string code)[] cases)
        {
            var source = Harness.Usings + Types + "public static class C\n{\n";
            int first = source.Count(c => c == '\n');
            var r = Harness.Verify(source.Substring(Harness.Usings.Length) + string.Join("\n", cases.Select(c => "    public static " + c.code)) + "\n}");
            var errors = r.Methods.SelectMany(m => m.Diagnostics).Where(d => d.IsError).ToLookup(d => d.Span.StartLinePosition.Line);
            var wrong = cases.Select((c, k) => (c.name, c.expected, actual: string.Join(" ", errors[first + k].Select(d => d.Id).Distinct().OrderBy(x => x)), said: string.Join("; ", errors[first + k].Select(d => d.Message))))
                .Where(c => c.expected != c.actual).Select(c => $"{c.name}: expected '{c.expected}', got '{c.actual}' ({c.said})").ToList();
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
            Assert.All(cases, c => Assert.Contains(r.Methods, m => m.Name.EndsWith("C." + c.name)));
        }

        private const string NoZeros = "Spec.Requires(Spec.Forall(0, a.Length, i => a[i] != 0));", Ones = "Spec.Requires(Spec.Forall(0, a.Length, i => a[i] == 1));";

        [Fact]
        public void ALambda_RunsInTheStateTheBodyLeft() => Check(
            ("Select", "CSV1009", "void Select(int[] a) { " + NoZeros + " foreach (var t in a.Select(x => 10 / x)) { Change.Zeros(a); } }"),
            ("Where", "CSV1009", "void Where(int[] a) { " + NoZeros + " foreach (var t in a.Where(x => 10 / x > 0)) { Change.Zeros(a); } }"),
            ("Syntax", "CSV1009", "void Syntax(int[] a) { " + NoZeros + " foreach (var t in from x in a where 10 / x > 0 select x) { Change.Zeros(a); } }"),
            ("Kept", "CSV1009", "void Kept(int[] a) { " + NoZeros + " var q = a.Select(x => 10 / x); foreach (var t in q) { Change.Zeros(a); } }"),
            ("Tenths", "CSV1009", "IEnumerable<int> Tenths(int[] a) => a.Select(x => 10 / x);"),
            ("Captured", "CSV1009", "void Captured(int[] a) { int d = 1; foreach (var t in a.Select(x => 10 / d)) { d = 0; } }"),
            ("While", "CSV1009", "void While(int[] a) { " + NoZeros + " foreach (var t in a.TakeWhile(x => 10 / x > -100)) { Change.Zeros(a); } }"),
            ("Zipped", "CSV1009", "void Zipped(int[] b, int[] a) { " + NoZeros + " foreach (var t in b.Zip(a, (x, y) => x / y)) { Change.Zeros(a); } }"),
            ("Alias", "CSV1009", "void Alias(List<Cell> cs, Cell c) { Spec.Requires(Spec.Forall(0, cs.Count, i => cs[i] != null && cs[i].V != 0)); foreach (var t in cs.Select(x => 10 / x.V)) { c.V = 0; } }"),
            ("Called", "CSV1009", "void Called(List<Cell> cs) { Spec.Requires(cs.Count > 0 && Spec.Forall(0, cs.Count, i => cs[i] != null && cs[i].V != 0)); foreach (var t in cs.Select(x => 10 / x.V)) { Change.Zero(cs[cs.Count - 1]); } }"),
            ("Continued", "CSV1009", "void Continued(int[] a) { " + NoZeros + " foreach (var t in a.Select(x => 10 / x)) { if (a.Length > 1) { a[1] = 0; continue; } } }"),
            ("Inner", "CSV1009", "void Inner(int[] a, int[] b) { " + NoZeros + " foreach (var t in a.Select(x => 10 / x)) { foreach (var u in b.Where(y => y > 0)) { if (a.Length > 1) { a[1] = 0; } } } }"),
            ("AfterSort", "CSV1009", "void AfterSort(List<Cell> cs) { Spec.Requires(Spec.Forall(0, cs.Count, i => cs[i] != null && cs[i].V != 0)); foreach (var t in cs.OrderBy(x => x.V).Select(x => 10 / x.V)) { foreach (var c in cs) { c.V = 0; } } }"),
            ("Awaited", "CSV1009 CSV1013", "async Task Awaited(Cell[] cs) { Spec.Requires(Spec.Forall(0, cs.Length, i => cs[i] != null && cs[i].V != 0)); foreach (var t in cs.Select(x => 10 / x.V)) { await Task.Yield(); } }"),
            ("Flattened", "CSV1009", "void Flattened(List<Shelf> s) { foreach (var v in s.SelectMany(b => b.Marks.Select(c => 10 / c))) { foreach (var b in s) { if (b.Marks.Length > 1) { b.Marks[1] = 0; } } } }"),
            // (an exception of a lambda leaves the loop at any MoveNext)
            ("Thrown", "CSV1004", "void Thrown(int[] a) { int n = 0; try { foreach (var t in a.Select(x => checked(x + 1))) { n = 1; } } catch (OverflowException) { Spec.Assert(n == 0); } }"));

        [Fact]
        public void AFilterOfOneType_IsReadAStepAtATime() => Check(
            ("Filtered", "", "void Filtered(List<object> es) { Spec.Requires(Spec.Forall(0, es.Count, i => es[i] != null)); foreach (var c in es.OfType<Cell>().Where(x => x.V == 1)) { Spec.Assert(c.V == 1); } }"),
            ("Mapped", "", "void Mapped(List<object> es) { foreach (var v in es.OfType<Cell>().Where(x => x.V > 0).Select(x => 10 / x.V)) { } }"),
            ("MappedWrong", "CSV1009", "void MappedWrong(List<object> es) { foreach (var v in es.OfType<Cell>().Where(x => x.V > -1).Select(x => 10 / x.V)) { } }"),
            ("CastAfter", "", "void CastAfter(List<object> es) { Spec.Requires(Spec.Forall(0, es.Count, i => es[i] is Cell)); foreach (var c in es.Select(x => (Cell)x).Where(x => x.V == 1)) { Spec.Assert(c.V == 1); } }"),
            ("Changed", "CSV1004", "void Changed(List<object> es, Cell d) { foreach (var c in es.OfType<Cell>().Where(x => x.V == 1)) { d.V = 0; Spec.Assert(c.V == 1); } }"));

        [Fact]
        public void ACallThatChangesACollection_NoOtherCodeHere_IsReadWithItsMaps() => Check(
            ("Collected", "", "void Collected(List<Cell> cs, HashSet<string> names, Queue<long> ids) { Spec.Requires(Spec.Forall(0, cs.Count, i => cs[i] != null)); foreach (var c in cs.Where(x => x.V == 1)) { Named(names, ids); } } static void Named(HashSet<string> names, Queue<long> ids) { Spec.Modifies(ObjSet.Of(names).Add(ids)); names.Add(\"a\"); ids.Enqueue(1); }"));

        [Fact]
        public void AnElement_IsReadWhereItIsReached() => Check(
            ("Select", "CSV1004", "void Select(int[] a) { " + Ones + " foreach (var t in a.Select(x => x / 1)) { Spec.Assert(t == 1); Change.Zeros(a); } }"),
            ("List", "CSV1004", "void List(int[] a) { " + Ones + " IReadOnlyList<int> r = a; foreach (var t in r) { Spec.Assert(t == 1); Change.Zeros(a); } }"),
            ("Sequence", "CSV1004", "void Sequence(int[] a) { " + Ones + " IEnumerable<int> r = a; foreach (var t in r) { Spec.Assert(t == 1); Change.Zeros(a); } }"),
            ("Take", "CSV1004", "void Take(int[] a) { " + Ones + " foreach (var t in a.Take(5)) { Spec.Assert(t == 1); Change.Zeros(a); } }"),
            ("Skip", "CSV1004", "void Skip(int[] a) { " + Ones + " foreach (var t in a.Skip(1)) { Spec.Assert(t == 1); Change.Zeros(a); } }"),
            ("SkipLast", "CSV1004", "void SkipLast(int[] a) { " + Ones + " foreach (var t in a.SkipLast(1)) { Spec.Assert(t == 1); Change.Zeros(a); } }"),
            ("Concat", "CSV1004", "void Concat(int[] b, int[] a) { " + Ones + " foreach (var t in b.Where(x => x == 1).Concat(a)) { Spec.Assert(t == 1); Change.Zeros(a); } }"),
            ("Distinct", "CSV1004", "void Distinct(int[] a) { " + Ones + " foreach (var t in a.Distinct()) { Spec.Assert(t == 1); Change.Zeros(a); } }"),
            ("Outer", "CSV1004", "void Outer(List<Cell> cs, List<Shelf> s) { Spec.Requires(Spec.Forall(0, cs.Count, i => cs[i] != null && cs[i].W == 1)); foreach (var t in cs.Join(s, c => c.V, b => b.Id, (c, b) => c.W)) { Spec.Assert(t == 1); foreach (var c in cs) { c.W = 2; } } }"),
            ("Reassigned", "CSV1004", "void Reassigned(int[] a, int[] b) { " + Ones + " var c = a; foreach (var t in c.Select(x => x)) { Spec.Assert(t == 1); c = b; Change.Zeros(a); } }"));

        [Fact]
        public void NothingImpossible_IsAssumedOfAStep() => Check(
            ("Concat", "CSV1004", "void Concat(List<Cell> cs) { foreach (var c in cs.Where(x => x.V > 5).Concat(cs.Where(x => x.V < 2))) { foreach (var y in cs) { y.V = 3; } Spec.Assert(false); } }"),
            ("Join", "CSV1004", "void Join(List<Cell> cs, List<Shelf> s) { foreach (var c in cs.Join(s, x => x.V, b => b.Id, (x, b) => new { x, b })) { foreach (var y in cs) { y.V = 3; } Spec.Assert(false); } }"),
            ("Chain", "CSV1004", "void Chain(int[] a) { foreach (var t in a.Distinct().TakeWhile(x => x < 100).DefaultIfEmpty(4).Append(7).Take(9).Skip(1)) { Change.Zeros(a); Spec.Assert(false); } }"),
            ("Pairs", "CSV1004", "void Pairs(List<Shelf> s) { foreach (var p in s.SelectMany(b => b.Cells.Where(z => z.V > 0), (b, z) => new { b, z })) { foreach (var y in s) { y.Id = 3; } p.z.V = 0; Spec.Assert(false); } }"),
            ("Made", "CSV1004", "void Made(List<Cell> cs) { foreach (var c in cs.Select(x => new { x.V, X = new Cell { V = 1 } })) { foreach (var y in cs) { y.V = 3; } Spec.Assert(false); } }"));

        [Fact]
        public void ACollectionChanged_WhereAnythingEnumeratesIt()
        {
            const string changes = "Spec.Modifies(ObjSet.Of(l)); ";
            Check(
                ("Query", "CSV1001", "void Query(List<int> l) { " + changes + "foreach (var t in l.Select(x => 1)) { l.Add(1); } }"),
                ("Sequence", "CSV1001", "void Sequence(List<int> l) { " + changes + "IEnumerable<int> r = l; foreach (var t in r) { l.Add(1); } }"),
                ("Collection", "CSV1001", "void Collection(List<int> l) { " + changes + "ICollection<int> r = l; foreach (var t in r) { l.Add(1); } }"),
                ("List", "CSV1001", "void List(List<int> l) { " + changes + "IList<int> r = l; foreach (var t in r) { r.Add(1); } }"),
                ("Set", "CSV1001", "void Set(HashSet<int> l) { " + changes + "foreach (var t in l.Where(x => x > 0)) { l.Add(5); } }"),
                ("Passed", "CSV1001", "void Passed(IEnumerable<int> r, List<int> l) { " + changes + "foreach (var t in r) { l.Add(1); } }"),
                ("Covariant", "CSV1001", "void Covariant(IEnumerable<object> r, List<string> l) { " + changes + "foreach (var t in r) { l.Add(\"\"); } }"),
                ("Inner", "CSV1001", "void Inner(List<Shelf> s) { foreach (var c in s.SelectMany(b => b.Cells)) { if (s.Count > 0) { s[0].Cells.Add(c); } } }"),
                ("Awaited", "CSV1001", "async Task Awaited(IEnumerable<int> r) { foreach (var t in r) { await Task.Yield(); } }"));
        }

        [Fact]
        public void WhatTheBodyDoesNotChange_IsKnown() => Check(
            ("Close", "", "void Close(List<Cell> cs) { foreach (var c in cs.Where(c => c.V == 1)) { Spec.Assert(c.V == 1); c.V = 0; } }"),
            ("Reads", "", "void Reads(int[] a) { " + NoZeros + " int s = 0; foreach (var t in a.Select(x => 10 / x)) { s = t; } }"),
            ("OtherField", "", "void OtherField(List<Cell> cs) { Spec.Requires(Spec.Forall(0, cs.Count, i => cs[i] != null && cs[i].V != 0)); foreach (var c in cs.Where(c => 10 / c.V > 1)) { c.W = 0; } }"),
            ("Guarded", "", "void Guarded(int[] a) { foreach (var t in a.Where(x => x != 0).Select(x => 10 / x)) { Change.Zeros(a); } }"),
            ("GuardedSyntax", "", "void GuardedSyntax(List<Shelf> s) { foreach (var t in from b in s from x in b.Cells where x.V != 0 select 10 / x.V) { foreach (var b in s) { b.Id = 1; foreach (var y in b.Cells) { y.V = 0; } } } }"),
            ("Leaves", "", "void Leaves(int[] a) { " + NoZeros + " foreach (var t in a.Select(x => 10 / x)) { Change.Zeros(a); break; } }"),
            ("RemovesAndLeaves", "", "void RemovesAndLeaves(List<int> l) { Spec.Modifies(ObjSet.Of(l)); foreach (var t in l.Where(x => x > 0)) { l.Remove(t); break; } }"),
            ("Passed", "", "void Passed(int[] a) { " + NoZeros + " int n = 0; foreach (var t in a.Select(x => 10 / x)) { Spec.Invariant(n == Spec.Index(t) && n <= a.Length && Spec.Forall(n, a.Length, i => a[i] != 0)); a[n] = 0; n++; } Spec.Assert(n == a.Length); }"),
            ("Later", "CSV1006", "void Later(int[] a) { " + NoZeros + " int n = 0; foreach (var t in a.Select(x => 10 / x)) { Spec.Invariant(n == Spec.Index(t) && n <= a.Length && Spec.Forall(n, a.Length, i => a[i] != 0)); if (n + 1 < a.Length) { a[n + 1] = 0; } n++; } }"),
            ("Copies", "", "void Copies(int[] a) { var b = new int[a.Length]; int n = 0; foreach (var t in a.Select(x => x / 2)) { Spec.Invariant(n == Spec.Index(t)); b[n] = t; n++; } }"),
            ("Made", "", "void Made(List<Cell> cs) { foreach (var c in cs.Select(x => new { x.V, X = x })) { Spec.Assert(c.V == c.X.V); foreach (var y in cs) { y.V = 3; } } }"));

        [Fact]
        public void WhatIsReadFirst_IsKept() => Check(
            ("ToList", "", "void ToList(int[] a) { " + NoZeros + " foreach (var t in a.Select(x => 10 / x).ToList()) { Change.Zeros(a); } }"),
            ("ToArray", "", "void ToArray(List<int> l) { Spec.Modifies(ObjSet.Of(l)); foreach (var t in l.Where(x => x > 0).ToArray()) { Spec.Assert(t > 0); l.Remove(t); } }"),
            ("Ordered", "", "void Ordered(List<Cell> cs) { Spec.Modifies(ObjSet.Of(cs)); foreach (var c in cs.OrderBy(x => x.V)) { cs.Remove(c); } }"),
            ("OrderedThen", "", "void OrderedThen(List<Cell> cs) { Spec.Modifies(ObjSet.Of(cs)); foreach (var c in cs.OrderBy(x => x.V).Select(x => x)) { cs.Remove(c); } }"),
            ("Reversed", "", "void Reversed(List<int> l) { Spec.Modifies(ObjSet.Of(l)); foreach (var t in Enumerable.Reverse(l)) { l.Remove(t); } }"),
            ("Grouped", "", "void Grouped(List<Cell> cs) { foreach (var g in cs.GroupBy(c => c.V)) { foreach (var c in g) { c.V = 0; } } }"),
            ("Counted", "", "void Counted(List<Cell> cs) { foreach (var n in cs.GroupBy(c => c.V, (k, g) => g.Count())) { foreach (var c in cs) { c.V = 3; } } }"),
            ("Inner", "", "void Inner(List<Cell> cs, List<Shelf> s) { Spec.Modifies(ObjSet.Of(s)); foreach (var t in cs.Join(s, c => c.V, b => b.Id, (c, b) => b.Id)) { s.Clear(); } }"),
            ("Excepted", "", "void Excepted(int[] a, int[] b) { foreach (var t in a.Except(b)) { Change.Zeros(b); } }"));

        [Fact]
        public void AnotherCollection_MayBeChanged() => Check(
            ("Fresh", "", "void Fresh(IEnumerable<int> xs) { var r = new List<int>(); foreach (var t in xs) { r.Add(t); } }"),
            ("FreshOfQuery", "", "void FreshOfQuery(List<int> l) { var r = new List<int>(); foreach (var t in l.Where(x => x > 0)) { Spec.Assert(t > 0); r.Add(t); } }"),
            ("Named", "", "void Named(List<int> l, List<int> m) { Spec.Requires(l != m); Spec.Modifies(ObjSet.Of(m)); foreach (var t in l.Where(x => x > 0)) { Spec.Assert(t > 0); m.Add(t); } }"),
            // (a list of another type is another list)
            ("OtherType", "", "void OtherType(List<Cell> cs, List<int> r) { Spec.Modifies(ObjSet.Of(r)); foreach (var c in cs.Where(x => x.V > 0)) { r.Add(c.V); } }"),
            // (a sequence may be a query of any list, r.Select(v => new Cell(v)) here)
            ("OtherSequence", "CSV1001", "void OtherSequence(IEnumerable<Cell> cs, List<int> r) { Spec.Modifies(ObjSet.Of(r)); foreach (var c in cs) { r.Add(c.V); } }"),
            ("OtherInner", "", "void OtherInner(List<Shelf> s, List<int> r) { Spec.Modifies(ObjSet.Of(r)); foreach (var c in s.SelectMany(b => b.Cells)) { r.Add(c.V); } }"),
            ("Own", "", "async Task Own() { var l = new List<int>(); l.Add(1); foreach (var t in l.Where(x => x > 0)) { Spec.Assert(t > 0); await Task.Yield(); } }"));

        [Fact]
        public void ASequenceOfTheProgramsOwn_ReadsWhatItsCodeDoes()
        {
            // (a property or a helper that gives a query, an iterator: what is enumerated is the list it reads. And a list
            // that never leaves its class is in no sequence that comes from elsewhere)
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public sealed class Order { public bool Open; public int Id; }
public sealed class Book
{
    private readonly List<Order> orders = new List<Order>();
    private readonly List<Order> closed = new List<Order>();
    public IEnumerable<Order> Open => orders.Where(o => o.Open);
    public IReadOnlyList<Order> All => orders;
    private IEnumerable<int> Ids => orders.Select(o => o.Id);
    private IEnumerable<int> Either(bool b) => b ? Ids : Numbers();
    private static IEnumerable<Order> Of(List<Order> l) => l.Where(o => o.Open);
    private static IEnumerable<Order> Each(List<Order> l) { for (int i = 0; i < l.Count; i++) { yield return l[i]; } }
    private static IEnumerable<int> Numbers() { yield return 1; yield return 2; }
    private void Close(Order o) { closed.Add(o); }
    private void Reopen(Order o) { orders.Add(o); }
    public void BadProperty() { foreach (var o in Open) { orders.Remove(o); } }
    public void BadQueryOfProperty() { foreach (var o in Open.Where(o => o.Id > 0)) { orders.Remove(o); } }
    public void BadHelper() { foreach (var o in Of(orders)) { orders.Remove(o); } }
    public void BadIterator() { foreach (var o in Each(orders)) { orders.Remove(o); } }
    public void BadAll() { foreach (var o in All) { orders.Remove(o); } }
    public void BadIds() { foreach (var i in Ids) { orders.Clear(); } }
    public void BadEither(bool b) { foreach (var i in Either(b)) { orders.Clear(); } }
    public void BadQueryOfIds() { foreach (var i in Ids.Where(x => x > 1)) { orders.Clear(); } }
    public void BadExposed(IEnumerable<Order> given) { foreach (var o in given) { orders.Add(o); } }
    public void BadExposedHelper(IEnumerable<Order> given) { foreach (var o in given) { Reopen(o); } }
    public void OkToList() { foreach (var o in Open.ToList()) { orders.Remove(o); } }
    public void OkOther() { foreach (var o in Open) { closed.Add(o); } }
    public void OkNumbers() { foreach (var n in Numbers()) { orders.Clear(); } }
    public void OkKept(IEnumerable<Order> given) { foreach (var o in given) { closed.Add(o); } }
    public void OkKeptHelper(IEnumerable<Order> given) { foreach (var o in given) { Close(o); } }
    public static IEnumerable<Order> OkIterator(IEnumerable<Order> xs) { foreach (var x in xs) { if (x.Open) { yield return x; } } }
    public static int OkNested(IEnumerable<int> xs, IEnumerable<int> ys) { int n = 0; foreach (var x in xs) { foreach (var y in ys) { if (x == y) { n = x; } } } return n; }
}");
            foreach (var m in r.Methods.Where(m => m.Name.StartsWith("Book.Bad") || m.Name.StartsWith("Book.Ok")).Where(m => !m.Name.Contains("<lambda")))
            {
                Assert.True(string.Join(" ", r.Errors(m.Name).Distinct()) == (m.Name.StartsWith("Book.Bad") ? "CSV1001" : ""), r.Explain(m.Name) + m.Name);
            }
            Assert.Equal(17, r.Methods.Count(m => (m.Name.StartsWith("Book.Bad") || m.Name.StartsWith("Book.Ok")) && !m.Name.Contains("<lambda")));
        }

        [Fact]
        public void ASequenceHandedIn_MayReadAnyCollection()
        {
            // (what is handed in may be a query of a list of another type, or a view of one that isn't it: a copy is neither)
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public sealed class Order { public int Id; }
public sealed class Book
{
    public readonly List<Order> Orders = new List<Order>();
    public void BadQuery(IEnumerable<int> ids) { foreach (var i in ids) { Orders.Clear(); } }
    public static void BadView(IReadOnlyList<int> xs, List<int> l) { Spec.Requires(l != xs); foreach (var x in xs) { l.Clear(); } }
    public static void BadOfQuery(IEnumerable<int> xs, List<int> l) { Spec.Requires(l != xs); foreach (var x in xs.Where(x => x > 0)) { l.Clear(); } }
    public void OkCopy(IEnumerable<int> ids) { foreach (var i in ids.ToList()) { Orders.Clear(); } }
    public static List<int> OkNew(IEnumerable<int> ids) { var l = new List<int>(); foreach (var i in ids) { l.Add(i); } return l; }
    public static void OkView(IReadOnlyList<int> xs, List<string> l) { foreach (var x in xs) { l.Clear(); } }
}");
            foreach (var m in r.Methods.Where(m => m.Name.StartsWith("Book.Bad") || m.Name.StartsWith("Book.Ok")).Where(m => !m.Name.Contains("<lambda")))
            {
                Assert.True(string.Join(" ", r.Errors(m.Name).Distinct()) == (m.Name.StartsWith("Book.Bad") ? "CSV1001" : ""), r.Explain(m.Name) + m.Name);
            }
        }

        /// <summary>
        /// A call without a frame can't change a collection only the method reaches: a new one the loop enumerates, or a
        /// confined local's; one it made and handed on, or an element of a list of lists, it can.
        /// </summary>
        [Fact]
        public void ACopyNothingElseHolds_IsNotChangedByACall()
        {
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq; using System.Threading.Tasks;
public sealed class Q {
  private readonly List<int> kept = new(); private List<List<int>> lists = new(); private List<int>? last; private int n;
  public IReadOnlyList<int> Kept => kept; public List<List<int>> Lists => lists;
  private void Any(int e) { kept.Add(e); lists.Add(new List<int>()); n = e; }
  private void ToFirst() { if (lists.Count > 0 && lists[0] != null) { lists[0].Add(1); } }
  private void Keep(List<int> l) { last = l; }
  private void ToLast() { if (last != null) { last.Add(1); } }
  public void OkCopy(IReadOnlyList<int> a) { foreach (var e in a.ToList()) { Any(e); kept.Add(e); } }
  public void OkNamed(IReadOnlyList<int> a) { var es = a.ToList(); foreach (var e in es) { Any(e); kept.Add(e); } }
  public void OkNew(IReadOnlyList<int> a) { foreach (var e in new List<int>(a)) { Any(e); kept.Add(e); } }
  public void OkSet(IReadOnlyList<int> a) { foreach (var e in a.ToHashSet()) { Any(e); kept.Add(e); } }
  public async Task OkAwait(IReadOnlyList<int> a) { foreach (var e in a.ToList()) { await Task.Yield(); } }
  public void OkNested(IReadOnlyList<int> a) { foreach (var e in a.ToList()) { foreach (var g in a.ToList()) { Any(g); } Any(e); } }
  public void BadFirst() { Spec.Requires(lists.Count > 0 && lists[0] != null); foreach (var e in lists.First()) { ToFirst(); } }
  public void BadOwn(IReadOnlyList<int> a) { var es = a.ToList(); foreach (var e in es) { es.Add(e); } }
  public void BadOwnIf(IReadOnlyList<int> a) { var es = a.ToList(); foreach (var e in es) { if (e > 0) { es.Remove(e); } } }
  public void BadKept(IReadOnlyList<int> a) { var es = a.ToList(); Keep(es); foreach (var e in es) { ToLast(); } }
  public void BadAlias(IReadOnlyList<int> a) { var es = a.ToList(); var o = es; foreach (var e in es) { o.Add(e); } }
  public void BadLambda(IReadOnlyList<int> a) { var es = a.ToList(); Action f = () => es.Add(1); foreach (var e in es) { f(); } }
  public void BadLive() { foreach (var e in kept) { Any(e); } }
  public void BadNested(IReadOnlyList<int> a) { var es = a.ToList(); foreach (var e in es) { foreach (var g in a.ToList()) { es.Clear(); } } }
}");
            var loops = r.Methods.Where(m => m.Name.StartsWith("Q.Bad") || m.Name.StartsWith("Q.Ok")).Where(m => !m.Name.Contains("<lambda")).ToList();
            Assert.Equal(14, loops.Count);
            foreach (var m in loops)
            {
                Assert.True(string.Join(" ", r.Errors(m.Name).Distinct()) == (m.Name.StartsWith("Q.Bad") ? "CSV1001" : ""), r.Explain(m.Name) + m.Name);
            }
        }

        /// <summary>
        /// A sequence is followed to where it was made, through locals, patterns, calls and init-only properties of records
        /// made in view: arrays all, no list is being enumerated. What may be a list the class gives out, or isn't known, is any.
        /// </summary>
        [Fact]
        public void ASequence_IsFollowedToWhereItIsMade()
        {
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public abstract record Ev; public sealed record Moved(int N) : Ev; public sealed record Asked(int N);
public abstract record Answer<T>
{
    public sealed record Yes(IReadOnlyList<T> Events) : Answer<T>;
    public sealed record No(int Why) : Answer<T> { public IReadOnlyList<T> Events { get; init; } = System.Array.Empty<T>(); }
    public static Answer<T> Accept(params T[] events) => new Yes(events);
    public static Answer<T> Refuse(int why) => new No(why);
    public static Answer<T> Refuse(int why, IReadOnlyList<T> kept) => new No(why) { Events = kept };
    public static Answer<T> Of(IReadOnlyList<T> events) => new Yes(events);
    public IReadOnlyList<T> Recorded => this is Yes yes ? yes.Events : ((No)this).Events;
    public IReadOnlyList<T> Known() => this switch { Yes yes => yes.Events, No no => no.Events, _ => throw new System.InvalidOperationException() };
}
public sealed record Settable(IReadOnlyList<Ev> Events) { public IReadOnlyList<Ev> Later { get; set; } = System.Array.Empty<Ev>(); }
public record Open(IReadOnlyList<Ev> Events) { public virtual IReadOnlyList<Ev> Given => Events; }
public sealed class Doc
{
    private readonly List<Ev> unsaved = new(); private List<Ev> log = new(); private int n;
    public IReadOnlyList<Ev> Unsaved => unsaved; public IReadOnlyList<Ev> Log => log;
    private void Apply(Ev e) { log.Add(e); n = 1; }
    private Answer<Ev> Decide(Asked a) => a switch { { N: > 5 } => Answer<Ev>.Refuse(1), { N: > 3 } => Answer<Ev>.Refuse(2, new Ev[] { new Moved(1) }), _ => Move(a.N) };
    private static Answer<Ev> Move(int k) { var made = new Moved(k); return k > 0 ? Answer<Ev>.Accept(made) : Answer<Ev>.Accept(); }
    private Answer<Ev> Leaks(Asked a) => a.N > 5 ? Answer<Ev>.Refuse(1) : Answer<Ev>.Of(unsaved);
    private Answer<Ev> LeaksKept(Asked a) => a.N > 5 ? Answer<Ev>.Refuse(1, Unsaved) : Answer<Ev>.Accept();
    private Answer<Ev> LeaksView(Asked a) => Answer<Ev>.Of(unsaved.AsReadOnly());
    private static IReadOnlyList<Ev> Or(IReadOnlyList<Ev> given, IReadOnlyList<Ev> other) { if (given.Count == 0) { given = other; } return given; }
    public Answer<Ev> OkHandle(Asked a) { var d = Decide(a); foreach (var e in d.Known()) { Apply(e); unsaved.Add(e); } return d; }
    public void OkLocal(Asked a) { var es = Decide(a).Known(); foreach (var e in es) { Apply(e); unsaved.Add(e); } }
    public void OkGetter(Asked a) { var d = Decide(a); foreach (var e in d.Recorded) { Apply(e); unsaved.Add(e); } }
    public void OkExpression(int k) { IReadOnlyList<Ev> es = [new Moved(k)]; foreach (var e in es) { Apply(e); unsaved.Add(e); } }
    public void BadLeaks(Asked a) { var d = Leaks(a); foreach (var e in d.Known()) { unsaved.Add(e); } }
    public void BadKept(Asked a) { var d = LeaksKept(a); foreach (var e in d.Known()) { unsaved.Add(e); } }
    public void BadView(Asked a) { var d = LeaksView(a); foreach (var e in d.Known()) { unsaved.Add(e); } }
    public void BadGiven(Answer<Ev> d) { foreach (var e in d.Known()) { unsaved.Add(e); } }
    public void BadAssigned(Asked a) { var d = Decide(a); if (a.N > 9) { d = Leaks(a); } foreach (var e in d.Known()) { unsaved.Add(e); } }
    public void BadWith() { var d = new Answer<Ev>.No(1) with { Events = unsaved }; foreach (var e in d.Events) { unsaved.Add(e); } }
    public void BadSet() { var d = new Settable(new Ev[] { new Moved(1) }); d.Later = unsaved; foreach (var e in d.Later) { unsaved.Add(e); } }
    public void BadInitializer() { var d = new Answer<Ev>.No(1) { Events = unsaved }; foreach (var e in d.Events) { unsaved.Add(e); } }
    public void BadVirtual(Open o) { foreach (var e in o.Given) { unsaved.Add(e); } }
    public void BadParameter(Asked a) { foreach (var e in Or(new Ev[] { new Moved(1) }, unsaved)) { unsaved.Add(e); } }
    public void BadOut() { IReadOnlyList<Ev> es = new Ev[] { new Moved(1) }; Give(out es); foreach (var e in es) { unsaved.Add(e); } }
    private void Give(out IReadOnlyList<Ev> es) { es = unsaved; }
}");
            var loops = r.Methods.Where(m => m.Name.StartsWith("Doc.Bad") || m.Name.StartsWith("Doc.Ok")).ToList();
            Assert.Equal(15, loops.Count);
            var wrong = loops.Where(m => r.Errors(m.Name).Contains("CSV1001") != m.Name.StartsWith("Doc.Bad") || m.Name.StartsWith("Doc.Ok") && r.Errors(m.Name).Length > 0).Select(m => m.Name + ": " + r.Explain(m.Name)).ToList();
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        }

        /// <summary>A private method's parameter is what its callers give it, all of them in its class; a list handed in, or an empty sequence, is the one handed in.</summary>
        [Fact]
        public void APrivateMethodsSequence_IsWhatItsCallersGive()
        {
            var r = Harness.Verify(@"using System; using System.Collections.Generic; using System.Linq;
public abstract record Ev; public sealed record Moved(int N) : Ev;
public sealed record Batch(IReadOnlyList<Ev> Events);
public sealed class Doc
{
    private readonly List<Ev> unsaved = new(); private List<Ev> log = new(); private int n;
    private readonly Dictionary<int, Ev> byId = new();
    public IReadOnlyList<Ev> Unsaved => unsaved; public IReadOnlyList<Ev> Log => log; public IReadOnlyDictionary<int, Ev> ById => byId;
    private void Apply(Ev e) { log.Add(e); n = 1; }
    public void One(int k) { OkAll(new Ev[] { new Moved(k) }); OkBatch(new Batch(new Ev[] { new Moved(k) })); BadOne(new Ev[] { new Moved(k) }); BadBatch(new Batch(unsaved)); }
    public void Two() { OkAll(Array.Empty<Ev>()); BadOne(unsaved); BadNamed(Array.Empty<Ev>()); Action<IReadOnlyList<Ev>> f = BadNamed; f(unsaved); BadAgain(new Ev[] { new Moved(1) }, 3); OkThrough(new Ev[] { new Moved(2) }); BadSet(Array.Empty<Ev>()); }
    private void OkAll(IReadOnlyList<Ev> es) { foreach (var e in es) { Apply(e); unsaved.Add(e); } }
    private void OkBatch(Batch b) { foreach (var e in b.Events) { Apply(e); unsaved.Add(e); } }
    private void OkThrough(IReadOnlyList<Ev> es) { OkInner(es); }
    private void OkInner(IReadOnlyList<Ev> es) { foreach (var e in es) { Apply(e); unsaved.Add(e); } }
    private void BadOne(IReadOnlyList<Ev> es) { foreach (var e in es) { unsaved.Add(e); } }
    private void BadBatch(Batch b) { foreach (var e in b.Events) { unsaved.Add(e); } }
    private void BadNamed(IReadOnlyList<Ev> es) { foreach (var e in es) { unsaved.Add(e); } }
    private void BadAgain(IReadOnlyList<Ev> es, int k) { if (k > 0) { BadAgain(unsaved, k - 1); } foreach (var e in es) { unsaved.Add(e); } }
    private void BadSet(IReadOnlyList<Ev> es) { es = unsaved; foreach (var e in es) { unsaved.Add(e); } }
    public void BadPublic(IReadOnlyList<Ev> es) { foreach (var e in es) { unsaved.Add(e); } }
    internal void BadInternal(IReadOnlyList<Ev> es) { foreach (var e in es) { unsaved.Add(e); } }
    public void BadOrEmpty(IReadOnlyList<Ev>? es) { foreach (var e in es ?? Enumerable.Empty<Ev>()) { unsaved.Add(e); } }
}
public sealed class Shelf
{
    private readonly List<Ev> held; public IReadOnlyList<Ev> Held => held;
    public Shelf(IEnumerable<Ev>? given = null) { held = new List<Ev>(); foreach (var e in given ?? Enumerable.Empty<Ev>()) { held.Add(e); } }
}");
            var loops = r.Methods.Where(m => m.Name.StartsWith("Doc.Bad") || m.Name.StartsWith("Doc.Ok") || m.Name.StartsWith("Shelf.Shelf") || m.Name.StartsWith("Shelf..ctor")).ToList();
            Assert.Equal(13, loops.Count);
            var wrong = loops.Where(m => string.Join(" ", r.Errors(m.Name).Distinct()) != (m.Name.StartsWith("Doc.Bad") ? "CSV1001" : "")).Select(m => m.Name + ": " + r.Explain(m.Name)).ToList();
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        }

        /// <summary>
        /// While a constructor hands its object to nothing, a sequence given to it reads no collection it makes. A second
        /// name for a list, or a query over one given or else an empty one, is still that list.
        /// </summary>
        [Fact]
        public void ASequenceGivenToAConstructor_ReadsNothingItMakes()
        {
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public sealed record Item(int Id);
public static class World { public static object? Last; public static List<Item>? Lent; }
public sealed class OkOne { private readonly List<Item> held; public IReadOnlyList<Item> Held => held;
    public OkOne(IEnumerable<Item>? given) { held = new List<Item>(); foreach (var f in given ?? Enumerable.Empty<Item>()) { held.Add(f); } } }
public sealed class OkCalls { private readonly List<Item> held; private int n; public IReadOnlyList<Item> Held => held; private void Take(Item f) { held.Add(f); n = 1; }
    public OkCalls(IEnumerable<Item> given) { held = new List<Item>(); foreach (var f in given) { Take(f); } } }
public sealed class OkJoined { private readonly Dictionary<int, Item> held; public IReadOnlyDictionary<int, Item> Held => held;
    public OkJoined(IEnumerable<Item>? given, bool none) { held = new Dictionary<int, Item>(); var more = none ? Enumerable.Empty<Item>() : new[] { new Item(1) }; foreach (var f in (given ?? Enumerable.Empty<Item>()).Concat(more)) { held[f.Id] = f; } }
    public void BadJoined(IEnumerable<Item>? given, bool none) { var more = none ? Enumerable.Empty<Item>() : new[] { new Item(1) }; foreach (var f in (given ?? Enumerable.Empty<Item>()).Concat(more)) { held[f.Id] = f; } } }
public sealed class BadHandsItself { private readonly List<Item> held; public IReadOnlyList<Item> Held => held;
    public BadHandsItself(IEnumerable<Item> given) { held = new List<Item>(); World.Last = this; foreach (var f in given) { held.Add(f); } } }
public sealed class BadLends { private readonly List<Item> held;
    public BadLends(IEnumerable<Item> given) { held = new List<Item>(); World.Lent = held; foreach (var f in given) { held.Add(f); } } }
public sealed class BadCallHandsItself { private readonly List<Item> held; public IReadOnlyList<Item> Held => held; private void Leak() { World.Last = this; }
    public BadCallHandsItself(IEnumerable<Item> given) { held = new List<Item>(); Leak(); foreach (var f in given) { held.Add(f); } } }
public sealed class BadIsGiven { private readonly List<Item> held;
    public BadIsGiven(List<Item> given) { held = given; foreach (var f in given) { held.Add(f); } } }
public sealed class BadOther { private readonly List<Item> held; public IReadOnlyList<Item> Held => held; private void Take(Item f) { held.Add(f); } private void Pass(BadOther o, Item f) { o.Take(f); }
    public BadOther(IEnumerable<Item> given, BadOther other) { held = new List<Item>(); foreach (var f in given) { Pass(other, f); } } }
public sealed class Kept { private readonly List<int> kept = new(); public int Count() => kept.Count;
    public void OkGiven(IEnumerable<int> given) { foreach (var x in given) { kept.Add(1); } }
    public void BadAlias() { IEnumerable<int> v = kept; foreach (var x in v) { kept.Add(1); } }
    public void BadAliasRead() { IReadOnlyList<int> v = kept; foreach (var x in v) { kept.Add(1); } }
    public void BadAliasQuery() { var q = kept.Where(x => x > 0); foreach (var x in q) { kept.Add(1); } } }
public sealed class Shown { private readonly List<Item> list = new(); public IReadOnlyList<Item> List => list;
    public void BadQuery(IEnumerable<Item>? given) { foreach (var f in (given ?? Enumerable.Empty<Item>()).Where(x => true)) { list.Add(f); } } }");
            var loops = r.Methods.Where(m => !m.Name.Contains("<")).Where(m => m.Name.Contains(".Ok") || m.Name.Contains(".Bad") || (m.Name.StartsWith("Ok") || m.Name.StartsWith("Bad")) && m.Name.EndsWith("ctor")).ToList();
            Assert.Equal(14, loops.Count);
            var wrong = loops.Where(m => string.Join(" ", r.Errors(m.Name).Distinct()) != (m.Name.Contains("Bad") ? "CSV1001" : "")).Select(m => m.Name + ": " + r.Explain(m.Name)).ToList();
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        }

        /// <summary>
        /// A list that a call made, filled and handed out as a read-only interface is no list anything changes: unless the
        /// call put it elsewhere too, or the program casts one back.
        /// </summary>
        [Theory]
        [InlineData("", false)]
        [InlineData("public static class Casts { public static void Add(IReadOnlyList<Ev> v, Ev e) { if (v is List<Ev> l) { l.Add(e); } } }", true)]
        [InlineData("public static class Casts { public static void Add(object v, Ev e) { ((ICollection<Ev>)v).Add(e); } }", true)]
        [InlineData("public static class Casts { public static int Count(object v) { return v is List<string> l ? l.Count : 0; } }", false)]
        [InlineData("public static class Casts { public static T To<T>(object v) where T : class { return (T)v; } public static string A(object v) { return To<string>(v); } }", false)]
        [InlineData("public static class Casts { public static T To<T>(object v) where T : Ev { return (T)v; } }", false)]
        [InlineData("public static class Casts { public static T To<T>(object v) { return (T)v; } public static T Via<T>(object v) { return To<T>(v); } public static Moved A(object v) { return Via<Moved>(v); } }", false)]
        [InlineData("public static class Casts { public static T To<T>(object v) where T : class { return (T)v; } }", false)]
        [InlineData("public static class Casts { public static string A(object v) { dynamic d = v; int n = (int)d.N; d.N = 3; return d.ToString(); } }", false)]
        [InlineData("public static class Casts { public static T To<T>(object v) where T : class { return (T)v; } public static List<Ev> A(object v) { return To<List<Ev>>(v); } }", true)]
        [InlineData("public static class Casts { public static T To<T>(object v) { return (T)v; } public static T Via<T>(object v) { return To<T>(v); } public static ICollection<Ev> A(object v) { return Via<ICollection<Ev>>(v); } }", true)]
        [InlineData("public static class Casts { public static T To<T>(object v, T like) { return (T)v; } public static void A(object v, List<Ev> l) { To(v, l).Clear(); } }", true)]
        [InlineData("public static class Casts { public static T To<T>(this object v) { return (T)v; } public static void A(object v) { v.To<List<Ev>>().Clear(); } }", true)]
        [InlineData("public static class Casts { public static void A(object v, Ev e) { dynamic d = v; d.Add(e); } }", true)]
        [InlineData("public static class Casts { public static List<Ev> A(object v) { dynamic d = v; return d; } }", true)]
        [InlineData("public static class Casts { public static void A(object v) { dynamic d = v; World.Fill(d); } }", true)]
        [InlineData("public static class Casts { public static void A(object v, Ev e) { dynamic d = v; d[0] = e; } }", true)]
        [InlineData("public sealed class Box<T> { public T To(object v) { return (T)v; } } public static class Casts { public static void A(object v) { new Box<List<Ev>>().To(v).Clear(); } }", true)]
        [InlineData("public interface ITo { T To<T>(object v); } public sealed class Tos : ITo { public T To<T>(object v) { return (T)v; } } public static class Casts { public static void A(ITo t, object v) { t.To<List<Ev>>(v).Clear(); } }", true)]
        [InlineData("public static class Lib { public static dynamic Any(object v) { return v; } } public static class Casts { public static void A(object v, Ev e) { var d = Lib.Any(v); d.Add(e); } }", true)]
        public void AListACallBuilt_IsChangedByNobody(string more, bool cast)
        {
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public abstract record Ev; public sealed record Moved(int N) : Ev;
public sealed record Batch(IReadOnlyList<Ev> Events);
public static class World { public static List<Ev>? Lent; public static void Fill(List<Ev> l) { World.Lent = l; } }
public sealed class Doc
{
    private readonly List<Ev> unsaved = new(); private List<Ev> log = new(); private int n; private readonly List<Ev> shown = new();
    public IReadOnlyList<Ev> Unsaved => unsaved; public IReadOnlyList<Ev> Log => log; public IReadOnlyList<Ev> Shown => shown;
    private void Apply(Ev e) { log.Add(e); n = 1; }
    private static IReadOnlyList<Ev> Built(int k) { var l = new List<Ev>(); if (k > 0) { l.Add(new Moved(k)); } return l; }
    private IReadOnlyList<Ev> Taken() { var taken = unsaved.ToList(); unsaved.Clear(); return taken; }
    private static Batch Batched(int k) { var l = new List<Ev> { new Moved(k) }; return new Batch(l); }
    private static List<Ev> Open(int k) { var l = new List<Ev> { new Moved(k) }; return l; }
    private static IReadOnlyList<Ev> Lends(int k) { var l = new List<Ev> { new Moved(k) }; World.Fill(l); return l; }
    private IReadOnlyList<Ev> Stores(int k) { var l = new List<Ev> { new Moved(k) }; log = l; return l; }
    private IReadOnlyList<Ev> Either(int k) { var l = new List<Ev>(); if (k > 0) { l = unsaved; } return l; }
    private static IReadOnlyList<Ev> Given(List<Ev> l) => l;
    private static Batch Nested(int k) => new Batch(Open(k));
    private static Batch NestedLocal(int k) { var l = Open(k); l.Add(new Moved(k)); return new Batch(l); }
    private List<Ev> Mine() => unsaved;
    private Batch NestedMine() => new Batch(Mine());
    private static List<Ev> OpenLent(int k) { var l = new List<Ev> { new Moved(k) }; World.Fill(l); return l; }
    private static Batch NestedLent(int k) => new Batch(OpenLent(k));
    public void OkNested(int k) { foreach (var e in Nested(k).Events) { Apply(e); unsaved.Add(e); } }
    public void OkNestedLocal(int k) { foreach (var e in NestedLocal(k).Events) { Apply(e); unsaved.Add(e); } }
    public void BadNestedMine() { foreach (var e in NestedMine().Events) { unsaved.Add(e); } }
    public void BadNestedLent(int k) { foreach (var e in NestedLent(k).Events) { if (World.Lent != null) { World.Lent.Add(e); } } }
    public void OkBuilt(int k) { foreach (var e in Built(k)) { Apply(e); unsaved.Add(e); } }
    public void OkTaken() { var es = Taken(); foreach (var e in es) { Apply(e); unsaved.Add(e); } }
    public void OkBatch(int k) { var b = Batched(k); foreach (var e in b.Events) { Apply(e); unsaved.Add(e); } }
    public void BadHere(int k) { var l = new List<Ev> { new Moved(k) }; IReadOnlyList<Ev> v = l; foreach (var e in v) { l.Add(e); } }
    public void BadOpen(int k) { var l = Open(k); IReadOnlyList<Ev> v = l; foreach (var e in v) { l.Add(e); } }
    public void BadLends(int k) { var v = Lends(k); foreach (var e in v) { if (World.Lent != null) { World.Lent.Add(e); } } }
    public void BadStores(int k) { var v = Stores(k); foreach (var e in v) { log.Add(e); } }
    public void BadEither(int k) { var v = Either(k); foreach (var e in v) { unsaved.Add(e); } }
    public void BadGiven() { var v = Given(unsaved); foreach (var e in v) { unsaved.Add(e); } }
}" + more);
            var loops = r.Methods.Where(m => m.Name.StartsWith("Doc.Ok") || m.Name.StartsWith("Doc.Bad")).ToList();
            Assert.Equal(13, loops.Count);
            var wrong = loops.Where(m => string.Join(" ", r.Errors(m.Name).Distinct()) != (m.Name.StartsWith("Doc.Bad") || cast ? "CSV1001" : "")).Select(m => m.Name + ": " + r.Explain(m.Name)).ToList();
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        }

        /// <summary>
        /// What a constructor makes is another's once it, or the object, gets out in any way; a private method's callers are
        /// all of them, wherever they are; what a sequence is given or else is checked.
        /// </summary>
        [Fact]
        public void AListThatGetsOut_MayBeTheOneEnumerated()
        {
            var r = Harness.Verify(@"using System; using System.Collections.Generic; using System.Linq; using CsVerify;
public abstract record Ev; public sealed record Moved(int N) : Ev; public sealed record Batch(IReadOnlyList<Ev> Events);
public sealed class Wrap { public readonly List<Ev> L; public Wrap(List<Ev> l) { L = l; } }
public static class W { public static object? O; public static Action? Act; public static Wrap? Wr; public static void Keep(object o) { O = o; } }
public sealed class G1 { private readonly List<Ev> h; public IReadOnlyList<Ev> H => h; public G1(IEnumerable<Ev> g) { h = new List<Ev>(); W.Wr = new Wrap(h);
 foreach (var e in g) { h.Add(e); } } }
public sealed class G2 { private readonly List<Ev> h; public IReadOnlyList<Ev> H => h; public G2(IEnumerable<Ev> g) { h = new List<Ev>(); W.Act = () => h.Clear();
 foreach (var e in g) { h.Add(e); } } }
public sealed class G3 { private readonly List<Ev> h; public IReadOnlyList<Ev> H { get { W.O = this; return h; } } public G3(IEnumerable<Ev> g) { h = new List<Ev>(); int k = H.Count;
 foreach (var e in g) { h.Add(e); } } }
public class Base { public Base() { W.O = this; } }
public sealed class G4 : Base { private readonly List<Ev> h; public IReadOnlyList<Ev> H => h; public G4(IEnumerable<Ev> g) { h = new List<Ev>();
 foreach (var e in g) { h.Add(e); } } }
public sealed class G5 { private readonly List<Ev> h; public IReadOnlyList<Ev> H => h; private G5(int k) { h = new List<Ev>(); W.O = this; } public G5(IEnumerable<Ev> g) : this(1) {
 foreach (var e in g) { h.Add(e); } } }
public class G6 { protected readonly List<Ev> h; public IReadOnlyList<Ev> H => h; protected virtual void Hook() { } public G6(IEnumerable<Ev> g) { h = new List<Ev>(); Hook();
 foreach (var e in g) { h.Add(e); } } }
public sealed class G7 { private readonly List<Ev> h; public IReadOnlyList<Ev> H => h; public G7(IEnumerable<Ev> g, G7 o) { h = new List<Ev>();
 foreach (var e in g) { o.h.Add(e); } } }
public static class X { public static void Reg(this G8 g) { W.O = g; } }
public sealed class G8 { private readonly List<Ev> h; public IReadOnlyList<Ev> H => h; public G8(IEnumerable<Ev> g) { h = new List<Ev>(); this.Reg();
 foreach (var e in g) { h.Add(e); } } }
public sealed class P1 { private readonly List<Ev> u = new(); public IReadOnlyList<Ev> U => u; private static readonly Ev[] none = new Ev[0];
 public sealed class Inner { public void Go(P1 p) { p.Loop(p.U); } }
 public void A1() { Loop(none); }
 private void Loop(IReadOnlyList<Ev> es) { foreach (var e in es) { u.Add(e); } }
 public void A2() { Action a = () => Loop2(u); a(); Loop2(none); }
 private void Loop2(IReadOnlyList<Ev> es) { foreach (var e in es) { u.Add(e); } }
 public void A3() { Loop3(b: 1, es: u); Loop3(none, 2); }
 private void Loop3(IReadOnlyList<Ev> es, int b) { foreach (var e in es) { u.Add(e); } }
 public void A4() { Loop4(); Loop4(u); }
 private void Loop4(params IReadOnlyList<Ev>[] ess) { Spec.Requires(ess.Length > 0 && ess[0] != null); foreach (var e in ess[0]) { u.Add(e); } }
 public void OrAny(IEnumerable<Ev>? g) { foreach (var e in g ?? u) { u.Add(e); } }
 public void OrAny2(IEnumerable<Ev>? g) { g = g ?? u; foreach (var e in g ?? Enumerable.Empty<Ev>()) { u.Add(e); } }
 public void OrAny3(IEnumerable<Ev>? g) { var h = g; foreach (var e in h ?? Enumerable.Empty<Ev>()) { h = null; u.Add(e); } }
}");
            var loops = Enumerable.Range(1, 8).Select(k => "G" + k + "..ctor").Concat(new[] { "Loop", "Loop2", "Loop3", "Loop4", "OrAny", "OrAny2", "OrAny3" }.Select(n => "P1." + n)).ToList();
            Assert.Equal(new string[0], loops.Where(n => !r.Methods.Any(m => m.Name == n && m.Diagnostics.Any(d => d.IsError && d.Id == "CSV1001"))).ToArray());
        }

        /// <summary>A loop over a list given or else another goes on after it: nothing false is assumed of either.</summary>
        [Fact]
        public void AfterALoopOverAListGivenOrElseAnother_NothingFollows()
        {
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public sealed class A
{
    private int n;
    private static IEnumerable<int> Built(int k) { var l = new List<int> { k }; return l; }
    public void OrBuilt(IEnumerable<int>? g) { Spec.Requires(g == null); foreach (var e in g ?? Built(1)) { n = 1; } Spec.Assert(false); }
    public void OrEmpty(IEnumerable<int>? g) { Spec.Requires(g == null); foreach (var e in g ?? Enumerable.Empty<int>()) { n = 1; } Spec.Assert(false); }
    public void OrEmptyQuery(IEnumerable<int>? g) { Spec.Requires(g == null); foreach (var e in (g ?? Enumerable.Empty<int>()).Where(x => true)) { n = 1; } Spec.Assert(false); }
}");
            foreach (var name in new[] { "A.OrBuilt", "A.OrEmpty", "A.OrEmptyQuery" })
            {
                Assert.Equal(new[] { "CSV1004" }, r.Errors(name).Distinct().ToArray());
            }
        }

        /// <summary>A lambda's local is followed as a method's is: to all it is given, by a lambda within it too.</summary>
        [Fact]
        public void ALambdasLocal_IsFollowed()
        {
            var r = Harness.Verify(@"using System; using System.Collections.Generic;
public sealed class Doc
{
    private readonly List<int> unsaved = new(); public IReadOnlyList<int> Unsaved => unsaved;
    private static IReadOnlyList<int> Built(int k) { var l = new List<int> { k }; return l; }
    public Action OkBuilt(int k) { return () => { var v = Built(k); foreach (var e in v) { unsaved.Add(e); } }; }
    public Action BadEither(int k) { return () => { var v = Built(k); if (k > 3) { v = unsaved; } foreach (var e in v) { unsaved.Add(e); } }; }
    public Action BadWithin(int k) { return () => { var v = Built(k); Action other = () => { v = unsaved; }; other(); foreach (var e in v) { unsaved.Add(e); } }; }
    public Action BadCaptured(int k) { var v = Built(k); Action a = () => { foreach (var e in v) { unsaved.Add(e); } }; v = unsaved; return a; }
}");
            string[] Of(string name) => r.Methods.Where(m => m.Name.StartsWith("Doc." + name)).SelectMany(m => m.Diagnostics).Where(d => d.IsError).Select(d => d.Id).Distinct().ToArray();
            Assert.Empty(Of("OkBuilt"));
            Assert.Equal(new string[0], new[] { "BadEither", "BadWithin", "BadCaptured" }.Where(n => Of(n).Length == 0).ToArray());
        }

        /// <summary>A list is kept in its class only if nothing gives it away: each of these does, so a sequence from elsewhere may be it.</summary>
        [Theory]
        [InlineData("public IEnumerable<int> Out() => kept;")]
        [InlineData("public IEnumerable<int> Out() => kept.Where(x => x > 0);")]
        [InlineData("public IReadOnlyList<int> Out() => kept.AsReadOnly();")]
        [InlineData("public IEnumerable<int> Out() { foreach (var x in kept) { yield return x; } }")]
        [InlineData("public static IEnumerable<int>? Last; public void Out() { Last = kept; }")]
        [InlineData("public void Out(List<int> l) { kept = l; }")]
        [InlineData("public void Out(List<IEnumerable<int>> l) { l.Add(kept); }")]
        [InlineData("public List<IEnumerable<int>> Out() => Enumerable.Repeat<IEnumerable<int>>(kept, 1).ToList();")]
        [InlineData("public List<IEnumerable<int>> Out() { var k = kept; return new List<IEnumerable<int>> { k }; }")]
        [InlineData("public IEnumerable<int> Out(List<int> xs) => xs.SelectMany(x => kept);")]
        [InlineData("public object Out() { var k = kept; return k; }")]
        public void AListGivenAway_MayBeAnySequence(string gives)
        {
            var r = Harness.Verify("using System.Collections.Generic; using System.Linq;\npublic sealed class Bag { private List<int> kept = new List<int>(); " + gives +
                " public void Take(IEnumerable<int> given) { foreach (var x in given) { kept.Add(x); } } }");
            Assert.Contains("CSV1001", r.Errors("Take"));
        }

        private const string Shelf = @"using System; using System.Collections.Generic; using System.Linq;
public sealed class Item { public int Units; }
public abstract record Ev;
public sealed record Added(IReadOnlyList<Item> Items) : Ev;
public sealed record Queued(IEnumerable<Item> Items) : Ev;
public sealed class Shelf
{
    private readonly List<Item> items = new();
    public IReadOnlyList<Item> Items => items;
    internal void Apply(Ev ev)
    {
        Spec.Requires(ev != null && (!(ev is Added g) || g.Items is List<Item> && g.Items != items));
        switch (ev) { case Added e: foreach (var i in e.Items) { items.Add(i); } break; }
    }
    MEMBER
}";

        /// <summary>A list another object holds, shown to be a List and not this object's own: the loop that adds to its own doesn't change it.</summary>
        [Theory]
        [InlineData("private Ev Decide(IReadOnlyList<Item> told) { Spec.Requires(told != null); Spec.Ensures<Ev>(r => r != null && (!(r is Added g) || g.Items is List<Item> && g.Items != items)); return new Added(told.Where(i => i.Units > 0).ToList()); } public void M(IReadOnlyList<Item> told) { Spec.Requires(told != null); Apply(Decide(told)); }", true)]
        [InlineData("internal void M(Queued e) { Spec.Requires(e != null && e.Items is List<Item> && e.Items != items); foreach (var i in e.Items) { items.Add(i); } }", true)]
        [InlineData("internal void M(IReadOnlyList<Item> a) { Spec.Requires(a is Item[]); foreach (var i in a) { if (i != null) { items.Add(i); } } }", true)]
        [InlineData("public void M() { Apply(new Added(items)); }", false)]
        [InlineData("public void M() { Apply(new Added(items.AsReadOnly())); }", false)]
        [InlineData("public void M(IReadOnlyList<Item> given) { Spec.Requires(given != null); Apply(new Added(given)); }", false)]
        [InlineData("internal void M(Added e) { Spec.Requires(e != null && e.Items != null && e.Items != items); foreach (var i in e.Items) { items.Add(i); } }", false)]
        [InlineData("internal void M(Added e) { Spec.Requires(e != null && e.Items is List<Item>); foreach (var i in e.Items) { items.Add(i); } }", false)]
        [InlineData("internal void M(Added e) { Spec.Requires(e != null && e.Items is List<Item> && e.Items != items); foreach (var i in e.Items.Concat(Items)) { items.Add(i); } }", false)]
        [InlineData("internal void M(IReadOnlyList<Item> a, IReadOnlyList<Item> b) { Spec.Requires(a is List<Item> && a != items && b != null); foreach (var i in a.Concat(b)) { items.Add(i); } }", false)]
        public void AListShownApart_IsNotChanged(string member, bool verified)
        {
            var r = Harness.Verify(Shelf.Replace("MEMBER", member));
            Assert.True(r.Errors("Shelf.Apply").Length == 0, r.Explain("Shelf.Apply"));
            Assert.True(verified == (r.Errors("Shelf.M").Length == 0), r.Explain("Shelf.M"));
            if (!verified)
            {
                Assert.Contains("CSV1001", r.Errors("Shelf.M"));
            }
        }

        /// <summary>A test for a collection, an array, an interface of the library's or a delegate may fail: it is no test for null.</summary>
        [Theory]
        [InlineData("IReadOnlyList<int> a", "if (a is List<int> l) { return 1; } return z[5];")]
        [InlineData("IEnumerable<int> a", "if (a is List<int>) { return 1; } return z[5];")]
        [InlineData("IEnumerable<int> a", "if (a is not List<int> l) { return z[5]; } return 1;")]
        [InlineData("IReadOnlyList<int> a", "if (a is int[] l) { return 1; } return z[5];")]
        [InlineData("IReadOnlyList<int> a", "switch (a) { case List<int> l: return 1; default: return z[5]; }")]
        [InlineData("IReadOnlyList<int> a", "return a switch { List<int> l => 1, _ => z[5] };")]
        [InlineData("IReadOnlyList<int> a", "return a switch { List<int> => 1, _ => z[5] };")]
        [InlineData("IEnumerable<int> a", "if (a is ICollection<int> l) { return 1; } return z[5];")]
        [InlineData("IEnumerable<int> a", "if (a is IReadOnlyList<int> l) { return 1; } return z[5];")]
        [InlineData("object a", "if (a is List<int> l) { return 1; } return z[5];")]
        [InlineData("object a", "if (a is Action f) { return 1; } return z[5];")]
        public void ATestForACollection_MayFail(string given, string body)
        {
            var r = Harness.Verify("using System; using System.Collections.Generic; public static class T { public static int M(" + given + ", int[] z) { Spec.Requires(a != null && z != null); " + body + " } }");
            Assert.Equal(new[] { "CSV1003" }, r.Errors("T.M"));
        }

        [Fact]
        public void ATestForACollection_SaysNothingFalse()
        {
            const string source = @"using System; using System.Collections.Generic;
public sealed record Box(List<int> L);
public static class T
{
    public static void Both(object a) { if (a is List<int> && a is IReadOnlyList<int>) { Spec.Assert(false); } }
    public static void Made() { var l = new List<int>(); object o = l; IReadOnlyList<int> r = l; if (o is List<int> && r is List<int>) { Spec.Assert(false); } }
    public static void Held(Box b) { Spec.Requires(b != null); var l = b.L; Spec.Assert(false); }
    public static void Later(Box b) { Spec.Requires(b != null); var l = b.L; var m = new List<int>(); Spec.Assert(l != m); }
    public static int Count(IReadOnlyList<int> a) { Spec.Requires(a != null); if (a is List<int> l) { Spec.Assert(l.Count == a.Count); } return 0; }
}";
            var r = Harness.Verify(source);
            foreach (var wrong in new[] { "T.Both", "T.Made", "T.Held" })
            {
                Assert.Equal(new[] { "CSV1004" }, r.Errors(wrong));
            }
            Assert.True(r.Errors("T.Later").Length == 0, r.Explain("T.Later"));
            Assert.True(r.Errors("T.Count").Length == 0, r.Explain("T.Count"));
        }

        /// <summary>A sequence that is an array wherever it was made keeps its elements while the loop changes lists; one that may be a list is not taken for one.</summary>
        [Fact]
        public void ASequenceMadeAsAnArray_IsOne()
        {
            const string source = @"using System; using System.Collections.Generic;
public sealed record Plan(IReadOnlyList<string> Steps) { public IReadOnlyList<string> Extra { get; init; } = Array.Empty<string>(); }
public sealed class Log
{
    private readonly List<string> lines = new();
    public IReadOnlyList<string> Lines => lines;
    private static Plan Made(params string[] steps) { Spec.Ensures<Plan>(r => r.Steps == steps); return new Plan(steps); }
    private static IReadOnlyList<string> Either(bool b) { if (b) { return new List<string> { ""a"" }; } return new string[1]; }
    private static void Set(out IReadOnlyList<string> x) { x = new List<string> { ""a"" }; }
    public void Ok(string a) { var p = Made(a); foreach (var s in p.Steps) { Spec.Invariant(p.Steps.Count == 1 && p.Steps[0] == a); lines.Add(s); } }
    public void BadEither(bool b) { var x = Either(b); foreach (var s in x) { Spec.Assert(x is string[]); } }
    public void BadOut() { Set(out var x); foreach (var s in x) { Spec.Assert(x is string[]); } }
    public void BadWith() { var p = Made() with { Extra = new List<string> { ""a"" } }; var x = p.Extra; foreach (var s in x) { Spec.Assert(x is string[]); } }
    public void BadLater() { IReadOnlyList<string> x = new string[1]; for (int k = 0; k < 2; k++) { foreach (var s in x) { Spec.Assert(x is string[]); } x = new List<string> { ""a"" }; } }
    public void BadGiven(Plan p) { Spec.Requires(p != null && p.Extra != null); var x = p.Extra; foreach (var s in x) { Spec.Assert(x is string[]); } }
}";
            var r = Harness.Verify(source);
            Assert.True(r.Errors("Log.Ok").Length == 0, r.Explain("Log.Ok"));
            foreach (var wrong in new[] { "Log.BadEither", "Log.BadOut", "Log.BadWith", "Log.BadLater", "Log.BadGiven" })
            {
                Assert.Contains("CSV1004", r.Errors(wrong));
            }
        }

        private static void Verdicts(string source)
        {
            var r = Harness.Verify(source);
            var names = r.Methods.Select(m => m.Name).Where(n => n.Contains(".Ok") || n.Contains(".Bad")).Where(n => !n.Contains("<")).Distinct().ToList();
            Assert.NotEmpty(names);
            var wrong = names.Where(n => n.Contains(".Ok") != (r.Errors(n).Length == 0)).Select(n => n + ": " + r.Explain(n)).ToList();
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        }

        /// <summary>A list or an array runs no code as it is enumerated, and neither does Enumerable.Empty; any other sequence may.</summary>
        [Fact]
        public void AListShownToBeOne_RunsNoCode() => Verdicts(@"using System; using System.Collections.Generic; using System.Linq;
public sealed class S { public static int Z; public int F; static IEnumerable<int> It() { yield return 1; Z = 5; yield return 2; }
  void Ok1(IEnumerable<int> a) { Spec.Requires(a is List<int> or int[]); F = 1; foreach (var x in a) { Spec.Invariant(F == 1); } Spec.Assert(F == 1); }
  void Ok2(IEnumerable<int> a) { Spec.Requires(a is null or List<int>); F = 1; foreach (var x in a ?? Enumerable.Empty<int>()) { Spec.Invariant(F == 1); } Spec.Assert(F == 1); }
  void Bad1(IEnumerable<int> a) { Spec.Requires(a != null); F = 1; foreach (var x in a) { Spec.Invariant(F == 1); } Spec.Assert(F == 1); }
  void Bad2(IEnumerable<int> a, IEnumerable<int> b) { Spec.Requires(a is List<int> && b != null); F = 1; foreach (var x in a) { foreach (var y in b) { } Spec.Assert(F == 1); } }
  void Bad3(IEnumerable<int> a, bool c) { Spec.Requires(a != null && (!c || a is List<int>)); F = 1; foreach (var x in a) { Spec.Assert(F == 1); } }
  void Bad4(IEnumerable<int> a) { F = 1; foreach (var x in a ?? Enumerable.Empty<int>()) { Spec.Assert(F == 1); } }
  void Bad5(IEnumerable<int> a) { Spec.Requires(a is List<int>); foreach (var x in a) { Spec.Assert(false); } }
  static void Bad6() { Z = 1; foreach (var x in It()) { Spec.Assert(Z == 1); } }
}");

        /// <summary>A loop that hands each element to a method: its frame names the element, which is no list, so the list enumerated is as it was.</summary>
        [Fact]
        public void AnElementInAFrame_IsNoList() => Verdicts(@"using System; using System.Collections.Generic; using System.Linq;
public sealed class Part { public Box In; }
public sealed class Box { private readonly List<Part> parts; public Box() { Spec.Ensures(Spec.Fresh(Parts)); parts = new List<Part>(); } public IReadOnlyList<Part> Parts => parts;
  internal void Put(Part p) { Spec.Requires(p != null); Spec.Modifies(ObjSet.Of(this).Add(p).Add(Parts)); p.In = this; parts.Add(p); } }
public sealed class Desk { public Box B { get; private set; }
  private void OkFill(IEnumerable<Part> a) { Spec.Requires(a is null or List<Part> or Part[]); Spec.Requires(B == null || a != B.Parts);
    foreach (var p in a ?? Enumerable.Empty<Part>()) { Spec.Invariant(B == null || a != B.Parts); if (p != null) { B ??= new Box(); B.Put(p); } } }
  private void BadOwn(IEnumerable<Part> a) { Spec.Requires(a is null or List<Part> or Part[]);
    foreach (var p in a ?? Enumerable.Empty<Part>()) { if (p != null) { B ??= new Box(); B.Put(p); } } }
}");

        /// <summary>Sort and RemoveAll given code that writes nothing change the list alone; given code that may write, what it may.</summary>
        [Fact]
        public void SortingByCodeThatWritesNothing_ChangesTheListAlone() => Verdicts(@"using System; using System.Collections.Generic; using System.Text;
public struct K : IComparable<K> { public int V; public int CompareTo(K o) { T.Hits = 7; return 0; } }
public class H { public int V; public K? K; public DateTime At; public virtual int Vr(H o) => 0; }
public sealed class HH : H { public override int Vr(H o) { Spec.Modifies(ObjSet.Of(this)); V = 7; return 0; } }
public static class T { public static int Hits; static int Z; static readonly List<int> L = new List<int>(); static readonly StringBuilder B = new StringBuilder(); static H Last;
  static int Cmp(H a, H b) { if (a == null || b == null) { return 0; } var at = a.At.CompareTo(b.At); return at != 0 ? at : a.V.CompareTo(b.V); }
  static int Deep(H x) { if (x != null) { x.V = 1; } return 1; } static int Via(H x, H y) { int k = Deep(x); return k; }
  static int Lst(H x, H y) { L.Add(1); return 0; } static int Bld(H x, H y) { B.Append('c'); return 0; } static int Mk(H x, H y) { Last = new H(); return 0; }
  static int Get { get { Z = 5; return 1; } } static int Prop(H x, H y) { return Get; } static int Virt(H x, H y) { return x == null ? 0 : x.Vr(y); }
  static int Thr(H x, H y) { if (x == y) { throw new InvalidOperationException(); } return 0; }
  static void OkSort(List<H> v, H o) { Spec.Requires(v != null && o != null); o.V = 1; int n = v.Count; v.Sort(Cmp); Spec.Assert(o.V == 1 && v.Count == n); }
  static void OkRemove(List<H> v, H o) { Spec.Requires(v != null && o != null); o.V = 1; int n = v.Count; v.RemoveAll(x => x == null); Spec.Assert(o.V == 1 && v.Count <= n); }
  static void OkArray(H[] v, H o) { Spec.Requires(v != null && o != null); o.V = 1; Array.Sort(v, Cmp); Spec.Assert(o.V == 1); }
  static void OkOther(List<H> v, List<H> w) { Spec.Requires(v != null && w != null && v != w && w.Count == 2); var a = w[0]; v.Sort((x, y) => 0); Spec.Assert(w[0] == a); }
  static void BadOrder(List<H> v) { Spec.Requires(v != null && v.Count == 2); var a = v[0]; v.Sort(Cmp); Spec.Assert(v[0] == a); }
  static void BadCount(List<H> v) { Spec.Requires(v != null && v.Count == 2); v.RemoveAll(x => x == null); Spec.Assert(v.Count == 2); }
  static void BadLoop(List<H> v) { Spec.Requires(v != null); foreach (var x in v) { v.Sort(Cmp); } }
  static void BadFrame(List<H> v) { Spec.Requires(v != null); Spec.Modifies(ObjSet.Empty); v.Sort(Cmp); }
  static void BadVia(List<H> v, H o) { Spec.Requires(v != null && o != null); o.V = 2; v.Sort(Via); Spec.Assert(o.V == 2); }
  static void BadLst(List<H> v) { Spec.Requires(v != null && L.Count == 0); v.Sort(Lst); Spec.Assert(L.Count == 0); }
  static void BadBld(List<H> v) { Spec.Requires(v != null && B.Length == 0); v.Sort(Bld); Spec.Assert(B.Length == 0); }
  static void BadMk(List<H> v) { Spec.Requires(v != null); Last = null; v.Sort(Mk); Spec.Assert(Last == null); }
  static void BadProp(List<H> v) { Spec.Requires(v != null); Z = 1; v.Sort(Prop); Spec.Assert(Z == 1); }
  static void BadVirt(List<H> v, H o) { Spec.Requires(v != null && o != null); o.V = 1; v.Sort(Virt); Spec.Assert(o.V == 1); }
  static void BadThrow(List<H> v) { Spec.Requires(v != null); int k = 0; try { v.Sort(Thr); k = 1; } catch (InvalidOperationException) { } Spec.Assert(k == 1); }
  static void BadGiven(List<H> v, Comparison<H> c, H o) { Spec.Requires(v != null && o != null && Spec.Total(c)); o.V = 1; v.Sort(c); Spec.Assert(o.V == 1); }
  static int Nul(H x, H y) { if (x == null || y == null) { return 0; } return Nullable.Compare(x.K, y.K); }
  static void BadStruct(List<H> v) { Spec.Requires(v != null); T.Hits = 1; v.Sort(Nul); Spec.Assert(T.Hits == 1); }
  static void BadCaptured(List<H> v) { Spec.Requires(v != null); var n = 0; v.Sort((a, b) => { n = 1; return 0; }); Spec.Assert(n == 0); }
}");

        /// <summary>A record's invariant holds of the element a loop is at; one that says its list is an array lets a loop over it await.</summary>
        [Fact]
        public void ALoopsElement_IsValid() => Verdicts(@"#nullable enable
using System; using System.Linq; using System.Threading.Tasks; using System.Collections.Generic; using CsVerify;
public abstract record Ev; public sealed record Num(int N) : Ev { [Invariant, Pure] private bool Pos() => N > 0; }
public sealed record Run(int Day, IReadOnlyList<int> Ids) : Ev { [Invariant, Pure] private bool Fixed() => Ids is int[]; }
public static class T {
  private static async Task OkMark(IReadOnlyList<int> ids) { Spec.Requires(ids is int[]); foreach (var i in ids) { await Task.Delay(1); } }
  static Run OkMake(List<int> v) => new Run(1, v.Where(x => x > 2).ToArray());
  static async Task OkOf(IReadOnlyList<Ev> e) { Spec.Requires(e is Ev[]); foreach (var r in e.OfType<Run>()) { await OkMark(r.Ids); } }
  static async Task OkCase(IReadOnlyList<Ev> e) { Spec.Requires(e is Ev[]); foreach (var x in e) { switch (x) { case Run r: await OkMark(r.Ids); break; } } }
  static void OkList(List<Num> e) { foreach (var x in e) { Spec.Assert(x.N > 0); } }
  static void OkWhere(List<Num> e) { foreach (var x in e.Where(y => y.N < 9)) { Spec.Assert(x.N > 0); } }
  static async Task BadMark(IReadOnlyList<int> ids) { foreach (var i in ids) { await Task.Delay(1); } }
  static async Task BadList(IReadOnlyList<int> ids) { Spec.Requires(ids is List<int>); foreach (var i in ids) { await Task.Delay(1); } }
  static Run BadMake(List<int> v) => new Run(1, v.Where(x => x > 2).ToList());
  static async Task BadCall(List<int> v) { await OkMark(v); }
  static void BadNull(Num?[] e) { foreach (var x in e) { Spec.Assert(x!.N > 0); } }
  static void BadMore(List<Num> e) { foreach (var x in e) { Spec.Assert(x.N > 1); } }
  static void BadBase(List<Ev> e) { foreach (var x in e) { Spec.Assert(false); } }
}");
    }
}
