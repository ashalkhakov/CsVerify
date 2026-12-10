using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>Mutable fields of source classes: maps from object to value, with an inferred frame per field.</summary>
    public class HeapTests
    {
        private const string Classes = @"
public sealed class Counter
{
    public int Count;
    public int Step { get; set; } = 1;
    public Counter(int start) { Spec.Requires(start >= 0); Spec.Ensures(Count == start && Step == 1); Count = start; }
    public void Tick() { Spec.Ensures(Count == Spec.Old(Count) + Step && Step == Spec.Old(Step)); Count = checked(Count + Step); }
}
public sealed class Other { public int X; public void Bump() { X++; } }
";

        private static string[] Errors(string method, string body) =>
            Harness.Verify(Classes + "public static class C { " + body + " }").Errors(method);

        [Fact]
        public void Constructors_AndMethods_UpdateFields()
        {
            var r = Harness.Verify(Classes);
            Assert.Empty(r.Errors("Counter..ctor"));
            Assert.Empty(r.Errors("Tick"));
            Assert.Empty(Errors("M", "static int M() { Spec.Ensures((int r) => r == 7); var c = new Counter(5); c.Tick(); c.Tick(); return c.Count; }"));
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "static Counter M() => new Counter(-1);"));
        }

        [Fact]
        public void LibraryCalls_ChangeFieldsOnlyThroughUserCode()
        {
            // a dictionary holding Counters can run none of their code: their fields stay as they were
            const string dict = "System.Collections.Generic.Dictionary<string, Counter>";
            Assert.Empty(Errors("M", "static void M(" + dict + " d, Counter c) { int old = c.Count; d[\"k\"] = c; d.Remove(\"j\"); Spec.Assert(c.Count == old); }"));
            // a key whose Equals is user code that writes: anything may have changed
            Assert.Equal(new[] { "CSV1004" }, Harness.Verify(Classes +
                "public sealed class Key { public static bool Asked; public override bool Equals(object o) { Asked = true; return false; } public override int GetHashCode() => 0; } " +
                "public static class C { static void M(System.Collections.Generic.Dictionary<Key, int> d, Key k, Counter c) { int old = c.Count; d[k] = 1; Spec.Assert(c.Count == old); } }").Errors("M"));
            // one whose Equals and GetHashCode write nothing: nothing has
            Assert.Empty(Harness.Verify(Classes +
                "public sealed class Key { public override bool Equals(object o) { return false; } public override int GetHashCode() => 0; } " +
                "public static class C { static void M(System.Collections.Generic.Dictionary<Key, int> d, Key k, Counter c) { int old = c.Count; d[k] = 1; Spec.Assert(c.Count == old); } }").Errors("M"));
            // a delegate may do anything
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(System.Action a, Counter c) { Spec.Requires(Spec.Total(a)); int old = c.Count; a(); Spec.Assert(c.Count == old); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(System.Action a, int[] x) { Spec.Requires(Spec.Total(a)); Spec.Requires(x.Length > 0); int old = x[0]; a(); Spec.Assert(x[0] == old); }"));
        }

        [Fact]
        public void NewArrays_AreInNoField()
        {
            const string box = "public sealed class Box { public int[] A = new int[0]; } ";
            Assert.Empty(Harness.Verify(box + "public static class C { static void M(Box b) { var n = new int[1]; Spec.Assert(n != b.A); } }").Errors("M"));
            Assert.Empty(Harness.Verify(box + "public static class C { static void M(Box b) { b.A = new int[1]; var n = new int[1]; Spec.Assert(n != b.A); } }").Errors("M"));
        }

        [Fact]
        public void LibraryCalls_DoNotWriteStrings()
        {
            // Debug.Assert takes the condition's text (a string): it writes no array
            Assert.Empty(Errors("M", "static void M(int[] a) { Spec.Requires(a.Length > 0); a[0] = 1; System.Diagnostics.Debug.Assert(a.Length > 0); Spec.Assert(a[0] == 1); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(int[] a) { Spec.Requires(a.Length > 0); a[0] = 1; System.Array.Clear(a); Spec.Assert(a[0] == 1); }"));
        }

        [Fact]
        public void DataValues_ChangeNoState()
        {
            // building a data value (a record of a closed hierarchy) writes no field
            const string data = "public abstract record W { private W() { } public sealed record Nil() : W; public sealed record Cons(int H, W T) : W; } ";
            Assert.Empty(Harness.Verify(Classes + data + "public static class C { static W Make() => new W.Cons(1, new W.Nil()); " +
                "static void M(Counter c) { int old = c.Count; var w = Make(); Spec.Assert(c.Count == old); } }").Errors("M"));
        }

        [Fact]
        public void ReadingAnElement_IsNoWrite()
        {
            // !a[i], -a[i] and a[i]! read the element: a callee doing so writes no array
            const string callees = "static bool Not(bool[] b) => b.Length > 0 && !b[0]; static int Neg(int[] b) => b.Length > 0 ? -b[0] : 0; ";
            Assert.Empty(Errors("M", callees + "static void M(int[] a, bool[] b, int[] c) { Spec.Requires(a.Length > 0); a[0] = 1; Not(b); Neg(c); Spec.Assert(a[0] == 1); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void Inc(int[] b) { if (b.Length > 0) b[0]++; } " +
                "static void M(int[] a, int[] c) { Spec.Requires(a.Length > 0); a[0] = 1; Inc(c); Spec.Assert(a[0] == 1); }"));
        }

        [Fact]
        public void Aliasing_IsTracked()
        {
            Assert.Empty(Errors("M", "static void M(Counter a, Counter b) { Spec.Requires(a != b); int old = b.Count; a.Count = 10; Spec.Assert(b.Count == old); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(Counter a, Counter b) { int old = b.Count; a.Count = 10; Spec.Assert(b.Count == old); }"));
            Assert.Empty(Errors("M", "static void M(Counter a) { int old = a.Count; var b = new Counter(0); b.Count = 3; Spec.Assert(a.Count == old && b.Count == 3); }"));
        }

        [Fact]
        public void Calls_ChangeOnlyTheFieldsTheyWrite()
        {
            Assert.Empty(Errors("M", "static void M(Counter a, Other o) { int old = a.Count; o.Bump(); Spec.Assert(a.Count == old); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(Counter a, Counter b) { int old = a.Count; b.Tick(); Spec.Assert(a.Count == old); }"));
            Assert.Empty(Errors("M", "static void M(Counter a, Counter b) { int old = a.Step; b.Tick(); Spec.Assert(a.Step == old); }"));
        }

        [Fact]
        public void Loops_ForgetOnlyTheFieldsTheyWrite() =>
            Assert.Empty(Errors("M", @"static int M(Counter c, int n) {
                Spec.Requires(n >= 0 && c.Step == 1);
                int s = c.Count;
                for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i && i <= n && c.Count == s + i); c.Tick(); }
                Spec.Assert(c.Step == 1);
                return c.Count; }"));

        [Fact]
        public void ALoop_WritingObjectsItMade_KeepsThoseThatWereThere()
        {
            // (a store through a variable the loop assigns: where the variable holds, whatever the path, an object
            // made since the loop was entered, the store writes none that was there then; Dafny's fresh)
            var r = Harness.Verify(@"
using System.Collections.Generic;
public sealed class Node { public int Size; public Node Next; public void Grow() { Spec.Modifies(ObjSet.Of(this)); Size = Size < 100 ? Size + 1 : Size; } }
public static class T
{
    public static void Made(Node old, int n)
    {
        Spec.Requires(old.Size == 7 && n >= 0);
        for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i); var made = new Node(); made.Size = i; var same = made; same.Size = i; made.Grow(); }
        Spec.Assert(old.Size == 7);
    }
    public static void EitherBranch(Node old, int n)
    {
        Spec.Requires(old.Size == 7 && n >= 0);
        for (int i = 0; i < n; i++)
        {
            Spec.Invariant(0 <= i);
            Node x;
            if (i % 2 == 0) { x = new Node(); } else { x = new Node(); x.Next = old; }
            x.Size = i;
        }
        Spec.Assert(old.Size == 7);
    }
    public static void Arrays(int[] old, int n)
    {
        Spec.Requires(old.Length == 1 && old[0] == 7 && n >= 0);
        for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i); var made = new int[2]; made[0] = i; }
        Spec.Assert(old[0] == 7);
    }
    public static void Collections(List<int> old, Dictionary<int, int> map, int n)
    {
        Spec.Requires(old.Count == 1 && old[0] == 7 && map.Count == 0 && n >= 0);
        for (int i = 0; i < n; i++)
        {
            Spec.Invariant(0 <= i);
            var list = new List<int>(); list.Add(i);
            var made = new Dictionary<int, int>(); made[i] = i;
        }
        Spec.Assert(old.Count == 1 && old[0] == 7 && map.Count == 0);
    }
    // (made in the outer loop, written in the inner: there when the inner was entered, where it is its own frame)
    public static void Nested(Node old, int n)
    {
        Spec.Requires(old.Size == 7 && n >= 0);
        for (int i = 0; i < n; i++)
        {
            Spec.Invariant(0 <= i);
            var made = new Node();
            for (int j = 0; j < 3; j++) { Spec.Invariant(0 <= j); made.Size = j; }
        }
        Spec.Assert(old.Size == 7);
    }
    // (the variable holds the old object at the first store)
    public static void First(Node old, int n)
    {
        Spec.Requires(old.Size == 7 && n >= 0);
        var cur = old;
        for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i && cur != null); cur.Size = i; cur = new Node(); }
        Spec.Assert(old.Size == 7);
    }
    public static void OnOnePath(Node old, int n)
    {
        Spec.Requires(old.Size == 7 && n >= 0);
        for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i); var x = i % 2 == 0 ? new Node() : old; x.Size = i; }
        Spec.Assert(old.Size == 7);
    }
    public static void Through(Node old, int n)
    {
        Spec.Requires(old.Size == 7 && n >= 0);
        for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i); var x = new Node(); x.Next = old; x.Next.Size = i; }
        Spec.Assert(old.Size == 7);
    }
    public static void OldList(List<int> old, int n)
    {
        Spec.Requires(old.Count == 1 && n >= 0);
        for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i); var x = i == 0 ? old : new List<int>(); x.Add(i); }
        Spec.Assert(old.Count == 1);
    }
}");
            foreach (var m in new[] { "T.Made", "T.EitherBranch", "T.Arrays", "T.Collections", "T.Nested" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            foreach (var m in new[] { "T.First", "T.OnOnePath", "T.Through", "T.OldList" })
            {
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
            }
        }

        [Fact]
        public void FieldsAreMaybeNull_AndDereferencesAreChecked()
        {
            const string node = "public sealed class Node { public Node? Next; public int V; } public static class C { BODY }";
            Assert.Equal(new[] { "CSV1013" }, Harness.Verify(node.Replace("BODY", "static int M(Node n) => n.Next.V;")).Errors("M"));
            Assert.Empty(Harness.Verify(node.Replace("BODY", "static int M(Node n) => n.Next == null ? 0 : n.Next.V;")).Errors("M"));
        }

        [Fact]
        public void PureFunctions_ReadTheCurrentFields()
        {
            const string get = "[Pure] static int Get(Counter c) => c.Count; ";
            Assert.Empty(Errors("M", get + "static void M(Counter c) { int g = Get(c); c.Count = checked(g + 1); Spec.Assert(Get(c) == g + 1); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", get + "static void M(Counter c) { int g = Get(c); c.Count = checked(g + 1); Spec.Assert(Get(c) == g); }"));
            Assert.Empty(Errors("M", get + "static void M(Counter c, Other o) { int g = Get(c); o.Bump(); Spec.Assert(Get(c) == g); }"));
        }

        [Fact]
        public void PureFunctions_OverArrays_SeeArrayWrites()
        {
            // through a field: the function depends on the array heap, so a write makes it a new value
            Assert.Equal(new[] { "CSV1004" }, Harness.Verify(@"
public sealed class Box { public int[]? Items; [Pure] public int First() { Spec.Requires(Items != null && Items.Length > 0); return Items[0]; } }
public static class C { static void M(Box b) { Spec.Requires(b.Items != null && b.Items.Length > 0); int f = b.First(); b.Items[0] = checked(f + 1); Spec.Assert(b.First() == f); } }").Errors("M"));
            // through a parameter: only that array matters, so writing another one changes nothing
            Assert.Empty(Harness.Verify(@"
public static class C {
    [Pure] static int Head(int[] a) { Spec.Requires(a.Length > 0); return a[0]; }
    static void M(int[] a, int[] b) { Spec.Requires(a.Length > 0 && b.Length > 0 && a != b); int h = Head(a); b[0] = 7; Spec.Assert(Head(a) == h); }
    static void W(int[] a) { Spec.Requires(a.Length > 0); int h = Head(a); a[0] = checked(h + 1); Spec.Assert(Head(a) == h + 1); } }").Errors("M"));
        }

        [Fact]
        public void WhatAMethodWritesOfACollectionItMade_IsNoWriteOfItsCallers()
        {
            // (a list or an array made here, filled and handed back: no collection a caller had is written, and no
            // Spec.Modifies is needed to say so)
            const string made = @"using System.Collections.Generic;
public sealed class Holder { public List<int> L = new List<int>(); }
public static class C
{
    static List<int> Make() { var l = new List<int>(); l.Add(1); var same = l; same.Add(2); return l; }
    static int[] MakeArray() { var a = new int[3]; a[0] = 1; return a; }
    static void Push(List<int> l) { l.Add(1); }
    static void Through(List<int> xs) { var l = xs; l.Add(1); }
    static void Swap(Holder h) { var l = new List<int>(); l.Add(1); h.L = l; }
    static void Kept(List<int> xs, int[] ys) { Spec.Requires(xs.Count > 0 && xs[0] == 5 && ys.Length > 0 && ys[0] == 6); var m = Make(); var n = MakeArray(); Spec.Assert(xs[0] == 5 && ys[0] == 6 && xs.Count > 0); }
    static void Given(List<int> xs, List<int> other) { Spec.Requires(xs.Count == 1); Push(other); Spec.Assert(xs.Count == 1); }
    static void Copied(List<int> xs, List<int> other) { Spec.Requires(xs.Count == 1); Through(other); Spec.Assert(xs.Count == 1); }
    static void Stored(Holder h) { Spec.Requires(h.L.Count == 0); Swap(h); Spec.Assert(h.L.Count == 0); }
}";
            var r = Harness.Verify(made);
            Assert.Empty(r.Errors("Kept"));
            Assert.Contains("CSV1004", r.Errors("Given"));
            Assert.Contains("CSV1004", r.Errors("Copied"));
            Assert.Contains("CSV1004", r.Errors("Stored"));
        }

        /// <summary>A call through an interface writes what the member's Spec.Modifies allows: with none, nothing (DefaultFrameTests).</summary>
        [Fact]
        public void VirtualCalls_WriteWhatTheirContractAllows()
        {
            Assert.Empty(Harness.Verify(Classes + @"
public interface IAction { void Run(); }
public static class C { static void M(Counter a, IAction act) { int old = a.Count; act.Run(); Spec.Assert(a.Count == old); } }").Errors("M"));
            Assert.Equal(new[] { "CSV1004" }, Harness.Verify(Classes + @"
public interface IAction { void Run(Counter c); }
[ContractClassFor(typeof(IAction))] internal abstract class ActionContract : IAction { public void Run(Counter c) { Spec.Modifies(ObjSet.Of(c)); } }
public static class C { static void M(Counter a, IAction act) { int old = a.Count; act.Run(a); Spec.Assert(a.Count == old); } }").Errors("M"));
            // (whether or not a body that writes is in the program, and nothing outside the frame)
            var seen = Harness.Verify(Classes + @"
public interface IAction { void Run(Counter c); }
[ContractClassFor(typeof(IAction))] internal abstract class ActionContract : IAction { public void Run(Counter c) { Spec.Modifies(ObjSet.Of(c)); } }
public sealed class Ticking : IAction { public void Run(Counter c) { c.Count = 0; } }
public static class C
{
    static void M(Counter a, IAction act) { int old = a.Count; act.Run(a); Spec.Assert(a.Count == old); }
    static void Other(Counter a, Counter b, IAction act) { Spec.Requires(a != b); int old = b.Count; act.Run(a); Spec.Assert(b.Count == old); }
}");
            Assert.Equal(new[] { "CSV1004" }, seen.Errors("M"));
            Assert.Empty(seen.Errors("Other"));
            Assert.Empty(seen.Errors("Run"));
        }
        /// <summary>The Boogie program of sources that all verify.</summary>
        private static string Boogie(string source)
        {
            var file = System.IO.Path.Combine(System.IO.Path.GetTempPath(), "csverify-heap-" + System.Guid.NewGuid().ToString("N") + ".bpl");
            try
            {
                var r = Engine.VerifySources(new[] { ("Test.cs", Harness.Usings + source) }, new VerifierOptions { BoogieOut = file });
                Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
                Assert.True(r.Methods.All(m => m.Verified), string.Join(", ", r.Methods.Where(m => !m.Verified).Select(m => m.Name)));
                return System.IO.File.ReadAllText(file);
            }
            finally
            {
                System.IO.File.Delete(file);
            }
        }

        [Fact]
        public void WhatACallLeavesAsItWas_IsAskedWhereItIsRead()
        {
            // (a frame's fact has the read of its map for its trigger. One the solver chooses has $Alloc[o] too: then every
            // object known allocated has every field read, each read gives another object known allocated, and so on)
            var text = Boogie(@"
public sealed class Node { public Node? Next; public int V; public Node(int v) { Spec.Ensures(V == v); V = v; } }
public static class T
{
    public static void Set(Node a, int v) { Spec.Modifies(ObjSet.Of(a)); Spec.Ensures(a.V == v); a.V = v; }
    public static int[] Made(int n) { Spec.Requires(n >= 0); var xs = new int[n]; for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i && i <= n); xs[i] = i; } return xs; }
    public static void Use(Node a, Node b)
    {
        Spec.Requires(a != b);
        int was = b.V;
        var n = new Node(1);
        Set(a, 2);
        var xs = Made(3);
        Spec.Assert(b.V == was && n.V == 1 && a.V == 2);
    }
}");
            Assert.Contains("free ensures (forall o: Ref, f: Field :: { read($Heap, o, f) } ", text);
            // (no quantifier of a frame's without a trigger: its variables, then what it says, with no { .. } between)
            Assert.DoesNotMatch(@"free ensures \(forall \w+: Ref(, \w+: int)? :: [^{][^\n]*old\(\$Alloc\[\w+\]\)[^\n]*==> [^\n]*== old\(", text);
        }

        [Fact]
        public void WhatACallLeaves_ItLeavesOfAListsOtherElements()
        {
            // (a frame is of the objects allocated before the call: what an allocated list holds is allocated, said in
            // each procedure that reads the list's items, so its other elements are as they were)
            var r = Harness.Verify(@"
public sealed class Dial
{
    public int At { get; private set; }
    public int Turns { get; private set; }
    [Pure] public bool Rested() => (At == 0) == (Turns == 0);
    public void Reset() { Spec.Requires(Rested()); Spec.Modifies(ObjSet.Of(this)); Spec.Ensures(Rested()); At = 0; Turns = 0; }
}
public static class T
{
    public static void Each(System.Collections.Generic.List<Dial> ds)
    {
        Spec.Requires(Spec.Forall(0, ds.Count, k => ds[k] != null && ds[k].Rested()));
        foreach (var d in ds)
        {
            Spec.Invariant(Spec.Forall(0, ds.Count, k => ds[k] != null && ds[k].Rested()));
            d.Reset();
        }
    }

    public static void ByIndex(Dial[] ds)
    {
        Spec.Requires(Spec.Forall(0, ds.Length, k => ds[k] != null && ds[k].Rested()));
        for (int i = 0; i < ds.Length; i++)
        {
            Spec.Invariant(0 <= i && Spec.Forall(0, ds.Length, k => ds[k] != null && ds[k].Rested()));
            ds[i].Reset();
        }
    }
}");
            Assert.Empty(r.Errors("T.Each"));
            Assert.Empty(r.Errors("T.ByIndex"));
        }

        [Fact]
        public void WhatTheCallerStillHolds_IsAskedWhereItIsRead()
        {
            // (what a call couldn't change of the objects the caller holds: a fact of each map, its read after the call the
            // trigger. One the solver chooses has the reads of the state before too, and each call's is asked of every
            // object of every state before it)
            var text = Boogie(@"
[Owned]
public sealed class Purse
{
    public int Coins;
    [Invariant, Pure] public bool Valid() => Coins >= 0;
    public Purse(int coins) { Spec.Requires(coins >= 0); Spec.Ensures(Coins == coins); Coins = coins; }
    public void Put(int n) { Spec.Requires(0 <= n && n <= 100 && Coins <= 1000); Spec.Ensures(Coins == Spec.Old(Coins) + n); Coins += n; }
}
public static class T
{
    public static int Use()
    {
        Spec.Ensures((int r) => r == 3);
        var a = Own.New(new Purse(1), out var v);
        var b = Own.New(new Purse(5), out var w);
        a.Put(2);
        b.Put(1);
        int r = a.Coins;
        Own.Drop(v);
        Own.Drop(w);
        return r;
    }
}");
            Assert.Contains("assume (forall y: Ref :: { owner[y] } ", text);
            Assert.Contains("assume (forall y: Ref :: { read($Heap, y, $F.Purse.Coins) } ", text);
            Assert.DoesNotMatch(@"assume \(forall y: Ref(, k: int)? :: [^{]", text);
        }

        // ---- the heap: one variable, Dafny's ----

        /// <summary>A class of n fields that one method writes all of, and two callers of it.</summary>
        private static string ManyFields(int n) => @"
public sealed class Wide
{
" + string.Concat(Enumerable.Range(0, n).Select(i => $"    public int F{i};\n")) + @"
    public void Reset() { " + string.Concat(Enumerable.Range(0, n).Select(i => $"F{i} = 0; ")) + @"}
}
public static class T
{
    public static void Use(Wide w) { w.Reset(); }
    public static void Twice(Wide w, Wide other) { Spec.Requires(w != other); Use(w); Use(other); }
}";

        [Fact]
        public void AProceduresText_DoesNotGrowWithTheFieldsItMayWrite()
        {
            // (a map for each field: a procedure names each it may write in its modifies clause and frames each, as
            // do its callers, and theirs: a program of 1,500 fields and 2,000 procedures was 450 MB. Dafny's heap is
            // one variable: a field is a constant, and a frame is said of a set of them, declared once)
            string Headers(string text) => string.Join("\n", text.Split('\n').Where(l => l.StartsWith("  modifies ") || l.StartsWith("  free ") || l.StartsWith("  requires ") || l.StartsWith("  ensures ")));
            var (few, many) = (Boogie(ManyFields(5)), Boogie(ManyFields(40)));
            Assert.Contains("var $Heap: Heap where $IsGoodHeap($Heap) && $IsHeapAnchor($Heap)", many);
            Assert.Contains("const unique $F.Wide.F39: Field;", many);
            Assert.DoesNotMatch(@"modifies [^\n]*\$F\.Wide\.", many);
            Assert.Contains("  free ensures (forall o: Ref, f: Field :: { read($Heap, o, f) } !($fs.0(f)) ==> read($Heap, o, f) == read(old($Heap), o, f));", many);
            Assert.Equal(Headers(few), Headers(many));
        }

        [Fact]
        public void AFieldWrittenLongBefore_IsStillRead()
        {
            // (a heap is a value of its own, as Dafny's is to the solver, and its cells are one array of the solver's,
            // which decides select and store however long the chain of stores. Given by the two axioms of select and
            // store, as Boogie gives Dafny's, they are matched to a depth, and what was written sixty writes before is
            // lost: a constructor of a class of many fields)
            var text = Boogie(@"
public sealed class Wide
{
" + string.Concat(Enumerable.Range(0, 120).Select(i => $"    public int F{i};\n")) + @"
    public void Set() { Spec.Ensures(F0 == 7); F0 = 7; " + string.Concat(Enumerable.Range(1, 119).Select(i => $"F{i} = {i}; ")) + @"}
}");
            Assert.Contains("type Heap;", text);
            Assert.Contains("function $cells(h: Heap): [Ref, Field]Box;", text);
            Assert.Contains("function {:inline} read(H: Heap, r: Ref, f: Field): Box { $cells(H)[r, f] }", text);
            Assert.Contains("axiom (forall h: Heap, r: Ref, f: Field, v: Box :: { update(h, r, f, v) } $cells(update(h, r, f, v)) == $cells(h)[r, f := v]);", text);
            // (every three of the heaps written one after another are no instance of transitivity: through an anchor only)
            Assert.Contains("{ $IsHeapAnchor(a), $HeapSucc(a, b), $HeapSucc(b, c) }", text);
            Assert.Contains("$Heap := update($Heap, this, $F.Wide.F0, $Box(7));", text);
        }

        [Fact]
        public void AModifiesClause_IsAFrameOfEveryFieldOfTheObjectsItLeavesOut()
        {
            // (Dafny's frame condition: a location is as it was unless its object is one the procedure may write. Of
            // every field, the program's or not: a Field is not known to be one of the program's constants, and a
            // function that reads an object is the same only where every field of the object is)
            var text = Boogie(@"
public abstract class Account
{
    [Pure] public abstract int Balance { get; }
    public abstract void Deposit(int amount);
}
[ContractClassFor(typeof(Account))]
internal abstract class AccountContract : Account
{
    public override int Balance { get { Spec.Reads(ObjSet.Of(this)); return 0; } }
    public override void Deposit(int amount) { Spec.Requires(amount >= 0); Spec.Modifies(ObjSet.Of(this)); Spec.Ensures(Balance == Spec.Old(Balance) + amount); }
}
public sealed class Checking : Account
{
    private int _funds;
    public Checking? Next;
    [Pure] public override int Balance => _funds;
    public override void Deposit(int amount) { Spec.Modifies(ObjSet.Of(this)); _funds = checked(_funds + amount); }
}
public static class T
{
    public static void Use(Account a, Account b)
    {
        Spec.Requires(a != b);
        Spec.Modifies(ObjSet.Of(a));
        Spec.Ensures(b.Balance == Spec.Old(b.Balance));
        a.Deposit(1);
    }
}");
            Assert.Contains("free ensures (forall o: Ref, f: Field :: { read($Heap, o, f) } old($Alloc[o]) && !old((lambda r$: Ref :: r$ == p$a))[o] ==> read($Heap, o, f) == read(old($Heap), o, f));", text);
        }

        [Fact]
        public void WhatMakesAQuantifierWellDefined_IsAskedWhereItsBodyReads()
        {
            // (a postcondition is promised well-defined: over its quantifier's range, 0 <= 2 * k + 1 < r.Length. The read
            // that asks it is its trigger; it has no other term of k but the index's arithmetic)
            var text = Boogie(@"
public static class T
{
    public static int[] Odds(int n)
    {
        Spec.Requires(0 <= n && n <= 1000);
        Spec.Ensures<int[]>(r => r.Length == 2 * n);
        Spec.Ensures<int[]>(r => Spec.Forall(0, n, k => r[2 * k + 1] == k));
        var r = new int[2 * n];
        for (int k = 0; k < n; k++)
        {
            Spec.Invariant(0 <= k && k <= n);
            Spec.Invariant(Spec.Forall(0, k, j => r[2 * j + 1] == j));
            r[2 * k + 1] = k;
        }
        return r;
    }
    public static int Use(int n, int i) { Spec.Requires(0 <= i && i < n && n <= 1000); Spec.Ensures<int>(x => x == i); return Odds(n)[2 * i + 1]; }
}");
            Assert.Contains("(forall bv$0: int :: { $E.Int32[result][((2 * bv$0) + 1)] } ", text);
        }
    }
}
