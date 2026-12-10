using System;
using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// Contracts for code without sources: [ContractsFor] stubs and [Model] functions, the user's and CsVerify.Bcl's.
    /// Stub contracts are trusted: assumed at calls, counted, never proved.
    /// </summary>
    public class StubTests
    {
        private const string Usings = "using System.Collections.Generic; using CsVerify.Bcl; ";

        private static VerificationResult Verify(string source) => Harness.Verify(Usings + source);

        private static string[] Errors(string method, string body) => Verify("public static class C { " + body + " }").Errors(method);

        [Fact]
        public void Lists_FollowTheirModel()
        {
            Assert.Empty(Errors("M", "static void M() { var l = new List<int>(); l.Add(3); l.Add(4); Spec.Assert(l.Count == 2 && l[0] == 3 && l[1] == 4); l[0] = 7; Spec.Assert(l[0] == 7 && l[1] == 4); }"));
            Assert.Empty(Errors("M", "static int M(List<int> l) { Spec.Requires(l.Count > 0); return l[0]; }"));
            Assert.Empty(Errors("M", "static void M(List<int> l, int x) { Spec.Modifies(ObjSet.Of(l)); Spec.Ensures(l.Count == Spec.Old(l.Count) + 1 && l[l.Count - 1] == x); l.Add(x); }"));
            // the model in specifications, and through a loop
            Assert.Empty(Errors("M", "static void M(List<int> l) { Spec.Modifies(ObjSet.Of(l)); Spec.Requires(l.Size() == 0); Spec.Ensures(l.Items()[0].Value == 5); l.Add(5); }"));
            Assert.Empty(Errors("M", "static void M(List<int> l, int n) { Spec.Requires(0 <= n && n < 1000 && l.Count == 0); Spec.Modifies(ObjSet.Of(l)); Spec.Ensures(l.Count == n); " +
                                     "for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i && i <= n && l.Count == i); l.Add(i); } }"));
            // refuted: an index that may be out of range, a wrong claim about the contents
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "static int M(List<int> l) => l[0];"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(List<int> l) { Spec.Modifies(ObjSet.Of(l)); l.Add(1); Spec.Assert(l[0] == 1); }"));
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "static void M(List<int> l) { Spec.Modifies(ObjSet.Of(l)); l.RemoveAt(0); }"));
        }

        [Fact]
        public void StubFrames_KeepOtherObjects()
        {
            // List.Add changes its own list only (Spec.Modifies in its stub); a new list changes no other
            Assert.Empty(Errors("M", "static void M(List<int> a, List<int> b) { Spec.Requires(a != b && a.Count == 1); Spec.Modifies(ObjSet.Of(b)); b.Add(5); Spec.Assert(a.Count == 1); }"));
            Assert.Empty(Errors("M", "static void M(List<int> a) { Spec.Requires(a.Count == 1); var b = new List<int>(); Spec.Assert(a.Count == 1 && b.Count == 0); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(List<int> a, List<int> b) { Spec.Requires(a.Count == 1); Spec.Modifies(ObjSet.Of(b)); b.Add(5); Spec.Assert(a.Count == 1); }"));
            // a stubbed call is checked against the caller's frame
            Assert.Equal(new[] { "CSV1017" }, Errors("M", "static void M(List<int> a, List<int> b) { Spec.Modifies(ObjSet.Of(a)); b.Add(5); }"));
            // a library method without a stub that is handed the list may change it
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(List<int> a) { Spec.Requires(a.Count == 1); a.TrimExcess(); Spec.Assert(a.Count == 1); }"));
        }

        [Fact]
        public void ArrayHelpers_WriteOnlyTheirFrame()
        {
            Assert.Empty(Errors("M", "static void M(int[] a, int[] b) { Spec.Requires(a != b && b.Length > 0 && b[0] == 7); System.Array.Fill(a, 3); Spec.Assert(b[0] == 7 && (a.Length == 0 || a[0] == 3)); }"));
            Assert.Empty(Errors("M", "static void M(int[] a) { Spec.Requires(a.Length == 2 && a[0] == 1 && a[1] == 2); System.Array.Reverse(a); Spec.Assert(a[0] == 2 && a[1] == 1); }"));
            Assert.Empty(Errors("M", "static void M(int[] a, int[] b) { Spec.Requires(a.Length == 3 && b.Length == 4 && b[3] == 9); System.Array.Copy(a, b, 3); Spec.Assert(b[3] == 9); }"));
            Assert.Empty(Errors("M", "static void M() { int[]? a = new int[2]; System.Array.Resize(ref a, 5); Spec.Assert(a.Length == 5); }"));
            Assert.Empty(Errors("M", "static void M(List<int> l, int[] a) { Spec.Requires(l.Count == 1); Spec.Modifies(ObjSet.Of(l).Add(a)); System.Array.Fill(a, 0); Spec.Assert(l.Count == 1); }"));
            // (a frame covers arrays too: this one leaves a out)
            Assert.Equal(new[] { "CSV1017" }, Errors("M", "static void M(List<int> l, int[] a) { Spec.Modifies(ObjSet.Of(l)); System.Array.Fill(a, 0); }"));
            // refuted: a copy longer than the arrays; the copied elements themselves are not described (Copy converts)
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "static void M(int[] a, int[] b) { System.Array.Copy(a, b, 3); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(int[] a, int[] b) { Spec.Requires(a.Length == 1 && b.Length == 1 && a[0] == 1); System.Array.Copy(a, b, 1); Spec.Assert(b[0] == 1); }"));
            // a library method without a stub, handed an array, may still write any array
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(int[] a, int[] b) { Spec.Requires(a != b && b.Length > 0 && b[0] == 7); System.Array.Clear(a); Spec.Assert(b[0] == 7); }"));
        }

        [Fact]
        public void ListMembers_FollowTheirModel()
        {
            Assert.Empty(Errors("M", "static void M() { var l = new List<int>(); l.Add(1); l.Add(3); l.Insert(1, 2); Spec.Assert(l.Count == 3 && l[0] == 1 && l[1] == 2 && l[2] == 3); }"));
            Assert.Empty(Errors("M", "static void M() { var l = new List<int>(); l.Add(1); l.Add(2); l.Add(3); l.RemoveRange(0, 2); Spec.Assert(l.Count == 1 && l[0] == 3); }"));
            Assert.Empty(Errors("M", "static void M(int[] other) { var l = new List<int>(); l.Add(5); var a = l.ToArray(); Spec.Assert(a.Length == 1 && a[0] == 5 && a != other); }"));
            Assert.Empty(Errors("M", "static void M() { var l = new List<int>(); l.Add(5); l.Add(6); var g = l.GetRange(1, 1); Spec.Assert(g.Count == 1 && g[0] == 6 && l.Count == 2); }"));
            Assert.Empty(Errors("M", "static void M() { var l = new List<int>(); l.Add(5); l.Add(6); l.Reverse(); Spec.Assert(l[0] == 6 && l[1] == 5); }"));
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "static void M(List<int> l) { Spec.Modifies(ObjSet.Of(l)); l.Insert(1, 0); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(List<int> l) { Spec.Requires(l.Count == 2); Spec.Modifies(ObjSet.Of(l)); l.Sort(); Spec.Assert(l[0] <= l[1]); }"));
            // (#103: a copy is a new object, which allocates: the path after it goes on)
            Assert.Equal(new[] { "CSV1002" }, Errors("M", "static int[] M() { Spec.Ensures<int[]>(r => false); var l = new List<int>(); l.Add(1); return l.ToArray(); }"));
            Assert.Equal(new[] { "CSV1002" }, Errors("M", "static List<int> M() { Spec.Ensures<List<int>>(r => false); var l = new List<int>(); l.Add(1); return l.GetRange(0, 1); }"));
        }

        [Fact]
        public void ForEachOverAList_RunsOverItsModel()
        {
            Assert.Empty(Errors("M", "static int M(List<int> l) { Spec.Requires(l.Count <= 1000 && Spec.Forall(0, l.Count, i => 0 <= l[i] && l[i] <= 100)); Spec.Ensures<int>(r => r >= 0); " +
                                     "int s = 0; foreach (var x in l) { Spec.Invariant(0 <= s && s <= 100 * Spec.Index(x)); s += x; } return s; }"));
            Assert.Empty(Errors("M", "static bool M(List<int> l) { Spec.Ensures<bool>(r => !r || Spec.Forall(0, l.Count, i => l[i] > 0)); " +
                                     "foreach (var x in l) { Spec.Invariant(Spec.Forall(0, Spec.Index(x), i => l[i] > 0)); if (x <= 0) return false; } return true; }"));
            Assert.Equal(new[] { "CSV1010" }, Errors("M", "static int M(List<int> l) { int s = 0; foreach (var x in l) s += x; return s; }"));
            // a loop that may change a list goes through the enumerator: each element is still the list's at its index (what
            // MoveNext has just taken), so nothing of it is reported as not modeled
            // (o is another list: if it could be l, its next MoveNext could throw, EnumerationTests)
            var r = Verify("public static class C { static void M(List<int> l, List<int> o) { Spec.Requires(l != o); Spec.Modifies(ObjSet.Of(o)); foreach (var x in l) o.Add(x); } }");
            Assert.Empty(r.Errors("M"));
            Assert.DoesNotContain(r["M"].Diagnostics, d => d.Id == "CSV1900");
        }

        [Fact]
        public void StringBuilders_TrackTheirLength()
        {
            const string sb = "System.Text.StringBuilder";
            Assert.Empty(Errors("M", "static string M(string name) { Spec.Ensures<string>(r => r.Length == name.Length + 2); var b = new " + sb + "(); b.Append('<').Append(name).Append('>'); return b.ToString(); }"));
            Assert.Empty(Errors("M", "static void M(" + sb + " b) { Spec.Modifies(ObjSet.Of(b)); b.Clear().Append(\"ab\"); Spec.Assert(b.Length == 2); b.Append(42); Spec.Assert(b.Length > 2); }"));
            Assert.Empty(Errors("M", "static void M(" + sb + " b, List<int> l) { Spec.Requires(l.Count == 1); Spec.Modifies(ObjSet.Of(b)); b.Append(1); Spec.Assert(l.Count == 1); }"));
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "static char M(" + sb + " b) => b[0];"));
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "static void M(" + sb + " b) { Spec.Modifies(ObjSet.Of(b)); b.Remove(0, 1); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(" + sb + " b, object o) { Spec.Modifies(ObjSet.Of(b)); b.Clear().Append(o); Spec.Assert(b.Length > 0); }"));
        }

        [Fact]
        public void TextWriters_ChangeNothingModeled()
        {
            // a write keeps arrays, fields and lists, through TextWriter and a library override (StreamWriter)
            const string box = "public sealed class Box { public int V; } ";
            var r = Verify(box + "public static class C { " +
                           "static void M(System.IO.TextWriter w, int[] a, Box b) { Spec.Requires(a.Length == 1 && a[0] == 4 && b.V == 3); w.Write(\"x\"); w.WriteLine(a[0]); Spec.Assert(a[0] == 4 && b.V == 3); } " +
                           "static void N(System.IO.StreamWriter w, List<int> l) { Spec.Requires(l.Count == 2); w.Write(\"hi\"); Spec.Assert(l.Count == 2); } " +
                           "static void Bad(System.IO.TextWriter w, char[] c) { w.Write(c, 1, 2); } }");
            Assert.Empty(r.Errors("M"));
            Assert.Empty(r.Errors("N"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Bad"));
            // a writer of yours may do anything its override does: that is not forgotten
            var mine = Verify(box + "public sealed class Noisy : System.IO.TextWriter { public Box Log = new Box(); " +
                              "public override System.Text.Encoding Encoding => System.Text.Encoding.UTF8; public override void Write(string? value) { Log.V = 1; } } " +
                              "public static class C { static void M(System.IO.TextWriter w, Box b) { Spec.Requires(b.V == 3); w.Write(\"x\"); Spec.Assert(b.V == 3); } }");
            Assert.Equal(new[] { "CSV1004" }, mine.Errors("M"));
        }

        [Fact]
        public void Dictionaries_StringsAndParsing()
        {
            Assert.Empty(Errors("M", "static int M(int x) { Spec.Requires(x < 100); var d = new Dictionary<int, int>(); d[x] = 10; d[x + 1] = 20; Spec.Assert(d.ContainsKey(x) && d.Count == 2 && d[x + 1] == 20); " +
                                     "if (d.TryGetValue(x, out var v)) { Spec.Assert(v == 10); return v; } Spec.Assert(false); return 0; }"));
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "static int M(Dictionary<int, int> d) => d[1];"));
            Assert.Empty(Errors("M", "static int M(Dictionary<int, int> d) => d.ContainsKey(1) ? d[1] : 0;"));
            Assert.Empty(Errors("M", "static string M(string s) { Spec.Requires(s.Length >= 3); var t = s.Substring(1, 2); Spec.Assert(t.Length == 2); return t; }"));
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "static string M(string s) => s.Substring(1, 2);"));
            Assert.Empty(Errors("M", "static int M(string s) { if (string.IsNullOrEmpty(s)) return 0; return s[0]; }"));
            Assert.Empty(Errors("M", "static int M(string s) { if (int.TryParse(s, out int n)) { Spec.Assert(s.Length > 0); return n; } Spec.Assert(n == 0); return n; }"));
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "static int M(int x) => System.Math.Clamp(x, 1, 0);"));
            Assert.Empty(Errors("M", "static void M(int x) { Spec.Assert(System.Math.Clamp(x, 0, 9) <= 9); }"));
        }

        private const string Builder = @"
[ContractsFor(typeof(System.Text.StringBuilder))]
public static class BuilderContracts
{
    [Model] public static int Len(System.Text.StringBuilder b) => throw null!;
    [Model] public static char At(System.Text.StringBuilder b, int i) => throw null!;
    public static System.Text.StringBuilder @new() { Spec.Ensures<System.Text.StringBuilder>(r => Len(r) == 0); throw null!; }
    [Pure] public static int get_Length(System.Text.StringBuilder @this) { Spec.Ensures<int>(r => r == Len(@this)); throw null!; }
    [Pure] public static char get_Chars(System.Text.StringBuilder @this, int index)
    {
        Spec.Requires(0 <= index && index < Len(@this));
        Spec.Ensures<char>(r => r == At(@this, index));
        throw null!;
    }
    public static System.Text.StringBuilder Append(System.Text.StringBuilder @this, char value)
    {
        Spec.Modifies(ObjSet.Of(@this));
        Spec.Ensures<System.Text.StringBuilder>(r => r == @this && Len(@this) == Spec.Old(Len(@this)) + 1 && At(@this, Spec.Old(Len(@this))) == value);
        Spec.Ensures(Spec.Forall(0, Spec.Old(Len(@this)), i => At(@this, i) == Spec.Old(At(@this, i))));
        throw null!;
    }
}
";

        [Fact]
        public void UserStubs_SpecifyALibraryType()
        {
            // a model with a key (the character at each index), a constructor, an indexer, a method returning its receiver
            var r = Verify(Builder + "public static class C { static char M() { var b = new System.Text.StringBuilder(); b.Append('a').Append('b'); Spec.Assert(b.Length == 2); return b[1]; } " +
                                     "static char N() { var b = new System.Text.StringBuilder(); b.Append('a'); b.Append('b'); Spec.Assert(b[0] == 'a' && b[1] == 'b'); return b[0]; } " +
                                     "static char Bad(System.Text.StringBuilder b) => b[0]; }");
            Assert.Empty(r.Errors("M"));
            Assert.Empty(r.Errors("N"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Bad"));
            Assert.Contains("System.Text.StringBuilder.Append(char)", r.Assumptions);
            Assert.Contains("System.Text.StringBuilder.this[int].get", r.Assumptions);
        }

        [Fact]
        public void PureStubs_OfLibraryObjects_AreFunctionsOfTheState()
        {
            // (the kernel has no model of a Uri, a Stopwatch or what is behind an IFormatProvider: a [Pure] stub of a member
            // is a function of the object, its arguments and the state, its postconditions that function's axioms)
            const string stubs =
                "[ContractsFor(typeof(System.Uri))] public static class UriContracts { [Pure] public static bool IsBaseOf(System.Uri @this, System.Uri uri) => throw null!; " +
                "[Pure] public static int get_Port(System.Uri @this) { Spec.Ensures<int>(r => r >= -1); throw null!; } } " +
                "[ContractsFor(typeof(System.Diagnostics.Stopwatch))] public static class StopwatchContracts { [Pure] public static bool get_IsRunning(System.Diagnostics.Stopwatch @this) => throw null!; } " +
                "[ContractsFor(typeof(System.IFormatProvider))] public static class FormatContracts { [Pure] public static object GetFormat(System.IFormatProvider @this, System.Type formatType) => throw null!; } ";
            var r = Verify(stubs + @"
public sealed class C
{
    private readonly List<string> lines = new();
    private int n;
    public bool Frame(System.Uri a, System.Uri b) { Spec.Ensures(lines.Count == Spec.Old(lines.Count)); return a.IsBaseOf(b); }
    public bool Twice(System.Uri a, System.Uri b) { Spec.Ensures<bool>(r => r); return a.IsBaseOf(b) == a.IsBaseOf(b); }
    public bool AcrossAWrite(System.Uri a, System.Uri b) { Spec.Ensures<bool>(r => r); var x = a.IsBaseOf(b); n = 1; return x == a.IsBaseOf(b); }
    public void InAContract(System.Uri a, System.Uri b) { Spec.Requires(a.IsBaseOf(b)); Spec.Assert(a.IsBaseOf(b)); }
    public void ByItsPostcondition(System.Uri u) { Spec.Assert(u.Port >= -1); }
    public void NotByMore(System.Uri u) { Spec.Assert(u.Port > 0); }
    public bool ThroughAnInterface(System.IFormatProvider p) { Spec.Ensures<bool>(r => r); return p.GetFormat(null) == p.GetFormat(null); }
    public void Running(System.Diagnostics.Stopwatch sw) { Spec.Assert(sw.IsRunning == sw.IsRunning); }
    public void Started(System.Diagnostics.Stopwatch sw) { var a = sw.IsRunning; sw.Start(); Spec.Assert(a == sw.IsRunning); }
    public void AnotherStarted(System.Diagnostics.Stopwatch sw, System.Diagnostics.Stopwatch other) { var a = sw.IsRunning; other.Start(); Spec.Assert(a == sw.IsRunning); }
    // (a method that starts it, whatever its frame: no frame is of what the kernel has no model of)
    public static void Starts(System.Diagnostics.Stopwatch sw) { Spec.Modifies(ObjSet.Empty); sw.Start(); }
    public void StartedInACall(System.Diagnostics.Stopwatch sw) { var a = sw.IsRunning; Starts(sw); Spec.Assert(a == sw.IsRunning); }
    public void InALoop(System.Diagnostics.Stopwatch sw, int[] xs)
    {
        var a = sw.IsRunning;
        for (int i = 0; i < xs.Length; i++) { Spec.Invariant(0 <= i && i <= xs.Length); if (xs[i] == 0) { sw.Stop(); } }
        Spec.Assert(a == sw.IsRunning);
    }
}");
            foreach (var good in new[] { "C.Frame", "C.Twice", "C.InAContract", "C.ByItsPostcondition", "C.ThroughAnInterface", "C.Running" })
                Assert.True(r[good].Verified, good + ": " + string.Join("; ", r[good].Diagnostics.Select(d => d.Message)));
            // (any write may change what it reads: nothing says what a library object reads)
            Assert.Equal(new[] { "CSV1002" }, r.Errors("C.AcrossAWrite"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("C.NotByMore"));
            // (a call without a contract may change the object, and any other the library holds)
            Assert.Equal(new[] { "CSV1004" }, r.Errors("C.Started"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("C.AnotherStarted"));
            Assert.Empty(r.Errors("C.Starts"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("C.StartedInACall"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("C.InALoop"));
            Assert.Contains("System.Uri.IsBaseOf(System.Uri)", r.Assumptions);
        }

        [Fact]
        public void StubContracts_AreTrusted_AndCounted()
        {
            // a wrong stub makes a false claim provable: its contract is assumed, never checked against the library
            const string wrong = "[ContractsFor(typeof(System.Math))] public static class WrongMath { [Pure] public static long BigMul(int a, int b) { Spec.Ensures<long>(r => r == 0); throw null!; } } ";
            var r = Verify(wrong + "public static class C { static void M() { Spec.Assert(System.Math.BigMul(2, 3) == 0); } static void N() { } }");
            Assert.Empty(r.Errors("M"));
            Assert.Equal(new[] { "System.Math.BigMul(int, int)" }, r.Assumptions.ToArray());
            Assert.Contains("System.Math.BigMul(int, int)", r["M"].Assumptions);
            Assert.Empty(r["N"].Assumptions);
            // the user's stub wins over CsVerify.Bcl's for the same member
            var mine = Verify("[ContractsFor(typeof(System.Math))] public static class MyMath { [Pure] public static int Sign(int value) { Spec.Ensures<int>(r => r == 7); throw null!; } } " +
                              "public static class C { static void M() { Spec.Assert(System.Math.Sign(-1) == 7); } }");
            Assert.Empty(mine.Errors("M"));
            // the stub's body is never verified
            Assert.Null(r["WrongMath.BigMul"]);
        }

        [Fact]
        public void IllFormedStubs_AreReported()
        {
            var r = Verify("[ContractsFor(typeof(System.Math))] public static class Typo { [Pure] public static int Maxx(int a, int b) { throw null!; } } " +
                           "[ContractsFor(typeof(List<>))] public static class NoReceiver<T> { public static void Add(T item) { throw null!; } } " +
                           "public static class Models2 { [Model] public static int Bad(int x) => 0; } public static class C { static void M() { } }");
            Assert.False(r.Success);
            Assert.Equal(3, r.AnalyzerErrors.Count(d => d.Id == "CSV1021"));
            Assert.Contains(r.AnalyzerErrors, d => d.Message.Contains("'Maxx' matches no member of System.Math"));
        }

        [Fact]
        public void Analyzer_AcceptsPureStubbedMembers_InSpecifications()
        {
            // in a normal build the BCL stubs come from the CsVerify assembly's metadata
            Assert.Empty(Harness.Analyze("public static class C { static void M(string s) { Spec.Requires(!string.IsNullOrEmpty(s)); } }"));
            Assert.Equal(new[] { "CSV0013" }, Harness.Analyze("public static class C { static void M(string s) { Spec.Requires(s.Normalize() == s); } }"));
        }

        [Fact]
        public void Erasure_RemovesStubsAndModels()
        {
            var source = Usings + "using System; using CsVerify; " + Builder +
                         "public static class C { public static int M(List<int> l) { Spec.Requires(l.Size() > 0); Spec.Ensures<int>(r => r == l.Items()[0].Value); return l[0]; } }";
            var erased = Erasure.Erase(new[] { ("Test.cs", source) }, Array.Empty<string>(), Array.Empty<string>());
            Assert.True(erased.Success, string.Join("\n", erased.Errors));
            var program = erased.Files.Single(f => f.OriginalPath == "Test.cs").Text;
            Assert.DoesNotContain("BuilderContracts", program);
            Assert.DoesNotContain("Len(", program);
            Assert.Contains("return l[0];", program);
            // and the runtime keeps no stubs either
            Assert.DoesNotContain(erased.Files.Where(f => f.OutputName.StartsWith(Erasure.RuntimeFolder)), f => f.Text.Contains("public static class ListContracts"));
        }

        // (a library call without a stub, under cell permissions: it may write the arrays it's handed, all of whose cells
        // must be held; only those change)
        [Fact]
        public void ALibraryCall_UnderCellPermissions()
        {
            var r = Verify(@"public static class C
{
    static void Keeps(int[] a, int[] b) { Spec.Requires(Spec.Acc(a) && Spec.Acc(b) && a != b && b.Length > 0); Spec.Ensures(Spec.Acc(a) && Spec.Acc(b));
        b[0] = 3; System.Array.Clear(a, 0, a.Length); Spec.Assert(b[0] == 3); }
    static void NotHeld(int[] a, int[] b) { Spec.Requires(Spec.Acc(b) && b.Length > 0); Spec.Ensures(Spec.Acc(b)); System.Array.Clear(a, 0, a.Length); }
}");
            Assert.Empty(r.Errors("C.Keeps"));
            Assert.Equal(new[] { "CSV1016" }, r.Errors("C.NotHeld"));
        }

        // (Array.Sort and Array.IndexOf, as their stubs have them; Fill and Sort, under cell permissions, need all the cells)
        [Fact]
        public void ArraySortAndIndexOf()
        {
            var r = Verify(@"public static class C
{
    static int Find(int[] a) { Spec.Requires(a != null); var i = System.Array.IndexOf(a, 3); return i >= 0 ? a[i] : 0; }
    static void Sorts(int[] a, int[] b) { Spec.Requires(a != null && b != null && a != b && b.Length > 0); b[0] = 1; System.Array.Sort(a); Spec.Assert(b[0] == 1); }
    static void FillNotHeld(int[] a, int[] b) { Spec.Requires(Spec.Acc(b)); Spec.Ensures(Spec.Acc(b)); System.Array.Fill(a, 7); }
    static void SortNotHeld(int[] a, int[] b) { Spec.Requires(Spec.Acc(b)); Spec.Ensures(Spec.Acc(b)); System.Array.Sort(a); }
}");
            Assert.Empty(r.Errors("C.Find"));
            Assert.Empty(r.Errors("C.Sorts"));
            Assert.Equal(new[] { "CSV1016" }, r.Errors("C.FillNotHeld"));
            Assert.Equal(new[] { "CSV1016" }, r.Errors("C.SortNotHeld"));
        }

        // (#83: a random number is in the range asked for, as RandomNumberGenerator's and Random's documentation says)
        [Fact]
        public void RandomNumbers_AreInTheRangeAskedFor()
        {
            var r = Harness.Verify(@"
public static class C
{
    public static char Pick(string chars) { Spec.Requires(chars.Length > 0); return chars[System.Security.Cryptography.RandomNumberGenerator.GetInt32(chars.Length)]; }
    public static int Roll(System.Random r) { var n = r.Next(1, 7); Spec.Assert(1 <= n && n <= 6); return n; }
    public static int Past(int[] a) => a[System.Security.Cryptography.RandomNumberGenerator.GetInt32(a.Length + 1)];
    public static int Empty(string s) => System.Security.Cryptography.RandomNumberGenerator.GetInt32(s.Length);
}");
            Assert.Empty(r.Errors("C.Pick"));
            Assert.Empty(r.Errors("C.Roll"));
            Assert.Contains("CSV1003", r.Errors("C.Past"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("C.Empty"));
        }
    }
}
