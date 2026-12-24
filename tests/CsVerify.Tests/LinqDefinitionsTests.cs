using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// LINQ to Objects read from its definitions (Bcl/Linq.cs, Lowering.Queries): what a member gives is what its
    /// comprehension gives, and a lambda the comprehension applies is checked on the elements it is given, under the
    /// guards before it: what a filter kept, what is known of a list's elements, a captured variable as it is.
    /// </summary>
    public class LinqDefinitionsTests
    {
        private const string Rows = @"using System.Collections.Generic;
using System.Linq;
public sealed class Row { public int? N { get; set; } public int D { get; set; } public List<int> Parts { get; set; } = new(); }
public sealed class Tag { public int Id { get; set; } public int W { get; set; } }
";

        private static void Verifies(VerificationResult r, params string[] methods)
        {
            var failed = r.Methods.Where(m => methods.Any(n => m.Name == n || m.Name.StartsWith(n + ".<lambda")) && m.Diagnostics.Any(d => d.IsError))
                .Select(m => m.Name + ": " + string.Join("; ", m.Diagnostics.Select(d => d.Id + " " + d.Message))).ToList();
            Assert.True(failed.Count == 0, string.Join("\n", failed));
            Assert.All(methods, n => Assert.Contains(r.Methods, m => m.Name == n));
        }

        /// <summary>The method verifies, and one of its lambdas reports exactly this.</summary>
        private static void LambdaFails(VerificationResult r, string id, params string[] methods)
        {
            foreach (var n in methods)
            {
                Assert.True(r.Errors(n).Length == 0, r.Explain(n));
                var reported = r.Methods.Where(m => m.Name.StartsWith(n + ".<lambda")).SelectMany(m => m.Diagnostics).Where(d => d.IsError).Select(d => d.Id).ToArray();
                Assert.True(reported.SequenceEqual(new[] { id }), n + ": " + string.Join(",", reported));
            }
        }

        [Fact]
        public void ALambda_IsCheckedOnTheElementsItIsGiven()
        {
            var r = Harness.Verify(Rows + @"public static class L
{
    public static List<int> Values(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null && rows[i].N != null));
        return rows.Select(r => r.N!.Value).ToList();
    }
    public static List<int> Unknown(List<Row> rows) => rows.Select(r => r.N!.Value).ToList();
    public static List<int> Div(List<Row> rows) => rows.Select(r => 10 / r.D).ToList();
    public static List<int> DivOk(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null && rows[i].D > 0));
        return rows.Select(r => 10 / r.D).ToList();
    }
    public static List<int> Twice(List<int> xs) => xs.Select(x => x * 2).ToList();
    public static List<int> Captured(List<int> xs, int d) { Spec.Requires(d != 0); return xs.Select(x => x / d).ToList(); }
    public static List<int> CapturedAny(List<int> xs, int d) => xs.Select(x => x / d).ToList();
    public static int Changed(List<int> xs, int d)
    {
        Spec.Requires(d != 0);
        var q = xs.Where(x => x / d > 1);
        d = 0;
        return q.Count();
    }
}");
            Verifies(r, "L.Values", "L.DivOk", "L.Captured");
            LambdaFails(r, "CSV1013", "L.Unknown");
            LambdaFails(r, "CSV1009", "L.Div", "L.CapturedAny", "L.Changed");
            LambdaFails(r, "CSV1010", "L.Twice");
        }

        [Fact]
        public void WhatAFilterKept_IsWhatTheNextLambdaIsGiven()
        {
            // (Where's guard is in scope for what the comprehension yields: the next member's lambda is applied to
            // elements the predicate held of, through an order too)
            var r = Harness.Verify(Rows + @"public static class L
{
    public static List<int> Filtered(List<Row> rows) => rows.Where(r => r.N != null).Select(r => r.N!.Value).ToList();
    public static bool Every(List<Row> rows) => rows.Where(r => r.N != null).All(r => r.N!.Value > 0);
    public static int Ordered(List<Row> rows) => rows.Where(r => r.N != null).OrderBy(r => r.N!.Value).Select(r => r.N!.Value).FirstOrDefault();
    public static int Largest(List<Row> rows) { Spec.Requires(rows.Count > 0); return rows.Where(r => r.D > 0).Select(r => 100 / r.D).DefaultIfEmpty(0).Max(); }
    public static List<int> Other(List<Row> rows) => rows.Where(r => r.D > 0).Select(r => r.N!.Value).ToList();
}");
            Verifies(r, "L.Filtered", "L.Every", "L.Ordered", "L.Largest");
            LambdaFails(r, "CSV1013", "L.Other");
        }

        [Fact]
        public void ALambdaOfTwoParameters_IsCheckedOnThePairsItIsGiven()
        {
            var r = Harness.Verify(Rows + @"public static class L
{
    public static int Agg(List<int> xs) => xs.Aggregate(1, (a, x) => a / x);
    public static int AggOk(List<int> xs)
    {
        Spec.Requires(Spec.Forall(0, xs.Count, i => xs[i] > 0));
        return xs.Aggregate(1000, (a, x) => a / x);
    }
    public static List<int> Many(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null && rows[i].D > 0));
        return rows.SelectMany(r => r.Parts, (r, p) => p / r.D).ToList();
    }
    public static List<int> ManyAny(List<Row> rows) => rows.SelectMany(r => r.Parts, (r, p) => p / r.D).ToList();
    public static int Joined(List<Row> rows, List<Tag> tags)
    {
        Spec.Requires(Spec.Forall(0, tags.Count, i => tags[i] != null && tags[i].W > 0));
        return rows.Join(tags, r => r.D, t => t.Id, (r, t) => r.D / t.W).Count();
    }
    public static int JoinedAny(List<Row> rows, List<Tag> tags) => rows.Join(tags, r => r.D, t => t.Id, (r, t) => r.D / t.W).Count();
    public static int Zipped(List<int> xs, List<int> ys) => xs.Zip(ys, (x, y) => x / y).Count();
}");
            Verifies(r, "L.AggOk", "L.Many", "L.Joined");
            LambdaFails(r, "CSV1009", "L.Agg", "L.ManyAny", "L.JoinedAny", "L.Zipped");
        }

        [Fact]
        public void AMember_GivesWhatItsDefinitionGives()
        {
            var r = Harness.Verify(Rows + @"public static class L
{
    public static void Values(List<int> xs)
    {
        Spec.Requires(xs.Count == 3 && xs[0] == 3 && xs[1] == 1 && xs[2] == 5);
        var twice = xs.Select(x => x + 1).ToList();
        Spec.Assert(twice.Count == 3 && twice[0] == 4 && twice[2] == 6);
        var big = xs.Where(x => x > 2).ToList();
        Spec.Assert(big.Count == 2 && big[0] == 3 && big[1] == 5);
        var n = xs.Count(x => x > 2); Spec.Assert(n == 2);
        var f = xs.First(x => x > 3); Spec.Assert(f == 5);
        var t = xs.Take(2).ToList(); Spec.Assert(t.Count == 2 && t[1] == 1);
        var s = xs.Skip(1).ToList(); Spec.Assert(s.Count == 2 && s[0] == 1);
        var sorted = xs.OrderBy(x => x).ToList(); Spec.Assert(sorted.Count == 3 && sorted[0] == 1 && sorted[2] == 5);
        var m = xs.Max(); Spec.Assert(m == 5);
        var sum = xs.Sum(); Spec.Assert(sum == 9);
        var any = xs.Any(x => x > 4); Spec.Assert(any);
        var all = xs.All(x => x > 4); Spec.Assert(!all);
    }
    public static void Flattened(List<Row> rows)
    {
        Spec.Requires(rows.Count == 2 && rows[0] != null && rows[1] != null && rows[0].Parts.Count == 1 && rows[1].Parts.Count == 2);
        var n = rows.SelectMany(r => r.Parts).Count();
        Spec.Assert(n == 3);
    }
    public static int NoFirst(List<int> xs) => xs.First(x => x > 2);
    public static int NoMax(List<int> xs) => xs.Max();
    public static void Wrong(List<int> xs)
    {
        Spec.Requires(xs.Count == 3 && xs[0] == 1 && xs[1] == 5 && xs[2] == 7);
        var ys = xs.Where(x => x > 2).Select(x => x + 1).ToList();
        Spec.Assert(ys.Count == 2 && ys[0] == 6 && ys[1] == 9);
    }
}");
            Verifies(r, "L.Values", "L.Flattened");
            // (the precondition is the definition's Spec.Requires, said in its words)
            Assert.Contains(r["L.NoFirst"].Diagnostics, d => d.Id == "CSV1001" && d.Message.Contains("Q.Count(Where(source, predicate)) > 0"));
            Assert.Contains(r["L.NoMax"].Diagnostics, d => d.Id == "CSV1001" && d.Message.Contains("Q.Count(source) > 0"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("L.Wrong"));
        }

        [Fact]
        public void AGroup_IsItsKeyAndItsElements()
        {
            // (GroupBy's definition: the groups in the order their keys first appear, each its key and the source's
            // elements of that key. A group is a value: the first one, each one of a loop, one a lambda is given)
            var r = Harness.Verify(Rows + @"public static class L
{
    public static void Keys(int[] a)
    {
        Spec.Requires(a.Length == 4 && a[0] == 2 && a[1] == 5 && a[2] == 2 && a[3] == 7);
        var n = a.GroupBy(x => x).Count(); Spec.Assert(n == 3);
        var keys = a.GroupBy(x => x).Select(g => g.Key).ToList(); Spec.Assert(keys.Count == 3 && keys[0] == 2 && keys[1] == 5);
    }
    public static void Sizes(int[] a)
    {
        Spec.Requires(a.Length == 4 && a[0] == 2 && a[1] == 5 && a[2] == 2 && a[3] == 7);
        var sizes = a.GroupBy(x => x).Select(g => g.Count()).ToList(); Spec.Assert(sizes.Count == 3 && sizes[0] == 2 && sizes[1] == 1);
    }
    public static void Sums(int[] a)
    {
        Spec.Requires(a.Length == 4 && a[0] == 2 && a[1] == 5 && a[2] == 2 && a[3] == 7);
        var sums = a.GroupBy(x => x, (k, g) => g.Sum()).ToList(); Spec.Assert(sums[0] == 4);
    }
    public static void Doubled(int[] a)
    {
        Spec.Requires(a.Length == 4 && a[0] == 2 && a[1] == 5 && a[2] == 2 && a[3] == 7);
        var doubled = a.GroupBy(x => x, x => x * 2).Select(g => g.First()).ToList(); Spec.Assert(doubled[1] == 10);
    }
    public static void AsValues(int[] a)
    {
        Spec.Requires(a.Length == 3 && a[0] == 6 && a[1] == 3 && a[2] == 6);
        var first = a.GroupBy(x => x).First();
        var size = first.Count();
        Spec.Assert(first.Key == 6 && size == 2);
        foreach (var g in a.GroupBy(x => x % 3))
            foreach (var x in g) Spec.Assert(x % 3 == g.Key);
    }
    public static void Joined(int[] a, int[] b)
    {
        Spec.Requires(a.Length == 2 && b.Length == 3 && a[0] == 2 && a[1] == 9 && b[0] == 2 && b[1] == 5 && b[2] == 2);
        var counts = a.GroupJoin(b, x => x, y => y, (x, ys) => ys.Count()).ToList();
        Spec.Assert(counts.Count == 2 && counts[0] == 2 && counts[1] == 0);
        var n = (from x in a join y in b on x equals y into ys select ys.Count()).First();
        Spec.Assert(n == 2);
    }
    // (rows that keep their matches: a sequence made for each, read where the row's part is)
    public static void Rows(int[] a, int[] b)
    {
        Spec.Requires(a.Length == 2 && b.Length == 3 && a[0] == 2 && a[1] == 9 && b[0] == 2 && b[1] == 5 && b[2] == 2);
        var rows = a.GroupJoin(b, x => x, y => y, (x, ys) => new { x, ys }).ToList();
        var n = rows[0].ys.Count();
        Spec.Assert(rows.Count == 2 && n == 2);
        foreach (var row in from x in a join y in b on x equals y into ys select new { x, ys })
            foreach (var y in row.ys) Spec.Assert(y == row.x);
    }
    public static void Wrong(int[] a)
    {
        Spec.Requires(a.Length == 3 && a[0] == 2 && a[1] == 2 && a[2] == 5);
        var sizes = a.GroupBy(x => x).Select(g => g.Count()).ToList();
        Spec.Assert(sizes[0] == 1);
    }
    public static void WrongKey(int[] a)
    {
        Spec.Requires(a.Length == 3 && a[0] == 6 && a[1] == 3 && a[2] == 6);
        var first = a.GroupBy(x => x).First();
        Spec.Assert(first.Key == 3);
    }
}");
            Verifies(r, "L.Keys", "L.Sizes", "L.Sums", "L.Doubled", "L.AsValues", "L.Joined", "L.Rows");
            Assert.Equal(new[] { "CSV1004" }, r.Errors("L.Wrong"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("L.WrongKey"));
        }

        [Fact]
        public void ALambdaGivenAGroup_IsCheckedOnTheGroupsItIsGiven()
        {
            // (a group is never empty, and its key is what the key selector gave: First of it has an element, a
            // division by its key is by what the elements' keys are known to be, its sum is of those elements)
            var r = Harness.Verify(Rows + @"public static class L
{
    public static List<int> Firsts(int[] a) => a.GroupBy(x => x).Select(g => g.First()).ToList();
    public static List<int> Quotients(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null && rows[i].D > 0));
        return rows.GroupBy(r => r.D).Select(g => 100 / g.Key).ToList();
    }
    public static List<int> QuotientsAny(List<Row> rows) => rows.GroupBy(r => r.D).Select(g => 100 / g.Key).ToList();
    public static int Sum(int[] a) { Spec.Requires(a.Length == 3 && a[0] == 2 && a[1] == 2 && a[2] == 5); return a.GroupBy(x => x).Select(g => g.Sum()).First(); }
    public static int SumBy(int[] a) { Spec.Requires(a.Length == 3 && a[0] == 2 && a[1] == 2 && a[2] == 5); return a.GroupBy(x => x, (k, g) => g.Sum()).First(); }
    public static int Halved(int[] a) { Spec.Requires(a.Length == 2 && a[0] == 4 && a[1] == 4); return a.GroupBy(x => x, x => x * 2).First().First(); }
}");
            Verifies(r, "L.Firsts", "L.Quotients", "L.Sum", "L.SumBy", "L.Halved");
            LambdaFails(r, "CSV1009", "L.QuotientsAny");
        }

        [Fact]
        public void ACallInALambda_IsReadByItsDefinitionToo()
        {
            // (a member called on each element's own list: one comprehension for each element, read by the member's
            // definition; what it requires is the lambda's to show, of the elements the lambda is given)
            var r = Harness.Verify(Rows + @"public static class L
{
    public static void Counts(List<Row> rows)
    {
        Spec.Requires(rows.Count == 2 && rows[0] != null && rows[1] != null && rows[0].Parts.Count == 2 && rows[0].Parts[0] == 3 && rows[0].Parts[1] == 7 && rows[1].Parts.Count == 0);
        var big = rows.Select(r => r.Parts.Count(p => p > 5)).ToList();
        Spec.Assert(big.Count == 2 && big[0] == 1 && big[1] == 0);
        var any = rows.Where(r => r.Parts.Any(p => p > 5)).ToList();
        Spec.Assert(any.Count == 1);
    }
    public static List<int> Heads(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null));
        return rows.Where(r => r.Parts.Count > 0).Select(r => r.Parts.First()).ToList();
    }
    public static List<int> HeadsAny(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null));
        return rows.Select(r => r.Parts.First()).ToList();
    }
}");
            Verifies(r, "L.Counts", "L.Heads");
            LambdaFails(r, "CSV1001", "L.HeadsAny");
        }

        [Fact]
        public void AComprehensionForEachElement_IsOneMapOfBothIndices_AndItsFactsOneQuantifierOfBoth()
        {
            // (a count for each row: its running value is one map of the row, the index and the layer, declared so;
            // its recurrence is one quantifier of the three, the triggers the innermost one's)
            var file = System.IO.Path.Combine(System.IO.Path.GetTempPath(), "csverify-linq-" + System.Guid.NewGuid().ToString("N") + ".bpl");
            string text;
            try
            {
                var r = Engine.VerifySources(new[] { ("Test.cs", Harness.Usings + Rows + @"public static class L
{
    public static List<int> Counts(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null));
        return rows.Select(r => r.Parts.Count(p => p > 5)).ToList();
    }
}") }, new VerifierOptions { BoogieOut = file });
                Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
                Verifies(r, "L.Counts");
                text = System.IO.File.ReadAllText(file);
            }
            finally
            {
                System.IO.File.Delete(file);
            }
            var map = System.Text.RegularExpressions.Regex.Match(text, @"var (lq\$\d+): \[int,int,LayerType\]int;");
            Assert.True(map.Success, "no map of the row, the index and the layer");
            Assert.Contains($"(forall bv$0: int, bv$1: int, bv$2: LayerType :: {{ {map.Groups[1].Value}[bv$0, bv$1, $LS(bv$2)] }} ", text);
        }

        [Fact]
        public void ALambdaInALambda_ReadsWhatTheOuterOneWasGiven()
        {
            // (a comprehension made by a lambda, of each element, whose own lambda reads the outer one's parameter:
            // the inner lambda is checked on the outer element the filters before it kept, and its value is of it)
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public static class N
{
    public static List<int> Both(List<int> xs, List<int> ys) => xs.Where(x => x != 0).SelectMany(x => ys.Where(y => y != 0).Select(y => 100 / x + 100 / y)).ToList();
    public static List<int> Outer(List<int> xs, List<int> ys) => xs.SelectMany(x => ys.Where(y => y != 0).Select(y => 100 / x + 100 / y)).ToList();
    public static List<int> Inner(List<int> xs, List<int> ys) => xs.Where(x => x != 0).SelectMany(x => ys.Select(y => 100 / x + 100 / y)).ToList();
    public static void Values()
    {
        var xs = new List<int> { 1, 2 };
        var ys = new List<int> { 10, 20 };
        var r = xs.SelectMany(x => ys.Select(y => x * y)).ToList();
        Spec.Assert(r.Count == 4);
        Spec.Assert(r[0] == 10 && r[3] == 40);
    }
    public static void Wrong()
    {
        var xs = new List<int> { 1, 2 };
        var ys = new List<int> { 10, 20 };
        var r = xs.SelectMany(x => ys.Select(y => x * y)).ToList();
        Spec.Assert(r[3] == 20);
    }
    public static List<int> Counts(List<int> xs, List<int> ys) => xs.Where(x => x > 0).Select(x => ys.Count(y => y / x > 1)).ToList();
    public static List<int> CountsOfAny(List<int> xs, List<int> ys) => xs.Select(x => ys.Count(y => y / x > 1)).ToList();
}");
            Verifies(r, "N.Both", "N.Values", "N.Counts");
            LambdaFails(r, "CSV1009", "N.Outer");
            LambdaFails(r, "CSV1009", "N.Inner");
            LambdaFails(r, "CSV1009", "N.CountsOfAny");
            Assert.Equal(new[] { "CSV1004" }, r.Errors("N.Wrong"));
        }

        [Fact]
        public void ALambdaThatMakesAnObject_MakesOneOfEachElementItIsGiven()
        {
            // (in any member read by its definition: a new object of each element, each pair, each element of each
            // element; different, none there was before, with what the lambda gave it of that element)
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public sealed class Row { public int? N { get; set; } }
public sealed class Dto { public int V { get; set; } public int W { get; set; } }
public static class M
{
    public static List<Dto> AfterAFilter(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null));
        return rows.Where(r => r.N != null).Select(r => new Dto { V = r.N!.Value }).ToList();
    }
    public static List<Dto> OfAny(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null));
        return rows.Select(r => new Dto { V = r.N!.Value }).ToList();
    }
    public static void Values(List<int> xs, Dto old)
    {
        Spec.Requires(xs.Count == 2 && xs[0] == 3 && xs[1] == 7 && old.V == 5);
        var ds = xs.Select(x => new Dto { V = x, W = x + 1 }).ToList();
        Spec.Assert(ds.Count == 2 && ds[0] != null && ds[0].V == 3 && ds[1].W == 8);
        Spec.Assert(ds[0] != ds[1] && ds[0] != old && old.V == 5);
        var again = xs.Select(x => new Dto { V = x }).ToList();
        Spec.Assert(again[0] != ds[0]);
    }
    public static void Same(List<int> xs)
    {
        Spec.Requires(xs.Count == 2);
        var ds = xs.Select(x => new Dto { V = x }).ToList();
        Spec.Assert(ds[0] == ds[1]);
    }
    public static List<Dto> Zipped(List<int> xs, List<int> ys) => xs.Zip(ys, (x, y) => new Dto { V = x, W = y }).ToList();
    public static List<Dto> Joined(List<int> xs, List<int> ys) => xs.Join(ys, x => x, y => y, (x, y) => new Dto { V = x, W = y }).ToList();
    public static void OfEachOfEach()
    {
        var xs = new List<int> { 1, 2 };
        var ys = new List<int> { 10, 20 };
        var r = xs.SelectMany(x => ys.Select(y => new Dto { V = x, W = y })).ToList();
        Spec.Assert(r.Count == 4 && r[0] != null && r[3] != null);
        Spec.Assert(r[0].V == 1 && r[0].W == 10 && r[3].V == 2 && r[3].W == 20 && r[0] != r[3]);
    }
    public static int First(List<int> xs) { Spec.Requires(xs.Count > 0 && xs[0] == 4); Spec.Ensures<int>(v => v == 4); return xs.Select(x => new Dto { V = x }).First().V; }
}");
            Verifies(r, "M.AfterAFilter", "M.Values", "M.Zipped", "M.Joined", "M.OfEachOfEach", "M.First");
            LambdaFails(r, "CSV1013", "M.OfAny");
            Assert.Equal(new[] { "CSV1004" }, r.Errors("M.Same"));
        }

        [Theory]
        [InlineData(false)]
        [InlineData(true)]
        public void AnObjectALambdaMakes_OfAClassOfAReferencedProject_HasItsInitializersWhereItsSourceIsGiven(bool sources)
        {
            // (the class is another project's: with its sources (--project-reference) its initializers are read, in
            // their own compilation's files; of its assembly alone nothing is known of what its constructor does)
            var r = Harness.VerifyWithLibrary(@"using System.Collections.Generic;
namespace Lib
{
    public abstract class Named { public string Name { get; set; } = """"; }
    public sealed class Sack : Named
    {
        public int V { get; set; }
        public int Kind { get; set; } = 7;
        public List<int> Items { get; } = new();
    }
    public static class Maps { public static Sack ToSack(int x, int kind) => new Sack { V = x, Kind = kind }; }
}", @"using System.Collections.Generic;
using System.Linq;
using Lib;
public static class I
{
    public static void Made(List<int> xs)
    {
        Spec.Requires(xs.Count == 2 && xs[0] == 4);
        var sacks = xs.Select(x => new Sack { V = x }).ToList();
        Spec.Assert(sacks[0].V == 4);
        Spec.Assert(sacks[0].Kind == 7 && sacks[0].Name == """" && sacks[0].Items.Count == 0 && sacks[0].Items != sacks[1].Items);
    }
    public static void Mapped(List<int> xs, int kind)
    {
        Spec.Requires(xs.Count == 1 && xs[0] == 4);
        int k = kind;
        var sacks = xs.Select(x => Maps.ToSack(x, k)).ToList();
        Spec.Assert(sacks[0].V == 4 && sacks[0].Kind == kind && sacks[0].Name == """");
    }
}", sources);
            if (sources)
            {
                Verifies(r, "I.Made", "I.Mapped");
            }
            else
            {
                Assert.NotEmpty(r.Errors("I.Made"));
            }
        }

        [Fact]
        public void AnObjectALambdaMakes_HasWhatItsClassesInitializersGiveIt()
        {
            // (a constructor nobody wrote runs its class's initializers, and its base's: a member the object's
            // initializer doesn't set is its own initializer's value, where that is a function, else its default. An
            // initializer that makes an object makes one of each: a class of the program's as the lambda's own is
            // made, a library's collection by its constructor's contract. A class whose base's constructor has a
            // body, or whose initializer calls what writes, isn't read so: the lambda is some code, and nothing is
            // known of what it gives or leaves)
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public class Tagged { public int Kind { get; set; } = 3; public string Name { get; set; } = """"; }
public sealed class Item : Tagged { public int V { get; set; } public int Weight { get; set; } = 2 * 5; public int W { get; set; } private readonly object gate = new object(); }
public sealed class Bag { public int V { get; set; } public List<int> Items { get; } = new List<int>(); }
public sealed class Part { public int N { get; set; } public int Kind { get; set; } = 7; }
public sealed class Crate
{
    public int V { get; set; }
    public Part Part { get; set; } = new Part();
    public HashSet<int> Seen { get; } = new HashSet<int>();
    public List<int> More { get; set; } = [];
    public List<int> Sized { get; set; } = new List<int>(4);
}
public static class Clock { public static int Ticks; public static int Next() { Spec.Modifies(ObjSet.Empty); Ticks = 1; return 1; } }
public sealed class Stamped { public int V { get; set; } public int At { get; } = Clock.Next(); }
public class Counted { public static int Made; public Counted() { Made = 1; } }
public sealed class Tally : Counted { public int V { get; set; } }
public static class I
{
    public static void Values(List<int> xs)
    {
        Spec.Requires(xs.Count == 2 && xs[0] == 4);
        var items = xs.Select(x => new Item { V = x }).ToList();
        Spec.Assert(items[0].V == 4 && items[0].Kind == 3 && items[1].Weight == 10 && items[1].W == 0 && items[0].Name != null);
    }
    public static void Set(List<int> xs)
    {
        Spec.Requires(xs.Count == 1);
        var items = xs.Select(x => new Item { V = x, Kind = 8 }).ToList();
        Spec.Assert(items[0].Kind == 8 && items[0].Weight == 10);
    }
    public static void NotItsDefault(List<int> xs)
    {
        Spec.Requires(xs.Count == 1);
        var items = xs.Select(x => new Item { V = x }).ToList();
        Spec.Assert(items[0].Kind == 0);
    }
    public static int First(List<int> xs) { Spec.Requires(xs.Count > 0); Spec.Ensures<int>(v => v == 3); return xs.Select(x => new Item { V = x }).First().Kind; }
    public static void MakesMore(List<int> xs, List<int> old)
    {
        Spec.Requires(xs.Count == 2 && xs[0] == 4);
        var bags = xs.Select(x => new Bag { V = x }).ToList();
        Spec.Assert(bags[0].V == 4 && bags[0].Items != null && bags[0].Items.Count == 0);
        Spec.Assert(bags[0].Items != bags[1].Items && bags[0].Items != old);
    }
    public static void OneList(List<int> xs)
    {
        Spec.Requires(xs.Count == 2);
        var bags = xs.Select(x => new Bag { V = x }).ToList();
        Spec.Assert(bags[0].Items == bags[1].Items);
    }
    public static void Inside(List<int> xs)
    {
        Spec.Requires(xs.Count == 2 && xs[1] == 6);
        var crates = xs.Select(x => new Crate { V = x }).ToList();
        var c = crates[1];
        Spec.Assert(c.V == 6 && c.Part != null && c.Part.Kind == 7 && c.Part.N == 0 && c.Part != crates[0].Part);
        Spec.Assert(c.Seen != null && !c.Seen.Contains(3) && c.More != null && c.More.Count == 0 && c.Sized.Count == 0);
    }
    public static void Written(List<int> xs)
    {
        Spec.Requires(xs.Count == 1 && xs[0] == 2);
        var crates = xs.Select(x => new Crate { V = x, Part = new Part { N = x + 1 } }).ToList();
        Spec.Assert(crates[0].Part.N == 3 && crates[0].Part.Kind == 7);
    }
    public static void CallsWhatWrites(List<int> xs)
    {
        Spec.Requires(xs.Count == 1);
        int ticks = Clock.Ticks;
        var ss = xs.Select(x => new Stamped { V = x }).ToList();
        Spec.Assert(Clock.Ticks == ticks);
    }
    public static void RunsABody(List<int> xs)
    {
        Spec.Requires(xs.Count == 1);
        int made = Counted.Made;
        var ts = xs.Select(x => new Tally { V = x }).ToList();
        Spec.Assert(Counted.Made == made);
    }
}");
            Verifies(r, "I.Values", "I.Set", "I.First", "I.MakesMore", "I.Inside", "I.Written");
            Assert.Equal(new[] { "CSV1004" }, r.Errors("I.NotItsDefault"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("I.OneList"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("I.RunsABody"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("I.CallsWhatWrites"));
        }

        [Fact]
        public void AnOuterJoinsLambda_IsCheckedOnThePairsItIsGiven()
        {
            // (LeftJoin's and RightJoin's definitions: each element with its matches, or with default where it has
            // none. The result selector is given both kinds of pair, and must take the default)
            var r = Harness.Verify(Rows + @"public static class L
{
    public static int Left(List<Row> rows, List<Tag> tags)
    {
        Spec.Requires(Spec.Forall(0, tags.Count, i => tags[i] != null && tags[i].W > 0));
        return rows.LeftJoin(tags, r => r.D, t => t.Id, (r, t) => t == null ? 0 : r.D / t.W).Count();
    }
    public static int LeftAny(List<Row> rows, List<Tag> tags) => rows.LeftJoin(tags, r => r.D, t => t.Id, (r, t) => t == null ? 0 : r.D / t.W).Count();
    public static int LeftNoMatch(List<Row> rows, List<Tag> tags) => rows.LeftJoin(tags, r => r.D, t => t.Id, (r, t) => t!.W).Count();
    public static int Right(List<Row> rows, List<Tag> tags)
    {
        Spec.Requires(Spec.Forall(0, tags.Count, i => tags[i] != null && tags[i].W > 0));
        return rows.RightJoin(tags, r => r.D, t => t.Id, (r, t) => r == null ? 0 : r.D / t.W).Count();
    }
    public static void Counted(int[] ids, int[] owners)
    {
        Spec.Requires(ids.Length == 2 && ids[0] == 1 && ids[1] == 2 && owners.Length == 2 && owners[0] == 2 && owners[1] == 2);
        var n = ids.LeftJoin(owners, i => i, o => o, (i, o) => i).Count(); Spec.Assert(n == 3);
        var m = ids.RightJoin(owners, i => i, o => o, (i, o) => o).Count(); Spec.Assert(m == 2);
    }
}");
            Verifies(r, "L.Left", "L.Right", "L.Counted");
            LambdaFails(r, "CSV1009", "L.LeftAny");
            LambdaFails(r, "CSV1013", "L.LeftNoMatch");
        }

        [Fact]
        public void AnOperatorOfThePrograms_IsItsOwnDefinition()
        {
            // (a [Comprehensions] class's members are functions, as Dafny's: read where they are called, as LINQ's
            // are, generic or not; a lambda they are given is checked on what they apply it to there)
            var r = Harness.Verify(@"using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify;
public sealed class Row { public int D { get; set; } public List<int> Parts { get; set; } = new(); }
[Comprehensions]
public static class Ops
{
    // operators of the program's, each its own definition
    public static IEnumerable<R> Each<T, R>(this IEnumerable<T> xs, Func<T, R> f) => Q.For(xs, x => Q.Yield(f(x)));
    public static IEnumerable<T> Keep<T>(this IEnumerable<T> xs, Func<T, bool> p) => Q.For(xs, x => Q.If(p(x), Q.Yield(x)));
    public static IEnumerable<R> KeepThen<T, R>(this IEnumerable<T> xs, Func<T, bool> p, Func<T, R> f) => xs.Keep(p).Each(f);
    public static IEnumerable<R> ByLinq<T, R>(this IEnumerable<T> xs, Func<T, bool> p, Func<T, R> f) => xs.Where(p).Select(f);
    public static int HowMany<T>(this IEnumerable<T> xs, Func<T, bool> p) => Q.Count(Q.For(xs, x => Q.If(p(x), Q.Yield(x))));
    public static T Nth<T>(this IEnumerable<T> xs, int n)
    {
        Spec.Requires(0 <= n && n < Q.Count(xs));
        return Q.At(xs, n);
    }
}
public static class Use
{
    public static List<int> Divided(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null && rows[i].D > 0));
        return rows.Each(r => 10 / r.D).ToList();
    }
    public static List<int> DividedAny(List<Row> rows) => rows.Each(r => 10 / r.D).ToList();
    public static List<int> Kept(List<Row> rows) => rows.Keep(r => r.D != 0).Each(r => 10 / r.D).ToList();
    public static List<int> KeptThen(List<Row> rows) => rows.KeepThen(r => r.D != 0, r => 10 / r.D).ToList();
    public static List<int> KeptByLinq(List<Row> rows) => rows.ByLinq(r => r.D != 0, r => 10 / r.D).ToList();
    public static List<int> Mixed(List<Row> rows) => rows.Where(r => r.D != 0).Each(r => 10 / r.D).Keep(x => x > 1).Select(x => 100 / x).ToList();
    public static void Values(List<int> xs)
    {
        Spec.Requires(xs.Count == 3 && xs[0] == 3 && xs[1] == 1 && xs[2] == 5);
        var ys = xs.Keep(x => x > 2).Each(x => x + 1).ToList();
        Spec.Assert(ys.Count == 2 && ys[0] == 4 && ys[1] == 6);
        var n = xs.HowMany(x => x > 2);
        var last = xs.Nth(2);
        Spec.Assert(n == 2 && last == 5);
    }
    public static int NoNth(List<int> xs) => xs.Nth(3);
}
");
            Verifies(r, "Ops.Each", "Ops.Keep", "Ops.KeepThen", "Ops.ByLinq", "Ops.HowMany", "Ops.Nth",
                "Use.Divided", "Use.Kept", "Use.KeptThen", "Use.KeptByLinq", "Use.Mixed", "Use.Values");
            LambdaFails(r, "CSV1009", "Use.DividedAny");
            Assert.Contains(r["Use.NoNth"].Diagnostics, d => d.Id == "CSV1001" && d.Message.Contains("0 <= n && n < Q.Count(xs)"));
        }

        [Fact]
        public void AComprehensionADefinitionNamesTwice_IsOne()
        {
            // (FindIndex counts a filter and takes its first; DistinctBy counts its source, reads it and selects its
            // keys: each is one sequence, read once, so what is known of it where it is counted is known where it is read)
            var r = Harness.Verify(@"using System;
using System.Collections.Generic;
using System.Linq;
public readonly record struct PartId(Guid Value);
public sealed record Part(PartId Id, int N);
public sealed record Place(string Code, bool Open, int N);
public sealed class Box
{
    private readonly List<Part> parts = new();
    private readonly List<int> numbers = new();
    private int IndexOf(PartId id)
    {
        Spec.Ensures<int>(r => r == -1 || (0 <= r && r < parts.Count));
        return parts.FindIndex(x => x.Id == id);
    }
    private int IndexOfNumber(int n)
    {
        Spec.Ensures<int>(r => r == -1 || (0 <= r && r < numbers.Count));
        return numbers.FindIndex(x => x == n);
    }
}
public static class T
{
    public static Dictionary<string, Place> ByCode(List<Place> ps) => ps.Where(c => c.Open).DistinctBy(c => c.Code).ToDictionary(c => c.Code);
    public static Dictionary<int, Place> ByNumber(List<Place> ps) => ps.Where(c => c.Open).DistinctBy(c => c.N).ToDictionary(c => c.N);
    public static Dictionary<int, Place> NotDistinct(List<Place> ps) => ps.Where(c => c.Open).ToDictionary(c => c.N);
}");
            Verifies(r, "Box.IndexOf", "Box.IndexOfNumber", "T.ByCode", "T.ByNumber");
            Assert.Equal(new[] { "CSV1001" }, r.Errors("T.NotDistinct"));
        }

        [Fact]
        public void ADefinitionThatOnlySaysWhereItThrows_IsReadToo()
        {
            // (ToDictionary's definition is its precondition, the dictionary a library's value: its lambdas are applied
            // by it, so checked on what a filter kept; the precondition is the definition's own)
            var r = Harness.Verify(@"using System;
using System.Collections.Generic;
using System.Linq;
public sealed class Row { public int D { get; set; } public int N { get; set; } }
public static class T
{
    public static Dictionary<int, Row> Filtered(List<Row> rows) => rows.Where(r => r.D != 0).DistinctBy(r => 100 / r.D).ToDictionary(r => 100 / r.D);
    public static Dictionary<int, int> WithElement(List<Row> rows) => rows.Where(r => r.D != 0).DistinctBy(r => r.N).ToDictionary(r => r.N, r => 100 / r.D);
    public static Dictionary<int, Row> NotDistinct(List<Row> rows) => rows.Where(r => r.D != 0).ToDictionary(r => 100 / r.D);
    public static Dictionary<int, int> AnyElement(List<Row> rows) => rows.DistinctBy(r => r.N).ToDictionary(r => r.N, r => 100 / r.D);
    public static int Count(List<Row> rows) { var d = rows.DistinctBy(r => r.N).ToDictionary(r => r.N); return d.Count; }
}");
            Verifies(r, "T.Filtered", "T.WithElement", "T.Count");
            Assert.Contains(r["T.NotDistinct"].Diagnostics, d => d.Id == "CSV1001" && d.Message.Contains("Q.Unseen(Select(source, keySelector), i)"));
            LambdaFails(r, "CSV1009", "T.AnyElement");
        }

        [Fact]
        public void WhatAQueryGives_HoldsNoNullWhereItsTypeSaysSo()
        {
            // (an array's elements may be null whatever its type says: checked where they become a sequence's, or a dictionary's values)
            var r = Harness.Verify(@"#nullable enable
using System.Collections.Generic;
using System.Linq;
public static class T
{
    public static void Values() { var xs = new[] { ""a"", ""bb"" }; var d = xs.ToDictionary(x => x); foreach (var v in d.Values) { int k = v.Length; } }
    public static void Lengths() { var xs = new[] { ""a"", ""bb"" }; var d = xs.ToDictionary(x => x, x => x.Length); int n = d.Count; }
    public static IEnumerable<string> Mapped() { var xs = new[] { ""a"", ""bb"" }; return xs.Select(x => x); }
    public static IEnumerable<string> Constant() { var xs = new[] { 1, 2 }; return xs.Select(x => ""a""); }
    public static void NullValues() { var xs = new string[1]; var d = xs.ToDictionary(x => 1); foreach (var v in d.Values) { int k = v.Length; } }
    public static void NullSelected() { var xs = new string[1]; var d = xs.ToDictionary(x => 1, x => x); int n = d.Count; }
    public static IEnumerable<string> NullMapped() { var xs = new string[2]; return xs.Select(x => x); }
}");
            Verifies(r, "T.Values", "T.Lengths", "T.Mapped", "T.Constant");
            Assert.Equal(new[] { "CSV1014" }, r.Errors("T.NullValues"));
            Assert.Equal(new[] { "CSV1014" }, r.Errors("T.NullSelected"));
            Assert.Equal(new[] { "CSV1014" }, r.Errors("T.NullMapped"));
        }

        [Fact]
        public void ASequenceMadeOfNoSource_IsItsDefinitionToo()
        {
            // (Range, Repeat and Empty have no source; Order's key is its definition's own lambda, x => x)
            var r = Harness.Verify(@"using System;
using System.Collections.Generic;
using System.Linq;
public static class T
{
    public static void Made(int n)
    {
        Spec.Requires(0 <= n && n < 100);
        var range = Enumerable.Range(5, n).ToList();
        Spec.Assert(range.Count == n && Spec.Forall(0, n, i => range[i] == 5 + i));
        var same = Enumerable.Repeat(7, n).ToList();
        Spec.Assert(Spec.Forall(0, same.Count, i => same[i] == 7));
        var none = Enumerable.Empty<int>().ToList();
        Spec.Assert(none.Count == 0);
        var even = Enumerable.Range(0, n).Select(i => i * 2).Where(x => x > 3).ToList();
        Spec.Assert(Spec.Forall(0, even.Count, i => even[i] > 3));
    }
    public static List<int> AnyCount(int n) => Enumerable.Range(0, n).ToList();
    public static void Ordered(List<int> xs)
    {
        var up = xs.Order().ToList();
        Spec.Assert(up.Count == xs.Count && Spec.Forall(0, up.Count - 1, i => up[i] <= up[i + 1]));
        var down = xs.OrderDescending().ToList();
        Spec.Assert(Spec.Forall(0, down.Count - 1, i => down[i] >= down[i + 1]));
    }
    public static void OrderedWrong(List<int> xs)
    {
        var up = xs.Order().ToList();
        Spec.Assert(Spec.Forall(0, up.Count - 1, i => up[i] < up[i + 1]));
    }
}");
            Verifies(r, "T.Made", "T.Ordered");
            Assert.Contains(r["T.AnyCount"].Diagnostics, d => d.Id == "CSV1001" && d.Message.Contains("count >= 0"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("T.OrderedWrong"));
        }

        [Fact]
        public void ALambdaThatAsksACollection_OrHasAPrecondition_IsAFunctionOfItsArguments()
        {
            // (a set's Contains is a function of the set and the value; a lambda's Spec.Requires is checked of each
            // element the definition applies it to)
            var r = Harness.Verify(@"using System;
using System.Collections.Generic;
using System.Linq;
public static class T
{
    public static void Known(List<int> xs, HashSet<int> known, Dictionary<int, string> names)
    {
        var kept = xs.Where(x => known.Contains(x)).ToList();
        Spec.Assert(Spec.Forall(0, kept.Count, i => known.Contains(kept[i])));
        var named = xs.Where(x => names.ContainsKey(x)).ToList();
        Spec.Assert(Spec.Forall(0, named.Count, i => names.ContainsKey(named[i])));
    }
    public static void KnownWrong(List<int> xs, HashSet<int> known)
    {
        var kept = xs.Where(x => known.Contains(x)).ToList();
        Spec.Assert(Spec.Forall(0, kept.Count, i => !known.Contains(kept[i])));
    }
    public static List<int> Positive(List<int> xs)
    {
        Spec.Requires(Spec.Forall(0, xs.Count, i => xs[i] > 0));
        return xs.Select(x => { Spec.Requires(x > 0); return 10 / x; }).ToList();
    }
    public static List<int> Filtered(List<int> xs) => xs.Where(x => x > 0).Select(x => { Spec.Requires(x > 0); return 10 / x; }).ToList();
    public static List<int> Any(List<int> xs) => xs.Select(x => { Spec.Requires(x > 0); return 10 / x; }).ToList();
}");
            Verifies(r, "T.Known", "T.Positive", "T.Filtered");
            Assert.Equal(new[] { "CSV1004" }, r.Errors("T.KnownWrong"));
            Assert.Contains(r["T.Any"].Diagnostics, d => d.Id == "CSV1001" && d.Message.Contains("precondition 'x > 0' of the lambda"));
        }

        [Fact]
        public void ALambdaOfAQueryKeptAsAValue_IsGivenWhatTheStagesBeforeItKept()
        {
            // (verified on its own, but its element is one its source gives: it met the filters before it, just before
            // and in this state, and is what a map before it gave. Past a sort the program may have run in between:
            // only what is of the element alone is still known, not what reads memory or a captured variable)
            var r = Harness.Verify(@"
#nullable enable
using System.Collections.Generic;
using System.Linq;
public sealed class Owner { public string Name = """"; }
public sealed class Thing { public Owner? Owner; public int Size; }
public static class T
{
    public static IEnumerable<string> Names(List<Thing> things)
    {
        Spec.Requires(Spec.Forall(0, things.Count, i => things[i] != null));
        return things.Where(t => t.Owner != null).Select(t => t.Owner.Name);
    }
    public static IEnumerable<int> Ratios(int[] a) => a.Where(x => x != 0).Select(x => 10 / x);
    public static IEnumerable<int> Skipped(int[] a) => a.Where(x => x != 0).Skip(1).Select(x => 10 / x);
    public static IEnumerable<int> Mapped(Thing[] a) => a.Where(t => t != null).Select(t => t.Size).Where(s => s != 0).Select(s => 10 / s);
    public static IEnumerable<int> Captured(int[] a, int k) => a.Where(x => x > k).Select(x => 10 / (x > k ? 1 : 0));
    public static IEnumerable<int> Sorted(int[] a) => a.Where(x => x != 0).OrderBy(x => x).Select(x => 10 / x);
    public static IEnumerable<string> SortedNames(List<Thing> things)
    {
        Spec.Requires(Spec.Forall(0, things.Count, i => things[i] != null));
        return things.Where(t => t.Owner != null).OrderBy(t => t.Size).Select(t => t.Owner.Name);
    }
    public static IEnumerable<int> CapturedSorted(int[] a, int k) => a.Where(x => x > k).OrderBy(x => x).Select(x => 10 / (x > k ? 1 : 0));
    public static IEnumerable<int> Other(int[] a) => a.Where(x => x != 1).Select(x => 10 / x);
    public static IEnumerable<int> After(int[] a) => a.Select(x => 10 / x).Where(y => y != 0);
}");
            Verifies(r, "T.Names", "T.Ratios", "T.Skipped", "T.Mapped", "T.Captured", "T.Sorted");
            LambdaFails(r, "CSV1013", "T.SortedNames");
            LambdaFails(r, "CSV1009", "T.CapturedSorted", "T.Other", "T.After");
        }

        [Fact]
        public void ALambdaVerifiedOnItsOwn_KnowsItsIndex_AndAFoldsStepItsElement()
        {
            // (the index an operator gives is from 0 and below int.MaxValue; a filter of the element and its index held
            // of the element at some index; a fold's step is given an element of its source, its accumulator anything)
            var r = Harness.Verify(@"
using System.Collections.Generic;
using System.Linq;
public static class T
{
    public static IEnumerable<int> Counted(int[] a) => a.Select((x, i) => 10 / (i + 1));
    public static IEnumerable<int> Indexed(int[] a) => a.Where((x, i) => x != 0 && i > 0).Select(x => 10 / x);
    public static IEnumerable<int> Applied(int[] a) => a.Where(x => x != 0).Select((x, i) => 10 / x);
    public static Func<int> Fold(int[] a) => () => a.Where(x => x != 0).Aggregate(100, (acc, x) => acc / x);
    public static IEnumerable<int> ByIndex(int[] a) => a.Select((x, i) => 10 / i);
    public static IEnumerable<int> OtherIndex(int[] a) => a.Where((x, i) => x != i).Select(x => 10 / x);
    public static Func<int> Accumulator(int[] a) => () => a.Where(x => x != 0).Aggregate(100, (acc, x) => x / acc);
}");
            Verifies(r, "T.Counted", "T.Indexed", "T.Applied", "T.Fold");
            LambdaFails(r, "CSV1009", "T.ByIndex", "T.OtherIndex");
            Assert.Contains(r.Methods, m => m.Name.StartsWith("T.Accumulator.<lambda") && m.Diagnostics.Any(d => d.IsError && d.Id == "CSV1009"));
        }

        [Fact]
        public void ASequenceAnotherMethodGave_IsSomeElements()
        {
            // (a sequence that is a value, not a query read here: a call's result, a field's, a property's. Of its
            // type's elements, how many and which not known)
            var r = Harness.Verify(@"
using System.Collections.Generic;
using System.Linq;
public sealed class Box { public IEnumerable<int> Items = new List<int>(); public IEnumerable<int> Kept { get; set; } = new int[0]; }
public static class T
{
    public static IEnumerable<int> Sorted(int[] a) => a.OrderBy(x => x);
    public static int Count(int[] a) { Spec.Ensures<int>(r => r >= 0); return Sorted(a).Count(); }
    public static int Small(int[] a) => Sorted(a).Where(x => x > 0 && x < 10).Select(x => x + 1).Count();
    public static bool Any(Box b) => b.Items.Any(x => x > 3) || b.Kept.Any();
    public static int Each(int[] a) { int n = 0; foreach (var x in Sorted(a)) { if (n < 100) n++; } return n; }
    public static List<int> Listed(int[] a) => Sorted(a).ToList();
    public static int First(int[] a) => Sorted(a).First();
    public static int All(int[] a) { Spec.Ensures<int>(r => r == a.Length); return Sorted(a).Count(); }
}");
            Verifies(r, "T.Sorted", "T.Count", "T.Small", "T.Any", "T.Each", "T.Listed");
            Assert.Equal(new[] { "CSV1001" }, r.Errors("T.First"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("T.All"));
        }

        [Fact]
        public void ASortKeptAsAValue_IsASequence()
        {
            // (a sort's IOrderedEnumerable is an IEnumerable: returned as either, its key's lambda verified on its own)
            var r = Harness.Verify(@"
using System.Collections.Generic;
using System.Linq;
public static class T
{
    public static IEnumerable<int> Sorted(int[] a) => a.OrderBy(x => x);
    public static IOrderedEnumerable<int> Typed(int[] a) => a.OrderByDescending(x => x);
    public static IEnumerable<int> Twice(int[] a) => a.OrderBy(x => x % 2).ThenBy(x => x);
    public static IEnumerable<int> Keys(int[] a) => a.Where(x => x != 0).OrderBy(x => 10 / x);
    public static IEnumerable<int> Bad(int[] a) => a.OrderBy(x => 10 / x);
}");
            Verifies(r, "T.Sorted", "T.Typed", "T.Twice", "T.Keys");
            LambdaFails(r, "CSV1009", "T.Bad");
        }

        [Fact]
        public void AQueryKeptAsAValue_RunsItsLambdasLater_OnAnyElement()
        {
            // (a query returned is enumerated by its caller, when the array may hold anything: its lambda is verified on
            // its own, and one enumerated here after the array changed is given what the array holds then)
            var r = Harness.Verify(@"using System;
using System.Collections.Generic;
using System.Linq;
public static class T
{
    public static IEnumerable<int> Kept(int[] a)
    {
        Spec.Requires(Spec.Forall(0, a.Length, i => a[i] != 0));
        return a.Select(x => 10 / x);
    }
    public static IEnumerable<int> Total(int[] a) => a.Select(x => x == 0 ? 0 : 10 / x);
    public static IEnumerable<int> WithPrecondition(int[] a)
    {
        Spec.Requires(Spec.Forall(0, a.Length, i => a[i] != 0));
        return a.Select(x => { Spec.Requires(x != 0); return 10 / x; });
    }
    public static List<int> Here(int[] a)
    {
        Spec.Requires(Spec.Forall(0, a.Length, i => a[i] != 0));
        return a.Select(x => 10 / x).ToList();
    }
    public static List<int> Changed(int[] a)
    {
        Spec.Requires(a.Length > 0 && Spec.Forall(0, a.Length, i => a[i] != 0));
        var q = a.Select(x => 10 / x);
        a[0] = 0;
        return q.ToList();
    }
}");
            Verifies(r, "T.Total", "T.Here");
            LambdaFails(r, "CSV1009", "T.Kept");
            Assert.Contains("CSV1029", r.Errors("T.WithPrecondition"));
            Assert.True(r.Errors("T.Changed").Length > 0 || r.Methods.Any(m => m.Name.StartsWith("T.Changed.<lambda") && m.Diagnostics.Any(d => d.IsError)), r.Explain("T.Changed"));
        }

        [Fact]
        public void OverASequenceWrittenOut_AQueryIsComputed()
        {
            // (Dafny's literals: a function applied to a sequence display unfolds without fuel. A running value is a
            // function of the index, and unfolds whole up to an index that is a literal: the length of an array's or
            // a collection's initializer, of a string, of a sequence a contract gives the length of)
            var r = Harness.Verify(@"using System;
using System.Collections.Generic;
using System.Linq;
public static class T
{
    public static int Array() { Spec.Ensures<int>(r => r == 78); var a = new[] { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12 }; return a.Sum(); }
    public static int List() { Spec.Ensures<int>(r => r == 4); var xs = new List<int> { 1, 2, 3, 4, 5, 6, 7, 8 }; return xs.Count(x => x > 4); }
    public static int Filtered() { Spec.Ensures<int>(r => r == 26); var xs = new List<int> { 1, 2, 3, 4, 5, 6, 7, 8 }; return xs.Where(x => x > 4).Sum(); }
    public static int Folded() { Spec.Ensures<int>(r => r == 8); var a = new[] { 1, 2, 3, 4, 5, 6, 7, 8 }; return a.Aggregate(0, (p, x) => p > x ? p : x); }
    public static int Mapped() { Spec.Ensures<int>(r => r == 72); var a = new[] { 1, 2, 3, 4, 5, 6, 7, 8 }; return a.Select(x => x * 2).Sum(); }
    public static int Prefix() { Spec.Ensures<int>(r => r == 15); var a = new[] { 1, 2, 3, 4, 5, 6, 7, 8 }; return a.Take(5).Sum(); }
    public static int Text() { Spec.Ensures<int>(r => r == 2); return ""hello"".Count(c => c == 'l'); }
    public static int Each() { Spec.Ensures<int>(r => r == 4); var a = new[] { 1, 2, 3, 4 }; var b = new[] { 2, 3, 4, 5 }; return a.Select(x => b.Count(y => y > x)).Count(c => c >= 1); }
    public static int Pairs() { Spec.Ensures<int>(r => r == 3); var a = new[] { 1, 2, 3 }; var b = new[] { 2, 2, 3, 5 }; return a.Join(b, x => x, y => y, (x, y) => x).Count(); }
    public static int Different() { Spec.Ensures<int>(r => r == 4); var a = new[] { 1, 2, 2, 3, 3, 3, 4, 1, 2, 4 }; return a.Distinct().Count(); }
    public static int Given(int[] a)
    {
        Spec.Requires(a.Length == 7 && Spec.Forall(0, 7, i => a[i] == i));
        Spec.Ensures<int>(r => r == 21);
        return a.Sum();
    }
    public static int Wrong() { Spec.Ensures<int>(r => r == 77); var a = new[] { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12 }; return a.Sum(); }
    public static int WrongDifferent() { Spec.Ensures<int>(r => r == 5); var a = new[] { 1, 2, 2, 3, 3, 3, 4, 1, 2, 4 }; return a.Distinct().Count(); }
    // (no length known: as far as its layers go, two steps)
    public static int Unknown(int[] a)
    {
        Spec.Requires(a.Length >= 7 && Spec.Forall(0, a.Length, i => a[i] == 1));
        Spec.Ensures<int>(r => r >= 7);
        return a.Sum();
    }
}");
            Verifies(r, "T.Array", "T.List", "T.Filtered", "T.Folded", "T.Mapped", "T.Prefix", "T.Text", "T.Each", "T.Pairs", "T.Different", "T.Given");
            Assert.Equal(new[] { "CSV1002" }, r.Errors("T.Wrong"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("T.WrongDifferent"));
            Assert.Contains("CSV1002", r.Errors("T.Unknown"));
        }

        [Fact]
        public void ACallTheVerifierHasTheMeaningOf_KeepsItInALambda()
        {
            // (Math's Min, Max and Abs, a string's Equals and the floats' members have no contract: they are built in,
            // and a lambda's library call with no contract is a value not known; these are not that)
            var r = Harness.Verify(@"
using System.Linq;
public static class T
{
    public static int Largest() { Spec.Ensures<int>(r => r == 7); var a = new[] { 3, 7, 5 }; return a.Aggregate(0, (p, x) => Math.Max(p, x)); }
    public static int Smallest() { Spec.Ensures<int>(r => r == 3); var a = new[] { 3, 7, 5 }; return a.Aggregate(9, (p, x) => Math.Min(p, x)); }
    public static int Magnitude() { Spec.Ensures<int>(r => r == 3); var a = new[] { -3, 7 }; return a.Select(x => Math.Abs(x)).First(); }
    public static int Large() { Spec.Ensures<int>(r => r == 1); var a = new[] { -3, 7 }; return a.Count(x => Math.Abs(x) > 5); }
    public static bool Same() { Spec.Ensures<bool>(r => r); var a = new[] { ""a"", ""b"" }; return a.Select(s => string.Equals(s, ""a"")).First(); }
    public static double Positive() { Spec.Ensures<double>(r => r == 3.0); var a = new[] { -3.0, 7.0 }; return a.Select(x => Math.Abs(x)).First(); }
    public static int Wrong() { Spec.Ensures<int>(r => r == 8); var a = new[] { 3, 7, 5 }; return a.Aggregate(0, (p, x) => Math.Max(p, x)); }
}");
            Verifies(r, "T.Largest", "T.Smallest", "T.Magnitude", "T.Large", "T.Same", "T.Positive");
            Assert.Equal(new[] { "CSV1002" }, r.Errors("T.Wrong"));
        }

        [Fact]
        public void AProofOfARunningCountOrSumThatFails_Ends()
        {
            // (a filter's count and a sum's partial sums are running values with fuel, as Dafny's recursive functions:
            // what can't be shown of them is reported, not searched for until the time is up)
            var r = Harness.Verify(@"using System;
using System.Collections.Generic;
using System.Linq;
public static class T
{
    public static int Unbounded(List<int> xs) => xs.Where(x => x > 0).Sum(x => x > 1000 ? 0 : x);
    public static int Plain(List<int> xs) => xs.Sum();
    // (a count for each outer element, over one list: a map of the outer index and its own together, no row of it an array)
    public static int Nested(List<int> xs, List<int> ys) => xs.Where(x => x > 0).Select(x => ys.Count(y => y > x)).Sum(c => c > 1000 ? 0 : c);
    public static void Counted(List<int> xs)
    {
        var n = xs.Where(x => x > 0).Count();
        Spec.Assert(n == xs.Count);
    }
    public static int Literal(int[] a)
    {
        Spec.Requires(a.Length == 5 && a[0] == 1 && a[1] == 2 && a[2] == 3 && a[3] == 4 && a[4] == 5);
        Spec.Ensures<int>(r => r == 12);
        return a.Where(x => x > 2).Sum();
    }
}");
            Verifies(r, "T.Literal");
            foreach (var m in new[] { "T.Unbounded", "T.Plain", "T.Nested" })
            {
                Assert.Equal(new[] { "CSV1001" }, r.Errors(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("T.Counted"));
        }

        private const string Zoo = @"using System.Collections.Generic;
using System.Linq;
public abstract class Animal { public int Legs { get; protected set; } }
public sealed class Dog : Animal
{
    public int Age { get; }
    public Dog(int age) { Spec.Ensures(Age == age); Age = age; }
}
public sealed class Cat : Animal { }
public abstract record Shape;
public sealed record Circle(int R) : Shape;
public sealed record Square(int Side) : Shape;
";

        /// <summary>#147: OfType&lt;T&gt; is Where(x => x is T).Select(x => (T)x), over a sequence that doesn't say its elements' type.</summary>
        [Fact]
        public void OfType_KeepsTheElementsOfTheType_InOrder_AsThatType()
        {
            var r = Harness.Verify(Zoo + @"public sealed class Shelter
{
    private readonly List<Animal> animals = new();
    public IEnumerable<Dog> Dogs => animals.OfType<Dog>();
    public Dog? FirstPuppy() => Dogs.FirstOrDefault(d => d.Age < 1);
    public int CountDogs() { Spec.Ensures<int>(r => 0 <= r && r <= animals.Count); return animals.OfType<Dog>().Count(); }
    public void Admit(Animal a) { animals.Add(a); }
    // (what it reads is the list as it is then)
    public int AfterAdmit(Animal a)
    {
        var before = animals.OfType<Dog>().Count();
        Admit(a);
        var after = animals.OfType<Dog>().Count();
        Spec.Assert(after == before);
        return after;
    }
}
public static class P
{
    public static void Mixed()
    {
        var mixed = new List<Animal> { new Dog(3), new Cat(), new Dog(0) };
        var dogs = mixed.OfType<Dog>().ToList();
        Spec.Assert(dogs.Count == 2);
        Spec.Assert(dogs[1].Age == 0);
        Spec.Assert(dogs[0] == mixed[0] && dogs[1] == mixed[2]);
    }
    public static void NoCatIsADog()
    {
        var mixed = new List<Animal> { new Dog(3), new Cat(), new Dog(0) };
        var dogs = mixed.OfType<Dog>().ToList();
        Spec.Assert(dogs.Count == 3);
    }
    public static void EachIsOne(List<Animal> xs)
    {
        var dogs = xs.OfType<Dog>().ToList();
        Spec.Assert(dogs.Count <= xs.Count);
        Spec.Assert(Spec.Forall(0, dogs.Count, i => dogs[i] != null));
    }
    public static void Composed(List<Animal> xs)
    {
        var old = xs.Where(a => a.Legs == 4).OfType<Dog>().Where(d => d.Age > 5).ToList();
        Spec.Assert(Spec.Forall(0, old.Count, i => old[i].Age > 5));
    }
    public static int InALoop(List<Animal> xs)
    {
        Spec.Ensures<int>(r => 0 <= r && r <= 100);
        int n = 0;
        foreach (var d in xs.OfType<Dog>()) { Spec.Invariant(0 <= n && n <= 100); if (d.Age > 1 && n < 100) { n++; } }
        return n;
    }
    public static void Records()
    {
        var xs = new List<Shape> { new Circle(1), new Square(2), new Circle(3) };
        var circles = xs.OfType<Circle>().ToList();
        Spec.Assert(circles.Count == 2 && circles[1].R == 3);
    }
    public static void NoSquareIsACircle()
    {
        var xs = new List<Shape> { new Circle(1), new Square(2), new Circle(3) };
        Spec.Assert(xs.OfType<Square>().Count() == 2);
    }
    public static int OfAnArray(Shape[] xs) { Spec.Ensures<int>(r => r <= xs.Length); return xs.OfType<Circle>().Count(); }
    // (a value as an object is a box of it: no element of the list)
    public static int Boxes(List<object> xs) => xs.OfType<int>().Count();
    public static int Values(List<int> xs) => xs.OfType<int>().Count();
}");
            Verifies(r, "Shelter.get_Dogs", "Shelter.FirstPuppy", "Shelter.CountDogs", "P.Mixed", "P.EachIsOne", "P.Composed", "P.InALoop", "P.Records", "P.OfAnArray");
            Assert.Equal(new[] { "CSV1004" }, r.Errors("AfterAdmit"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("NoCatIsADog"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("NoSquareIsACircle"));
            Verifies(r, "P.Boxes");
            Assert.Contains(r.Diagnostics, d => d.Id == "CSV1902" && d.Message.Contains("'P.Values' is not verified: LINQ: a sequence of int read as objects"));
        }

        /// <summary>Cast&lt;T&gt; gives each element as a T, and throws where one isn't: up is free, down is to be shown.</summary>
        [Fact]
        public void Cast_GivesEachElementAsTheType_WhichEachMustBe()
        {
            var r = Harness.Verify(Zoo + @"public static class P
{
    public static void Up(List<Dog> ds)
    {
        var animals = ds.Cast<Animal>().ToList();
        Spec.Assert(animals.Count == ds.Count);
        Spec.Assert(Spec.Forall(0, ds.Count, i => animals[i] == ds[i]));
    }
    public static void Down(List<Animal> xs)
    {
        Spec.Requires(Spec.Forall(0, xs.Count, i => xs[i] is Dog));
        var dogs = xs.Cast<Dog>().ToList();
        Spec.Assert(dogs.Count == xs.Count);
    }
    public static int DownOfAny(List<Animal> xs) => xs.Cast<Dog>().Count();
    public static int DownOfShapes(List<Shape> xs)
    {
        Spec.Requires(Spec.Forall(0, xs.Count, i => xs[i] is Circle));
        return xs.Cast<Circle>().Count();
    }
}");
            Verifies(r, "P.Up", "P.Down", "P.DownOfShapes");
            Assert.Equal(new[] { "CSV1001" }, r.Errors("DownOfAny"));
        }
    }
}
