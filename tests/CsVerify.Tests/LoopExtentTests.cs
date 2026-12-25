using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// What a loop writes is what its blocks write: those that go back to its head, wherever they are in the
    /// control-flow graph. An inner loop that ends it, a finally run on the way back and a handler that continues come
    /// after the jump back; what they write was taken as unchanged by the loop, and a false postcondition was proved.
    /// </summary>
    public class LoopExtentTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
using System.Collections.Generic;
public sealed class Box { public int V; }
public static class Loops
{
    // (each postcondition is false)
    public static int Captured(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); int seen = 0; Func<int> read = () => seen; while (n > 0) { n--; for (int i = 0; i < 2; i++) { seen = 1; } } return seen; }
    public static int CapturedW(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); int seen = 0; Func<int> read = () => seen; while (n > 0) { n--; int i = 0; while (i < 2) { seen = 1; i++; } } return seen; }
    public static void Heap(Box b, int n) { Spec.Requires(n == 3 && b != null && b.V == 0); Spec.Modifies(ObjSet.Of(b)); Spec.Ensures(b.V == 0); while (n > 0) { n--; for (int i = 0; i < 2; i++) { b.V = 1; } } }
    public static void Arr(int[] a, int n) { Spec.Requires(n == 3 && a != null && a.Length == 2 && a[0] == 0); Spec.Modifies(ObjSet.Of(a)); Spec.Ensures(a[0] == 0); while (n > 0) { n--; for (int i = 0; i < 2; i++) { a[i] = 1; } } }
    public static void Lst(List<int> a, int n) { Spec.Requires(n == 3 && a != null && a.Count == 0); Spec.Modifies(ObjSet.Of(a)); Spec.Ensures(a.Count == 0); while (n > 0) { n--; for (int i = 0; i < 2; i++) { a.Add(1); } } }
    public static int Fresh(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); var b = new Box(); while (n > 0) { n--; for (int i = 0; i < 2; i++) { b.V = 1; } } return b.V; }
    public static int Each(int n, int[] xs) { Spec.Requires(n == 3 && xs != null && xs.Length > 0); Spec.Ensures<int>(r => r == 0); var b = new Box(); while (n > 0) { n--; foreach (var x in xs) { b.V = 1; } } return b.V; }
    public static int Finally(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); var b = new Box(); while (n > 0) { n--; try { if (n == 1) { continue; } } finally { b.V = 1; } } return b.V; }
    public static int FinallyEnd(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); var b = new Box(); while (n > 0) { try { n--; } finally { b.V = 1; } } return b.V; }
    public static int Catch(int n, string s) { Spec.Requires(n == 3 && s != null); Spec.Ensures<int>(r => r == 0); var b = new Box(); while (n > 0) { n--; try { if (s.Length > 3) { throw new InvalidOperationException(); } } catch (InvalidOperationException) { b.V = 1; } } return b.V; }
    public static int CatchContinue(int n, string s) { Spec.Requires(n == 3 && s != null); Spec.Ensures<int>(r => r == 0); var b = new Box(); while (n > 0) { n--; try { if (s.Length > 3) { throw new InvalidOperationException(); } continue; } catch (InvalidOperationException) { b.V = 1; continue; } } return b.V; }
    public static int Three(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); var b = new Box(); while (n > 0) { n--; for (int i = 0; i < 2; i++) { for (int j = 0; j < 2; j++) { b.V = 1; } } } return b.V; }
    public static int Conditional(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); var b = new Box(); while (n > 0) { n--; if (n == 1) { continue; } else { for (int i = 0; i < 2; i++) { b.V = 1; } } } return b.V; }
    public static int FinallyInner(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); var b = new Box(); while (n > 0) { n--; try { continue; } finally { for (int j = 0; j < 2; j++) { b.V = 1; } } } return b.V; }
    public static int Goto(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); var b = new Box(); again: n--; if (n > 0) { goto later; } return b.V; later: b.V = 1; goto again; }
    public static int GotoFar(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); var b = new Box(); while (n > 0) { n--; if (n == 1) { goto far; } back: ; } return b.V; far: b.V = 1; n = 0; goto end; end: return b.V; }
    public static int Do(int n) { Spec.Requires(n == 3); Spec.Ensures<int>(r => r == 0); var b = new Box(); do { n--; if (n == 2) { continue; } for (int i = 0; i < 2; i++) { b.V = 1; } } while (n > 0); return b.V; }
    public static int Using(int n, List<int> xs) { Spec.Requires(n == 3 && xs != null && xs.Count == 2); Spec.Ensures<int>(r => r == 0); int seen = 0; Func<int> read = () => seen; while (n > 0) { n--; foreach (var x in xs) { try { continue; } finally { seen = 1; } } } return seen; }
    // (each of these is right)
    public static int Retry(int n, string s) { Spec.Requires(n >= 0 && s != null); Spec.Ensures<int>(r => r >= 0); int tries = 0; while (true) { Spec.Invariant(tries >= 0 && tries <= 5); try { if (s.Length > 3) { throw new InvalidOperationException(); } return tries; } catch (InvalidOperationException) { if (tries == 5) { return 0; } tries++; } finally { n = 0; } } }
    public static int Around(int[] xs) { Spec.Requires(xs != null); Spec.Ensures<int>(r => r >= 0); int k = 0; try { for (int i = 0; i < xs.Length; i++) { Spec.Invariant(k >= 0 && k <= i); k++; } } finally { k = k + 0; } return k; }
    public static int Nested(int n) { Spec.Requires(n >= 0 && n < 100); Spec.Ensures<int>(r => r == 0); int i = n; while (i > 0) { Spec.Invariant(i >= 0); i--; for (int j = 0; j < 3; j++) { if (j == 1) { break; } } } return i; }
    public static int Checked(int[] xs) { Spec.Requires(xs != null); int k = 0; foreach (var x in xs) { try { k = checked(k + x); } catch (OverflowException) { continue; } } return k; }
    public static int Early(int n) { int i = 0; again: i = 0; while (i < n) { i++; if (i == 7) { n = 3; goto again; } } return i; }
    public static int Into(int n) { int i = 0; if (n > 5) { goto inside; } top: if (i >= n) { return i; } i += 2; inside: i++; goto top; }
}"));

        [Theory]
        [InlineData("Loops.Captured")]
        [InlineData("Loops.CapturedW")]
        [InlineData("Loops.Heap")]
        [InlineData("Loops.Arr")]
        [InlineData("Loops.Lst")]
        [InlineData("Loops.Fresh")]
        [InlineData("Loops.Each")]
        [InlineData("Loops.Finally")]
        [InlineData("Loops.FinallyEnd")]
        [InlineData("Loops.Catch")]
        [InlineData("Loops.CatchContinue")]
        [InlineData("Loops.Three")]
        [InlineData("Loops.Conditional")]
        [InlineData("Loops.FinallyInner")]
        [InlineData("Loops.Goto")]
        [InlineData("Loops.GotoFar")]
        [InlineData("Loops.Do")]
        [InlineData("Loops.Using")]
        public void WrittenAnywhereInTheLoop_IsNotKeptByIt(string method)
        {
            Assert.Equal(new[] { "CSV1002" }, Run.Value.Errors(method));
        }

        [Theory]
        [InlineData("Loops.Retry")]
        [InlineData("Loops.Around")]
        [InlineData("Loops.Nested")]
        [InlineData("Loops.Checked")]
        [InlineData("Loops.Early")]
        public void LoopsWithWaysOutAndBack_AreProved(string method)
        {
            Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));
        }

        [Fact]
        public void AGotoIntoALoop_IsNotSupported()
        {
            Assert.Contains("CSV1901", Run.Value.Errors("Loops.Into"));
        }
    }
}
