using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// Guard clauses (#169): a member that starts by throwing an ArgumentException for some arguments has the precondition
    /// that it isn't given them, with nothing written. Each claim that is proved has a twin that must not be.
    /// </summary>
    public class GuardTests
    {
        private static void Check(VerificationResult r, params (string method, string errors)[] expected)
        {
            foreach (var (method, errors) in expected)
                Assert.True(string.Join(",", r.Errors(method).Distinct()) == errors, method + " expected " + (errors.Length == 0 ? "none" : errors) + ":\n" + r.Explain(method));
        }

        private const string Ok = "", Call = "CSV1001";

        [Fact]
        public void ThrowIfNullOrWhiteSpace_IsAPreconditionOfItsCallers()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    public static int Foo(string? value) { ArgumentException.ThrowIfNullOrWhiteSpace(value); return value.Length; }
    public static int Word() => Foo(""hello"");
    public static int Padded() => Foo(""  x "");
    public static int Accent() => Foo(""é"");
    public static int Empty() => Foo("""");
    public static int Spaces() => Foo(""   "");
    public static int NoBreak() => Foo(""\u00A0"");
    public static int Tab() => Foo(""\t\n"");
    public static int Null() => Foo(null);
    public static int Unknown(string[] xs) { Spec.Requires(xs.Length > 0); return Foo(xs[0]); }
    public static int Tested(string? x) { if (!string.IsNullOrWhiteSpace(x)) return Foo(x); return 0; }
    public static int TestedWrong(string? x) { if (string.IsNullOrWhiteSpace(x)) return Foo(x); return 0; }
    public static int TestedLess(string? x) { if (!string.IsNullOrEmpty(x)) return Foo(x); return 0; }
    public static int Asked(string? x) { Spec.Requires(!string.IsNullOrWhiteSpace(x)); return Foo(x); }
}"),
                ("P.Foo", Ok), ("Word", Ok), ("Padded", Ok), ("Accent", Ok), ("Tested", Ok), ("Asked", Ok),
                ("Empty", Call), ("Spaces", Call), ("NoBreak", Call), ("Tab", Call), ("P.Null", Call), ("Unknown", Call), ("TestedWrong", Call), ("TestedLess", Call));
        }

        [Fact]
        public void WhiteSpace_IsWhatDotNetSaysItIs()
        {
            // (each range's ends, and what is next to them)
            var edges = Enumerable.Range(0, char.MaxValue + 1).Where(c => char.IsWhiteSpace((char)c) != char.IsWhiteSpace((char)(c == 0 ? 0 : c - 1))).SelectMany(c => new[] { c - 1, c }).ToList();
            var claims = string.Join("\n", edges.Select(c => $"        Spec.Assert({(char.IsWhiteSpace((char)c) ? "" : "!")}char.IsWhiteSpace((char){c}));"));
            var inside = string.Join(" || ", Enumerable.Range(0, char.MaxValue + 1).Where(c => char.IsWhiteSpace((char)c)).Select(c => "c == " + c));
            Check(Harness.Verify($@"
public static class P
{{
    public static void Edges()
    {{
{claims}
    }}
    public static void All(char c) {{ Spec.Assert(char.IsWhiteSpace(c) == ({inside})); }}
    public static void Letter() {{ Spec.Assert(char.IsWhiteSpace('a')); }}
    public static void Space() {{ Spec.Assert(!char.IsWhiteSpace(' ')); }}
    public static void Blank() {{ Spec.Assert(string.IsNullOrWhiteSpace("" \t"") && string.IsNullOrWhiteSpace("""") && string.IsNullOrWhiteSpace(null)); }}
    public static void NotBlank() {{ Spec.Assert(!string.IsNullOrWhiteSpace("" a"")); }}
    public static void NotBlankWrong() {{ Spec.Assert(string.IsNullOrWhiteSpace("" a"")); }}
}}"), ("Edges", Ok), ("P.All", Ok), ("Letter", "CSV1004"), ("Space", "CSV1004"), ("P.Blank", Ok), ("NotBlank", Ok), ("NotBlankWrong", "CSV1004"));
        }

        [Fact]
        public void EveryGuard_OfAnArgumentException_IsOne()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    public static void Null(object? o) { ArgumentNullException.ThrowIfNull(o); }
    public static void Range(int i, int n) { ArgumentOutOfRangeException.ThrowIfNegative(i); ArgumentOutOfRangeException.ThrowIfGreaterThanOrEqual(i, n); }
    public static void If(string? s) { if (s == null) throw new ArgumentNullException(nameof(s)); if (s.Length > 3) { throw new ArgumentException(""long""); } }
    public static void Else(int n) { if (n > 0) { } else throw new ArgumentOutOfRangeException(nameof(n)); }
    public static void Pattern(int n) { if (n is < 0 or > 9) throw new ArgumentOutOfRangeException(nameof(n)); }
    public static void Coalesce(string? s) { var t = s ?? throw new ArgumentNullException(nameof(s)); }
    public static void Discard(string? s) { _ = s ?? throw new ArgumentNullException(nameof(s)); }
    public static void Arrow(string? s) => ArgumentException.ThrowIfNullOrEmpty(s);
    public static void Extended(this string? s) { ArgumentNullException.ThrowIfNull(s); }

    public static void NullGood(object o) { Null(o); }
    public static void NullBad() { Null(null); }
    public static void RangeGood() { Range(0, 1); }
    public static void RangeLow() { Range(-1, 1); }
    public static void RangeHigh() { Range(1, 1); }
    public static void IfGood() { If(""abc""); }
    public static void IfNull() { If(null); }
    public static void IfLong() { If(""abcd""); }
    public static void ElseGood() { Else(1); }
    public static void ElseBad() { Else(0); }
    public static void PatternGood() { Pattern(9); }
    public static void PatternBad() { Pattern(10); }
    public static void CoalesceGood() { Coalesce(""""); }
    public static void CoalesceBad() { Coalesce(null); }
    public static void DiscardBad() { Discard(null); }
    public static void ArrowGood() { Arrow(""a""); }
    public static void ArrowBad() { Arrow(""""); }
    public static void ExtendedGood() { ""a"".Extended(); }
    public static void ExtendedBad() { ((string?)null).Extended(); }
}"),
                ("P.Null", Ok), ("P.Range", Ok), ("P.If", Ok), ("P.Else", Ok), ("P.Pattern", Ok), ("P.Coalesce", Ok), ("P.Discard", Ok), ("P.Arrow", Ok), ("P.Extended", Ok),
                ("NullGood", Ok), ("NullBad", Call), ("RangeGood", Ok), ("RangeLow", Call), ("RangeHigh", Call), ("IfGood", Ok), ("IfNull", Call), ("IfLong", Call),
                ("ElseGood", Ok), ("ElseBad", Call), ("PatternGood", Ok), ("PatternBad", Call), ("CoalesceGood", Ok), ("CoalesceBad", Call), ("DiscardBad", Call),
                ("ArrowGood", Ok), ("ArrowBad", Call), ("ExtendedGood", Ok), ("ExtendedBad", Call));
        }

        [Fact]
        public void WhatIsNoGuard_AsksNothing()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    static int _calls;
    public static void InIf(string? s, bool b) { if (b) ArgumentNullException.ThrowIfNull(s); }
    public static void InTry(string? s) { try { ArgumentNullException.ThrowIfNull(s); } catch (ArgumentNullException) { } }
    public static void InLoop(string? s, int n) { for (int i = 0; i < n; i++) ArgumentNullException.ThrowIfNull(s); }
    public static void InLambda(string? s) { Action a = () => ArgumentNullException.ThrowIfNull(s); }
    public static void Assigned(string? s) { s = s ?? ""x""; ArgumentNullException.ThrowIfNull(s); }
    public static void Later(string? s) { _calls = 1; ArgumentNullException.ThrowIfNull(s); }
    public static void OfState(string? s) { if (_calls > 0) throw new ArgumentException(""s""); }
    public static void OfAList(List<int> xs) { if (xs.Count == 0) throw new ArgumentException(""xs""); }
    public static void Other(int n) { if (n < 0) throw new InvalidOperationException(); }
    public static void Calls()
    {
        InIf(null, false);
        InTry(null);
        InLoop(null, 0);
        InLambda(null);
        Assigned(null);
        OfState(null);
        OfAList(new List<int>());
        Other(-1);
    }
    public static void CallsLater() { Later(null); }
}"), ("P.Calls", Ok), ("CallsLater", Ok));
        }

        [Fact]
        public void WhatComesBeforeAGuard_IsProvedWithoutIt()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    public static int Before(string? s) { int n = s.Length; ArgumentNullException.ThrowIfNull(s); return n; }
    public static int Copied(string? s) { var t = s; ArgumentNullException.ThrowIfNull(s); return t.Length; }
    public static int Tested(string? s) { if (s.Length > 9) throw new ArgumentException(""s""); ArgumentNullException.ThrowIfNull(s); return 0; }
    public static int InOrder(string? s) { ArgumentNullException.ThrowIfNull(s); if (s.Length == 0) throw new ArgumentException(""s""); if (s.Length > 9) throw new ArgumentException(""s""); return 0; }
    public static int CallInOrder() => InOrder(""0123456789"");
    public static int CallBefore() => Before(null);
    public static int CallCopied() => Copied(null);
}"), ("P.Before", "CSV1013"), ("P.Copied", Ok), ("CallCopied", Call), ("P.Tested", "CSV1013"), ("InOrder", Ok), ("CallInOrder", Call));
        }

        [Theory]
        [InlineData("a copy in a local", "static int Foo(string? s) { var t = s; int n = t.Length; ArgumentNullException.ThrowIfNull(s); return n; }")]
        [InlineData("a copy of a number", "static int Foo(int n) { int m = n; int k = 10 / m; if (n == 0) throw new ArgumentException(); return k; }")]
        [InlineData("a copy of a condition", "static int Foo(int n) { bool z = n == 0; int m = z ? 0 : n; int k = 10 / m; if (n == 0) throw new ArgumentException(); return k; }")]
        [InlineData("a copy of an array", "static int Foo(int[] a) { var b = a; int x = b[0]; if (a.Length == 0) throw new ArgumentException(); return x; }")]
        [InlineData("a copy of a string", "static int Foo(string s) { var t = s; char c = t[0]; if (s.Length == 0) throw new ArgumentException(); return c; }")]
        [InlineData("a copy in a guard's condition", "static int Foo(string? s) { var t = s; if (t.Length == 0) throw new ArgumentException(); ArgumentNullException.ThrowIfNull(s); return 1; }")]
        [InlineData("a copy given to a function", "[Pure] static int Div(int n) { Spec.Requires(n != 0); return 10 / n; } static int Foo(int n) { int m = n; int k = Div(m); if (n == 0) throw new ArgumentException(); return k; }")]
        [InlineData("a copy given to a helper", "static void H(int m) { Spec.Requires(m != 0); if (10 / m == 77) throw new ArgumentException(); } static int Foo(int n) { int m = n; H(m); if (n == 0) throw new ArgumentException(); return 1; }")]
        [InlineData("a copy in a field", "class Foo { string? S; int N; public Foo(string? s) { S = s; N = S.Length; ArgumentNullException.ThrowIfNull(s); } }")]
        [InlineData("a setter's value", "class H { int _v; int Foo { get => _v; set { int m = value; int k = 10 / m; if (value == 0) throw new ArgumentException(); _v = k; } } }")]
        [InlineData("a local function's parameter", "static void Outer(int n) { static int Foo(int a) { int m = a; int k = 10 / m; if (a == 0) throw new ArgumentException(); return k; } try { Foo(n); } catch (ArgumentException) { } }")]
        [InlineData("an assertion", "static int Foo(int n) { Spec.Assert(n > 0); if (n <= 0) throw new ArgumentException(); return 1; }")]
        [InlineData("a null test that may be skipped", "static int Foo(string? s, bool b) { if (b && s == null || s.Length == 0) throw new ArgumentException(); ArgumentNullException.ThrowIfNull(s); return 1; }")]
        [InlineData("a null test of the other branch", "static int Foo(string? s, bool b) { if (b ? s == null : s.Length == 0) throw new ArgumentException(); ArgumentNullException.ThrowIfNull(s); return 1; }")]
        [InlineData("a nullable value", "static int Foo(int? n) { if (n.Value < 0) throw new ArgumentException(); if (n == null) throw new ArgumentException(); return 1; }")]
        [InlineData("a function's precondition", "[Pure] static bool Big(int n) { Spec.Requires(n != 0); return 10 / n > 5; } static int Foo(int n) { if (Big(n)) throw new ArgumentException(); if (n == 0) throw new ArgumentException(); return 1; }")]
        [InlineData("a helper's argument", "static void H(string? s, int n) { ArgumentNullException.ThrowIfNull(s); if (n < 0) throw new ArgumentException(); } static void Foo(string? s) { H(s, s.Length); }")]
        [InlineData("a helper that takes no null", "static void H(string s) { int n = s.Length; ArgumentNullException.ThrowIfNull(s); } static void Foo(string? s) { H(s); }")]
        [InlineData("a helper's own precondition", "static void H(int n) { Spec.Requires(n != 0); int k = 10 / n; if (n < 1) throw new ArgumentException(); } static void Foo(int n) { H(n); }")]
        [InlineData("a helper's guard of a constant", "static void H(int n, int m) { if (n < 1) throw new ArgumentException(); if (m < 1) throw new ArgumentException(); } static void Foo(int n) { H(n, 0); }")]
        [InlineData("a base constructor's argument", "class B { int L; public B(string s) { L = s.Length; } } class Foo : B { public Foo(string? s) : base(s) { ArgumentNullException.ThrowIfNull(s); } }")]
        public void WhatAGuardChecks_IsNotKnownBeforeIt(string before, string code)
        {
            var r = Harness.Verify("#nullable enable\npublic static class U { " + code + " }");
            var foo = r.Methods.Where(m => m.Name.Contains("Foo")).ToList();
            Assert.True(foo.SelectMany(m => m.Diagnostics).Any(d => d.IsError), before + " is proved:\n" + string.Join("\n", r.Methods.Select(m => m.Name + " " + m.Verified)));
        }

        [Fact]
        public void WhatAGuardChecks_IsKnownAfterIt()
        {
            Check(Harness.Verify(@"
#nullable enable
public static class P
{
    static void Check(string? s, int n) { ArgumentNullException.ThrowIfNull(s); if (n <= 0) throw new ArgumentException(""n""); }
    public static int Copied(int n) { int m = n; if (n == 0) throw new ArgumentException(""n""); return 10 / m; }
    public static int Helped(string? s, int n) { var t = s; int m = n; Check(s, n); return t.Length / m; }
    public static int Used(int n) { int k = n / 2; if (n < 2) throw new ArgumentException(""n""); return 10 / k; }
    public static int UsedGood() => Used(2);
    public static int UsedBad() => Used(1);
    public static int HelpedBad() => Helped(""a"", 0);
}"), ("Copied", Ok), ("P.Helped", Ok), ("P.Used", Ok), ("UsedGood", Ok), ("UsedBad", Call), ("HelpedBad", Call));
        }

        [Fact]
        public void AWrittenPrecondition_IsAddedTo_AndMayContradict()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    public static void Both(string? s, int n) { Spec.Requires(n > 0); ArgumentNullException.ThrowIfNull(s); }
    public static void Same(string? s) { Spec.Requires(s != null); ArgumentNullException.ThrowIfNull(s); }
    public static void Never(string? s) { Spec.Requires(s == null); ArgumentException.ThrowIfNullOrWhiteSpace(s); }
    public static void Blank(string? s) { Spec.Requires(string.IsNullOrEmpty(s)); ArgumentException.ThrowIfNullOrWhiteSpace(s); }
    public static void Good() { Both(""a"", 1); }
    public static void BadGuard() { Both(null, 1); }
    public static void BadWritten() { Both(""a"", 0); }
}"), ("P.Both", Ok), ("P.Same", Ok), ("P.Never", Call), ("P.Blank", Call), ("P.Good", Ok), ("BadGuard", Call), ("BadWritten", Call));
        }

        [Fact]
        public void ACallThatExpectsTheException_NeedntMeetIt()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    public static int Foo(string? s) { ArgumentNullException.ThrowIfNull(s); return s.Length; }
    public class C { public C(string? s) { ArgumentNullException.ThrowIfNull(s); } }
    public static int Caught(string? s) { try { return Foo(s); } catch (ArgumentNullException) { return -1; } }
    public static int CaughtAbove(string? s) { try { return Foo(s); } catch (ArgumentException) { return -1; } }
    public static int CaughtFiltered(string? s) { try { return Foo(s); } catch (ArgumentException e) when (e.Message != null) { return -1; } }
    public static int CaughtOther(string? s) { try { return Foo(s); } catch (ArgumentOutOfRangeException) { return -1; } }
    public static int CaughtAll(string? s) { try { return Foo(s); } catch (Exception) { return -1; } }
    public static int CaughtInside(string? s) { try { int n = -2; try { return Foo(s); } catch (Exception) { return n; } } catch (ArgumentException) { return -1; } }
    public static int InTheHandler(string? s) { try { return 0; } catch (ArgumentException) { return Foo(s); } }
    public static void Made(string? s) { try { new C(s); } catch (ArgumentException) { } }
    public static void MadeWrong(string? s) { try { new C(s); } catch (InvalidOperationException) { } }
    public static int Says(string? s) { Spec.EnsuresOnThrow<ArgumentException>(true); return Foo(s); }

    public static void Reached() { bool threw = false; try { Foo(null); } catch (ArgumentException) { threw = true; } Spec.Assert(threw); }
    public static void ReachedWrong() { bool threw = false; try { Foo(null); } catch (ArgumentException) { threw = true; } Spec.Assert(!threw); }
    public static void Returned(string? s) { try { Foo(s); Spec.Assert(s != null); } catch (ArgumentException) { } }
}"), ("P.Caught", Ok), ("CaughtAbove", Ok), ("CaughtFiltered", Ok), ("CaughtOther", Call), ("CaughtAll", Call), ("CaughtInside", Call),
                ("P.Made", Ok), ("MadeWrong", Call), ("P.Says", Ok), ("P.Reached", Ok), ("ReachedWrong", "CSV1004"), ("P.Returned", Ok));
        }

        [Fact]
        public void ATestThatExpectsTheException_NeedntMeetIt()
        {
            var r = Harness.Verify(@"
#nullable enable
public static class P
{
    public static void Foo(string? s) { ArgumentNullException.ThrowIfNull(s); }
    public static void Throws<T>(Action code) { code(); }
    public static void Expected() { Throws<ArgumentNullException>(() => Foo(null)); }
    public static void Other() { Throws<InvalidOperationException>(() => Foo(null)); }
    public static void Runs<T>(Action code) { try { code(); } catch (ArgumentException) { } }
    public static void After() { Runs<ArgumentNullException>(() => Foo(null)); Spec.Assert(1 == 2); }
}");
            string Errors(string method) => string.Join(",", r.Methods.Where(m => m.Name.Contains(method)).SelectMany(m => m.Diagnostics).Where(d => d.IsError).Select(d => d.Id).Distinct());
            Assert.True(Errors("Expected") == Ok, string.Join("\n", r.Methods.SelectMany(m => m.Diagnostics.Select(d => m.Name + ": " + d.Message))));
            Assert.True(Errors("After") != Ok, "what follows a call that caught it is reached");
            Assert.True(Errors("Other") == Call, string.Join("\n", r.Methods.SelectMany(m => m.Diagnostics.Select(d => m.Name + ": " + d.Message))));
        }

        [Fact]
        public void PrimaryConstructors_AskWhatTheirInitializersAndBaseCheck()
        {
            var r = Harness.Verify(@"
#nullable enable
public class Named(string? s, int n) { private readonly string _s = s ?? throw new ArgumentNullException(nameof(s)); public int N { get; } = n; public string S => _s; }
public class Late(string? s) { private readonly int _n = s!.Length; private readonly string _s = s ?? throw new ArgumentNullException(nameof(s)); public int N => _n + _s.Length; }
public abstract record Checked { protected Checked(int n) { if (n < 0) throw new ArgumentOutOfRangeException(nameof(n)); N = n; } public int N { get; } }
public sealed record One(int N) : Checked(N);
public class Base(string? s) { private readonly string _s = s ?? throw new ArgumentNullException(nameof(s)); public string S => _s; }
public class Derived(string? s, int n) : Base(s) { public int N { get; } = n; }
public static class P
{
    public static void Good() { var a = new Named(""a"", 1); var b = new One(3); var c = new Derived(""a"", 1); }
    public static void Bad() { var a = new Named(null, 1); }
    public static void BadOne() { var b = new One(-1); }
    public static void BadDerived() { var c = new Derived(null, 1); }
    public static int Caught() { try { var c = new Derived(null, 1); return 0; } catch (ArgumentException) { return 1; } }
}");
            string Errors(string method) => string.Join(",", r.Methods.Where(m => m.Name == method).SelectMany(m => m.Diagnostics).Where(d => d.IsError).Select(d => d.Id).Distinct());
            var all = string.Join("\n", r.Methods.SelectMany(m => m.Diagnostics.Select(d => m.Name + ": " + d.Id + " " + d.Message)));
            foreach (var good in new[] { "P.Good", "P.Caught", "Named..ctor", "One..ctor", "Derived..ctor" })
            {
                Assert.True(Errors(good) == Ok, good + "\n" + all);
            }
            foreach (var bad in new[] { "P.Bad", "P.BadOne", "P.BadDerived" })
            {
                Assert.True(Errors(bad) == Call, bad + "\n" + all);
            }
            // (it reads s before it checks it: an error of its own)
            Assert.True(Errors("Late..ctor") != Ok, all);
        }

        [Fact]
        public void AMemberWhoseContractSaysHowItThrows_AsksNothing()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    public static int Digit(char c)
    {
        Spec.EnsuresOnThrow<ArgumentException>(c < '0' || c > '9');
        if (c < '0' || c > '9') throw new ArgumentException(""c"");
        return c - '0';
    }
    public static int Other(char c)
    {
        Spec.EnsuresOnThrow<InvalidOperationException>(true);
        if (c < '0' || c > '9') throw new ArgumentException(""c"");
        return c - '0';
    }
    public static int Call() => Digit('x');
    public static int CallOther() => Other('x');
    public static int CallNamed(char c) => Digit(c);
    public static int CallCallNamed() => CallNamed('x');
}"), ("Digit", Ok), ("P.Other", Ok), ("P.Call", Ok), ("CallOther", Call), ("CallNamed", Ok), ("CallCallNamed", Ok));
        }

        [Fact]
        public void Overrides_AndImplementations_DontAskMore()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public interface I { void M(string? s); }
public class Impl : I { public void M(string? s) { ArgumentNullException.ThrowIfNull(s); } }
public class B
{
    public virtual void Free(string? s) { }
    public virtual void Asks(string? s) { ArgumentNullException.ThrowIfNull(s); }
}
public class D : B
{
    public override void Free(string? s) { ArgumentNullException.ThrowIfNull(s); }
    public override void Asks(string? s) { Spec.Assert(s != null); }
}
public class Lax : B { public override void Asks(string? s) { Spec.Requires(true); } }
public static class P
{
    public static void CallI(I i) { i.M(null); }
    public static void CallImpl(Impl i) { i.M(null); }
    public static void CallFree(D d) { d.Free(null); }
    public static void CallAsks(B b) { b.Asks(null); }
    public static void CallAsksGood(B b) { b.Asks(""a""); }
    public static void CallInherited(D d) { d.Asks(null); }
    public static void CallCaught(B b) { try { b.Asks(null); } catch (ArgumentException) { } }
}"), ("Impl.M", Ok), ("D.Free", Ok), ("D.Asks", Ok), ("Lax.Asks", Ok), ("CallI", Ok), ("CallImpl", Ok), ("CallFree", Ok), ("CallAsks", Call), ("CallAsksGood", Ok), ("CallInherited", Call),
                ("CallCaught", Call));
        }

        [Fact]
        public void Constructors_AndWhatTheyChainTo()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public class B { public B(string? s) { ArgumentNullException.ThrowIfNull(s); } }
public class Based : B { public Based(string? s, int n) : base(s) { ArgumentOutOfRangeException.ThrowIfNegative(n); } }
public class Fixed : B { public Fixed() : base(null) { } }
public class Chained { readonly string _s; public Chained(string? s, int n) { _s = s ?? throw new ArgumentNullException(nameof(s)); if (n < 0) throw new ArgumentException(""n""); } public Chained(string? s) : this(s, 0) { } }
public class Fields { string? _a; int _n; public Fields(string? a, int n) { _a = a; _n = n; ArgumentNullException.ThrowIfNull(a); ArgumentOutOfRangeException.ThrowIfNegative(n); } }
public static class P
{
    public static void Good() { new B(""a""); new Based(""a"", 0); new Chained(""a"", 0); new Chained(""a""); new Fields(""a"", 0); }
    public static void B1() { new B(null); }
    public static void Based1() { new Based(null, 0); }
    public static void Based2() { new Based(""a"", -1); }
    public static void Chained1() { new Chained(null, 0); }
    public static void Chained2() { new Chained(null); }
    public static void Chained3() { new Chained(""a"", -1); }
    public static void Fields1() { new Fields(null, 0); }
    public static void Fields2() { new Fields(""a"", -1); }
}"), ("P.Good", Ok), ("B1", Call), ("Based1", Call), ("Based2", Call), ("Chained1", Call), ("Chained2", Call), ("Chained3", Call), ("Fields1", Call), ("Fields2", Call), ("Fixed..ctor", Call));
        }

        [Fact]
        public void AGuardInAMemberItCalls_IsItsOwn()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    static void Check(string? s, int least) { ArgumentNullException.ThrowIfNull(s); if (s.Length < least) throw new ArgumentException(""short""); }
    public static void One(string? s) { Check(s, 1); }
    public static void Two(string? a, string? b) { Check(a, 1); Check(b, 2); }
    public static void All(string? s) => Two(s, s);
    public static int Again(string? s, int n) { ArgumentNullException.ThrowIfNull(s); return n <= 0 ? 0 : Again(s, n - 1); }
    public static void Good() { One(""a""); Two(""a"", ""ab""); All(""ab""); Again(""a"", 3); }
    public static void Mixed(string? a) { Two(a, ""b""); }
    public static void One1() { One(""""); }
    public static void Two1() { Two(""a"", ""b""); }
    public static void All1() { All(""a""); }
    public static void Again1() { Again(null, 3); }
}"), ("P.One", Ok), ("P.Two", Ok), ("P.All", Ok), ("P.Good", Ok), ("Mixed", Call), ("One1", Call), ("Two1", Call), ("All1", Call), ("Again1", Call));
        }

        [Fact]
        public void AsyncMethods_AndIterators()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    public static async Task<int> Foo(string? s) { ArgumentNullException.ThrowIfNull(s); await Task.Yield(); return s.Length; }
    public static async Task Outer(string? s) { await Foo(s); }
    public static async Task Good() { await Foo(""a""); }
    public static async Task Bad() { await Foo(null); }
    public static async Task BadOuter() { await Outer(null); }
    public static async Task Caught() { try { await Foo(null); } catch (ArgumentException) { } }
    public static async Task Kept() { var t = Foo(null); await t; }
    public static async Task KeptGood() { var t = Foo(""a""); await t; }
    public static IEnumerable<int> Items(string? s) { ArgumentNullException.ThrowIfNull(s); yield return 1; }
    public static void Lazy() { var xs = Items(null); }
}"), ("P.Foo", Ok), ("P.Good", Ok), ("P.Bad", Call), ("BadOuter", Call), ("P.Caught", Ok), ("P.Kept", Call), ("KeptGood", Ok), ("P.Lazy", Ok));
        }

        [Fact]
        public void AStubThatAsks_IsTheUsersToGive()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
[ContractsFor(typeof(ArgumentNullException))]
public static class Guards
{
    public static void ThrowIfNull(object? argument, string? paramName)
    {
        Spec.Requires(argument != null);
        throw null!;
    }
}
public static class P
{
    public static void Foo(string? s) { ArgumentNullException.ThrowIfNull(s); }
    public static void Asks(string? s) { Spec.Requires(s != null); ArgumentNullException.ThrowIfNull(s); }
    public static void Call() { Foo(null); }
}"), ("P.Foo", Call), ("P.Asks", Ok), ("P.Call", Ok));
        }

        [Fact]
        public void Delegates_OfAMethodWithGuards_AskForWhatItDoes()
        {
            Check(Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    public static int Size(string? s) { ArgumentNullException.ThrowIfNull(s); return s.Length; }
    public static int Good() { Func<string?, int> f = Size; return f(""a""); }
    public static int Bad() { Func<string?, int> f = Size; return f(null); }
}"), ("P.Good", Ok), ("P.Bad", Call));
        }

        [Fact]
        public void TheError_SaysWhichGuard_AndWhere()
        {
            var r = Harness.Verify(@"
using System.Collections.Generic;
using System.Threading.Tasks;
#nullable enable
public static class P
{
    static void Check(string? s) { if (s == null) throw new ArgumentNullException(nameof(s)); }
    public static void Foo(string? s) { ArgumentException.ThrowIfNullOrWhiteSpace(s); }
    public static void Bar(string? s) { Check(s); }
    public static void CallFoo() { Foo(""""); }
    public static void CallBar() { Bar(null); }
}");
            Assert.Matches(@"'Foo\(""""\)' might throw: its precondition \(the guard 'ArgumentException\.ThrowIfNullOrWhiteSpace\(s\)' of 'Foo' \(Test\.cs:\d+\)\) might not hold", r.Explain("CallFoo"));
            Assert.Matches(@"the guard 'Check\(s\)' of 'Bar' \(Test\.cs:\d+\), which checks the guard 'if \(s == null\)' of 'Check' \(Test\.cs:\d+\)", r.Explain("CallBar"));
        }
    }
}
