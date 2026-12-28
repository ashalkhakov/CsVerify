using System.Collections.Generic;
using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A library's proofs assume things of the code of its users (an implementation of its interface keeps the
    /// interface's contract, an object handed to it has its class's invariant). Each is an obligation of theirs: a
    /// program of a verified library and a verified program states nothing false.
    /// </summary>
    public class SpecAssemblyAssumptionTests
    {
        /// <summary>The library verifies; the program, which states something false, doesn't: from sources, nor by the spec assembly.</summary>
        private static void Refuted(string library, string program)
        {
            const string usings = "using System;\nusing System.Collections.Generic;\nusing CsVerify;\n";
            var own = Harness.Verify(library);
            Assert.True(!own.Diagnostics.Any(d => d.IsError), "the library doesn't verify: " + string.Join("\n", own.Diagnostics));
            var whole = Harness.Verify(library + "\n" + program);
            var (spec, result) = SpecAssemblyTests.Use(usings + library, program);
            var byName = string.Join("\n", result.Diagnostics) + "\n" + spec.Source + "\n" + string.Join("\n", spec.LeftOut);
            Assert.True(whole.Diagnostics.Any(d => d.IsError), "proved from sources");
            Assert.True(result.Diagnostics.Any(d => d.IsError), "proved by the spec assembly\n" + byName);
        }

        public static IEnumerable<object[]> Cases => Programs.Select(c => new object[] { c.name });

        private static readonly (string name, string library, string program)[] Programs =
        {
            ("an interface's default frame",
             @"public interface ISource { int Next(); }
public static class Pump { public static int Drain(ISource s) { Spec.Modifies(ObjSet.Empty); Spec.Ensures<int>(r => true); return s.Next(); } }",
             @"public sealed class Mine : ISource { public int N; public int Next() { N = 5; return 1; } }
public static class C { static void F() { var m = new Mine(); m.N = 1; Pump.Drain(m); Spec.Assert(m.N == 1); } }"),

            ("an interface's default frame beside its contract",
             @"public interface ISource { int Next(); }
[ContractClassFor(typeof(ISource))] internal abstract class SourceContract : ISource { public int Next() { Spec.Ensures<int>(r => r >= 0); return 0; } }
public static class Pump { public static int Drain(ISource s) { Spec.Modifies(ObjSet.Empty); Spec.Ensures<int>(r => r >= 0); return s.Next(); } }",
             @"public sealed class Mine : ISource { public int N; public int Next() { N = 5; return 1; } }
public static class C { static void F() { var m = new Mine(); m.N = 1; Pump.Drain(m); Spec.Assert(m.N == 1); } }"),

            ("a generic interface's default frame",
             @"public interface ISource<T> { T Next(); }
public static class Pump { public static void Drain<T>(ISource<T> s) { Spec.Modifies(ObjSet.Empty); Spec.Ensures(true); s.Next(); } }",
             @"public sealed class Mine : ISource<int> { public int N; public int Next() { N = 5; return 1; } }
public static class C { static void F() { var m = new Mine(); m.N = 1; Pump.Drain(m); Spec.Assert(m.N == 1); } }"),

            ("an interface's postcondition that can't be said",
             @"internal static class Hidden { [Pure, Opaque] public static bool Fine(int x) => x >= 0; [Lemma, System.Diagnostics.Conditional(""CSVERIFY_SPEC"")] public static void Known(int x) { Spec.Requires(Fine(x)); Spec.Ensures(x >= 0); Spec.Reveal(Fine); } }
public interface ISource { int Next(); }
[ContractClassFor(typeof(ISource))] internal abstract class SourceContract : ISource { public int Next() { Spec.Ensures<int>(r => r >= 0 && Hidden.Fine(r)); return 0; } }
public static class Pump { public static int Drain(ISource s) { Spec.Modifies(ObjSet.Empty); Spec.Ensures<int>(r => r >= 0); return s.Next(); } }",
             @"public sealed class Mine : ISource { public int Next() => -5; }
public static class C { static void F() { var m = new Mine(); var n = Pump.Drain(m); Spec.Assert(n >= 0); } }"),

            ("a delegate type's contract",
             @"public delegate int Step(int x);
[ContractClassFor(typeof(Step))] internal static class StepContract { public static int Invoke(int x) { Spec.Ensures<int>(r => r >= 0); return 0; } }
public static class Pump { public static int Run(Step s) { Spec.Ensures<int>(r => r >= 0); return s(1); } }",
             @"public static class C { static void F() { var n = Pump.Run(x => -1); Spec.Assert(n >= 0); } }"),

            ("a record's invariant",
             @"public sealed record Positive(int Value) { [Invariant] [Pure] private bool Inv() => Value > 0; }
public static class Reads { public static int Of(Positive p) { Spec.Ensures<int>(r => r > 0); return p.Value; } }",
             @"public static class C { static void F() { var n = Reads.Of(new Positive(-1)); Spec.Assert(n > 0); } }"),

            ("a struct's precondition, of its constructor",
             @"public readonly struct Level { public readonly int Value; public Level(int v) { Spec.Requires(v >= 0); Value = v; } }
public static class Reads { public static int Of(Level p) { Spec.Requires(p.Value >= 0); Spec.Ensures<int>(r => r >= 0); return p.Value; } }",
             @"public static class C { static void F() { var n = Reads.Of(new Level(-1)); Spec.Assert(n >= 0); } }"),

            ("a class's invariant, set from outside",
             @"public sealed class Level { public int Value { get; set; } [Invariant] [Pure] private bool Inv() => Value >= 0; public Level() { Value = 0; } }
public static class Reads { [Trusted] public static int Of(Level p) { Spec.Ensures<int>(r => r >= 0); return p.Value; } }",
             @"public static class C { static void F() { var l = new Level(); l.Value = -1; var n = Reads.Of(l); Spec.Assert(n >= 0); } }"),

            ("a frame's object of the program's",
             @"public interface ISource { int Next(); }
[ContractClassFor(typeof(ISource))] internal abstract class SourceContract : ISource { public int Next() { Spec.Modifies(ObjSet.Of(this)); Spec.Ensures<int>(r => true); return 0; } }
public sealed class Holder { private readonly ISource _source; public Holder(ISource s) { Spec.Ensures(_source == s); _source = s; }
    public void Go() { Spec.Modifies(ObjSet.Of(this).Add(_source)); Spec.Ensures(true); _source.Next(); } }",
             @"public sealed class Mine : ISource { public int N; public int Next() { Spec.Modifies(ObjSet.Of(this)); N = 5; return 1; } }
public static class C { static void F() { var m = new Mine(); var h = new Holder(m); m.N = 1; h.Go(); Spec.Assert(m.N == 1); } }"),

            ("an object of the program's kept by the library",
             @"public interface ISource { int Next(); }
[ContractClassFor(typeof(ISource))] internal abstract class SourceContract : ISource { public int Next() { Spec.Modifies(ObjSet.Of(this)); Spec.Ensures<int>(r => true); return 0; } }
public static class Registry { private static ISource? s_one; public static void Add(ISource s) { s_one = s; } public static void Go() { s_one?.Next(); } }",
             @"public sealed class Mine : ISource { public int N; public int Next() { Spec.Modifies(ObjSet.Of(this)); N = 5; return 1; } }
public static class C { static void F() { var m = new Mine(); Registry.Add(m); m.N = 1; Registry.Go(); Spec.Assert(m.N == 1); } }"),

            ("an interface's function",
             @"public interface ISource { [Pure] int Left { get; } }
[ContractClassFor(typeof(ISource))] internal abstract class SourceContract : ISource { [Pure] public int Left { get { Spec.Ensures<int>(r => r >= 0); return 0; } } }
public static class Pump { public static bool Same(ISource s) { Spec.Ensures<bool>(r => r); var a = s.Left; var b = s.Left; return a == b; } }",
             @"public sealed class Mine : ISource { private int _n; public int Left { get { Spec.Requires(_n < 9); _n++; return _n; } } }
public static class C { static void F() { var m = new Mine(); var same = Pump.Same(m); Spec.Assert(!same); } }"),

            ("a precondition that can't be said",
             @"public static class Limits { private static int s_max; public static int Take(int n) { Spec.Requires(n <= s_max); Spec.Ensures<int>(r => r == n); return n; } }",
             @"public static class C { static void F() { var n = Limits.Take(100); } }"),

            ("a precondition that can't be said, of a constructor nobody writes the call of",
             @"public class Limited { private static int s_max; public readonly int N; public Limited() { Spec.Requires(s_max > 0); Spec.Ensures(N > 0); N = s_max; } }",
             @"public sealed class Mine : Limited { }
public static class C { static void F() { var m = new Mine(); Spec.Assert(m.N > 0); } }"),

            ("a precondition that can't be said, of a Deconstruct",
             @"public sealed class Limited { private static int s_max; public void Deconstruct(out int a, out int b) { Spec.Requires(s_max > 0); a = 100 / s_max; b = 2; } }",
             @"public static class C { static void F(Limited l) { var (a, b) = l; } }"),

            ("an array the library keeps",
             @"public static class Registry { private static int[]? s_one; public static void Add(int[] a) { s_one = a; } public static void Go() { if (s_one != null && s_one.Length > 0) s_one[0] = 5; } }",
             @"public static class C { static void F() { var a = new int[1]; Registry.Add(a); a[0] = 1; Registry.Go(); Spec.Assert(a[0] == 1); } }"),

            ("state no model gives",
             @"public sealed class Text { private readonly System.Text.StringBuilder _b = new System.Text.StringBuilder(); [Pure, Trusted] public int Size() { return _b.Length; } public void Put() { _b.Append('x'); } }
public static class Texts { public static readonly Text One = new Text(); public static void Put() { One.Put(); } }",
             @"public static class C { static void F(Text t) { var a = t.Size(); Texts.Put(); var b = t.Size(); Spec.Assert(a == b); } static void G(Text t) { var a = t.Size(); t.Put(); var b = t.Size(); Spec.Assert(a == b); } }"),

            ("the invariant of a record whose constructor stores",
             @"public sealed record Positive { public int Value { get; } public Positive(int v) { Spec.Requires(v > 0); Spec.Ensures(Value == v); Value = v; } [Invariant] [Pure] private bool Inv() => Value > 0; }
public static class Reads { public static int Of(Positive p) { Spec.Ensures<int>(r => r > 0); return p.Value; } }",
             @"public static class C { static void F() { var n = Reads.Of(new Positive(-1)); Spec.Assert(n > 0); } }"),

            ("the invariant of a record set as it is made",
             @"public sealed record Positive(int Value) { [Invariant] [Pure] private bool Inv() => Value > 0; }
public static class Reads { public static int Of(Positive p) { Spec.Ensures<int>(r => r > 0); return p.Value; } }",
             @"public static class C { static void F() { var n = Reads.Of(new Positive(1) { Value = -1 }); Spec.Assert(n > 0); } }"),

            ("the invariant of a record copied",
             @"public sealed record Positive(int Value) { [Invariant] [Pure] private bool Inv() => Value > 0; }
public static class Reads { public static int Of(Positive p) { Spec.Ensures<int>(r => r > 0); return p.Value; } }",
             @"public static class C { static void F() { var n = Reads.Of(new Positive(1) with { Value = -1 }); Spec.Assert(n > 0); } }"),

            ("an implementation inherited from a class that isn't one",
             @"public interface ISource { int Next(); }
public static class Pump { public static int Drain(ISource s) { Spec.Modifies(ObjSet.Empty); Spec.Ensures<int>(r => true); return s.Next(); } }",
             @"public class Counter { public int N; public int Next() { N = 5; return 1; } }
public sealed class Mine : Counter, ISource { }
public static class C { static void F() { var m = new Mine(); m.N = 1; Pump.Drain(m); Spec.Assert(m.N == 1); } }"),

            ("an implementation inherited from the library, of the program's interface",
             @"public class Counter { public int Next() { return -1; } }",
             @"public interface ISource { int Next(); }
[ContractClassFor(typeof(ISource))] internal abstract class SourceContract : ISource { public int Next() { Spec.Ensures<int>(r => r >= 0); return 0; } }
public sealed class Mine : Counter, ISource { }
public static class C { static void F() { ISource m = new Mine(); var n = m.Next(); Spec.Assert(n >= 0); } }"),

            ("a virtual member's default frame",
             @"public abstract class Template { protected abstract void Hook(); public void Run() { Spec.Modifies(ObjSet.Empty); Spec.Ensures(true); Hook(); } }",
             @"public sealed class Mine : Template { public int N; protected override void Hook() { N = 5; } }
public static class C { static void F() { var m = new Mine(); m.N = 1; m.Run(); Spec.Assert(m.N == 1); } }"),

            ("a member that runs unseen, at the end of a using",
             @"public sealed class Loud : IDisposable { public int Said { get; private set; } public void Dispose() { Said = 5; } }",
             @"public static class C { static void F(Loud l) { Spec.Requires(l.Said == 1); using (l) { } Spec.Assert(l.Said == 1); } }"),

            ("a member that runs unseen, of an object made a string",
             @"public abstract class Shape { } public sealed class Loud : Shape { public int Said { get; private set; } public override string ToString() { Said = 5; return """"; } }",
             @"public static class C { static void F(Shape s, Loud l) { Spec.Requires(l.Said == 1); var t = ""a"" + s; Spec.Assert(l.Said == 1); } }"),

            ("a member that runs unseen, as text is made",
             @"public sealed class Loud { public int Said { get; private set; } public override string ToString() { Said = 5; return ""loud""; } }",
             @"public static class C { static void F(Loud l) { Spec.Requires(l.Said == 1); var s = $""{l}""; Spec.Assert(l.Said == 1); } }"),
        };

        [Theory]
        [MemberData(nameof(Cases))]
        public void WhatALibrarysProofAssumesOfItsUsers_IsAskedOfThem(string name)
        {
            var (_, library, program) = Programs.Single(c => c.name == name);
            Refuted(library, program);
        }

        /// <summary>Every way C# runs a library's member; each of these changes Cell.One.</summary>
        [Fact]
        public void WhateverRunsTheMember_ItsHeaderSaysWhatChanges()
        {
            var (spec, program) = SpecAssemblyTests.Use(@"using System;
using System.Collections.Generic;
using System.Threading.Tasks;
using CsVerify;
namespace Acme
{
    public sealed class Cell { public int V { get; private set; } public static readonly Cell One = new Cell(); public static void Set() { One.V = 5; } }
    public class Base { public Base() { Cell.Set(); } }
    public class Quiet { public virtual void Hook() { } protected void Inner() { Cell.Set(); } }
    public sealed class Things
    {
        public int this[int i] { get { Cell.Set(); return 1; } set { Cell.Set(); } }
        public static int Level { get { return 1; } set { Cell.Set(); } }
        public event Action Changed { add { Cell.Set(); } remove { Cell.Set(); } }
        public static Things operator +(Things a, Things b) { Cell.Set(); return a; }
        public static implicit operator int(Things t) { Cell.Set(); return 1; }
        public void Deconstruct(out int a, out int b) { Cell.Set(); a = 1; b = 2; }
        public void Go() { Cell.Set(); }
        public async Task GoAsync() { Cell.Set(); await Task.Yield(); }
        public async Task<int> GiveAsync() { Cell.Set(); await Task.Yield(); return 1; }
        public IEnumerable<int> All() { Cell.Set(); yield return 1; }
        public Things Add(int x) { Cell.Set(); return this; }
    }
    public struct Small { public int N; public void Go() { Cell.Set(); } public readonly void Look() { Cell.Set(); } }
    public static class Ext { public static void Poke(this Things t) { Cell.Set(); } public static void ByRef(ref int x) { Cell.Set(); } public static void Out(out int x) { Cell.Set(); x = 1; } public static T Any<T>(T x) { Cell.Set(); return x; } }
}", @"using System;
using System.Threading.Tasks;
using Acme;
public sealed class Mine : Base { }
public sealed class Mine2 : Base { public Mine2() : base() { } }
public sealed class Mine3 : Quiet { public void Run() { Inner(); } }
public static class C
{
    static void Constructed(Cell c) { Spec.Requires(c.V == 1); var b = new Base(); Spec.Assert(c.V == 1); }
    static void Inherited(Cell c) { Spec.Requires(c.V == 1); var b = new Mine(); Spec.Assert(c.V == 1); }
    static void Chained(Cell c) { Spec.Requires(c.V == 1); var b = new Mine2(); Spec.Assert(c.V == 1); }
    static void Protected(Cell c, Mine3 m) { Spec.Requires(c.V == 1); m.Run(); Spec.Assert(c.V == 1); }
    static void IndexGet(Cell c, Things t) { Spec.Requires(c.V == 1); var x = t[0]; Spec.Assert(c.V == 1); }
    static void IndexSet(Cell c, Things t) { Spec.Requires(c.V == 1); t[0] = 2; Spec.Assert(c.V == 1); }
    static void StaticSet(Cell c) { Spec.Requires(c.V == 1); Things.Level = 2; Spec.Assert(c.V == 1); }
    static void EventAdd(Cell c, Things t) { Spec.Requires(c.V == 1); t.Changed += () => { }; Spec.Assert(c.V == 1); }
    static void Operator(Cell c, Things t) { Spec.Requires(c.V == 1); var u = t + t; Spec.Assert(c.V == 1); }
    static void CompoundOperator(Cell c, Things t) { Spec.Requires(c.V == 1); t += t; Spec.Assert(c.V == 1); }
    static void Conversion(Cell c, Things t) { Spec.Requires(c.V == 1); int u = t; Spec.Assert(c.V == 1); }
    static void Deconstructed(Cell c, Things t) { Spec.Requires(c.V == 1); var (a, b) = t; Spec.Assert(c.V == 1); }
    static void MethodGroup(Cell c, Things t) { Spec.Requires(c.V == 1); Action a = t.Go; a(); Spec.Assert(c.V == 1); }
    static void InLambda(Cell c, Things t) { Spec.Requires(c.V == 1); Action a = () => t.Go(); a(); Spec.Assert(c.V == 1); }
    static void InLocal(Cell c, Things t) { Spec.Requires(c.V == 1); void L() { t.Go(); } L(); Spec.Assert(c.V == 1); }
    static void Conditional(Cell c, Things? t) { Spec.Requires(c.V == 1); t?.Go(); Spec.Assert(c.V == 1); }
    static void Looped(Cell c, Things t) { Spec.Requires(c.V == 1); for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i && i <= 3); t.Go(); } Spec.Assert(c.V == 1); }
    static void Helper(Things t) { t.Go(); }
    static void Nested(Cell c, Things t) { Spec.Requires(c.V == 1); Helper(t); Spec.Assert(c.V == 1); }
    static async Task Awaited(Cell c, Things t) { Spec.Requires(c.V == 1); await t.GoAsync(); Spec.Assert(c.V == 1); }
    static async Task AwaitedValue(Cell c, Things t) { Spec.Requires(c.V == 1); var x = await t.GiveAsync(); Spec.Assert(c.V == 1); }
    static void NotAwaited(Cell c, Things t) { Spec.Requires(c.V == 1); var x = t.GoAsync(); Spec.Assert(c.V == 1); }
    static void Enumerated(Cell c, Things t) { Spec.Requires(c.V == 1); foreach (var x in t.All()) { } Spec.Assert(c.V == 1); }
    static void OfStruct(Cell c, Small s) { Spec.Requires(c.V == 1); s.Go(); Spec.Assert(c.V == 1); }
    static void OfReadonly(Cell c, Small s) { Spec.Requires(c.V == 1); s.Look(); Spec.Assert(c.V == 1); }
    static void Extension(Cell c, Things t) { Spec.Requires(c.V == 1); t.Poke(); Spec.Assert(c.V == 1); }
    static void ByRef(Cell c) { Spec.Requires(c.V == 1); int x = 1; Ext.ByRef(ref x); Spec.Assert(c.V == 1); }
    static void ByOut(Cell c) { Spec.Requires(c.V == 1); Ext.Out(out var x); Spec.Assert(c.V == 1); }
    static void Generic(Cell c) { Spec.Requires(c.V == 1); Ext.Any(3); Spec.Assert(c.V == 1); }
    static void Quieted(Cell c, Quiet q) { Spec.Requires(c.V == 1); q.Hook(); Spec.Assert(c.V == 1); }
}");
            var proved = program.Methods.Where(m => m.Name.StartsWith("C.") && m.Name.Count(c => c == '.') == 1 && !m.Diagnostics.Any(d => d.IsError)).Select(m => m.Name).ToList();
            Assert.Equal(new[] { "C.Helper", "C.Quieted" }, proved.OrderBy(x => x));
        }
    }
}
