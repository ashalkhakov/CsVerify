using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using System.Text.RegularExpressions;
using System.Threading.Tasks;
using CsVerify.Verifier;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Xunit;
using Xunit.Abstractions;

namespace CsVerify.Tests.Fuzz
{
    /// <summary>
    /// .NET against the verifier, on small programs that combine C#'s features systematically: each form of a write, of each
    /// kind of place, in each kind of code that may run it; each way to compare two values, of each kind of type. A program
    /// is run, and what it observes is what .NET says it is; the verifier is then asked to prove that it is not. Where it
    /// does, its translation of C# is wrong (a false proof). The random programs of VerifierFuzzTests go deeper, but have
    /// only the combinations its generator was taught; here a new form, place or type is met with all the others at once.
    /// CI runs a sample of the grids. CSVERIFY_GRID=shard/of runs that part of them whole;
    /// CSVERIFY_PROBES=regex, only the programs of the files whose names match.
    /// </summary>
    public class RuntimeGridTests
    {
        private readonly ITestOutputHelper _out;
        public RuntimeGridTests(ITestOutputHelper output) { _out = output; }

        /// <summary>A program: members, code, and what is observed after it (an int or a bool).</summary>
        internal sealed class Probe
        {
            public string Name, Members = "", Code, Observed, Actual, Threw, Why;
            public bool Async;
        }

        [Fact]
        public void FalseProofs_StayRejected()
        {
            var programs = Programs("FalseProofs.txt");
            Run(programs, out _, out _);
            AreCSharp(programs);
        }

        private static void AreCSharp(List<Probe> programs) =>
            Assert.True(programs.All(p => p.Actual != null || p.Threw != null), "no C# any more: " + string.Join("; ", programs.Where(p => p.Actual == null && p.Threw == null).Select(p => p.Name)));

        /// <summary>What the rules that reject the false proofs leave alone: each of these is proved to be what it is.</summary>
        [Fact]
        public void WhatHolds_StaysProved()
        {
            var programs = Programs("StaysProved.txt");
            var proved = Run(programs, out _, out _);
            AreCSharp(programs);
            var not = programs.Where(p => !proved.Contains(p)).Select(p => p.Name + (p.Threw == null ? $" ({p.Actual}): {p.Why}" : " throws " + p.Threw)).ToList();
            Assert.True(not.Count == 0, string.Join("\n", not));
        }

        internal static List<Probe> Programs(string file) => File.ReadAllText(Data(file)).Replace("\r\n", "\n").Split("\n=== ").Skip(1).Select(x =>
        {
            var parts = x.Substring(x.IndexOf('\n') + 1).Split("\n---\n");
            var name = x.Substring(0, x.IndexOf('\n'));
            return new Probe { Name = name, Members = parts[0], Code = parts[1], Observed = parts[2].Trim(), Async = name.StartsWith("async") };
        }).Where(p => Regex.IsMatch(p.Name, Environment.GetEnvironmentVariable("CSVERIFY_PROBES") ?? "")).ToList();

        [Fact]
        public void Writes_AreSeenWhereverTheyRun()
        {
            Run(Sample(Writes(), 120), out _, out int exact);
            // (the test bites only if the verifier decides some)
            Assert.True(exact >= 5, $"only {exact} proved to be what they are");
        }

        [Fact]
        public void Equality_IsDotNets()
        {
            Run(Sample(Equality(), 120), out _, out int exact);
            Assert.True(exact >= 5, $"only {exact} proved to be what they are");
        }

        [Fact]
        public void WhatIsAssumedOfAnObject_IsProvedOfEach()
        {
            Run(Sample(Promises(), 150), out _, out int exact);
            Assert.True(exact >= 5, $"only {exact} proved to be what they are");
        }

        /// <summary>
        /// Every way to make an object of a class or record with an invariant (its own, or a base's), of a value that keeps
        /// the invariant and one that breaks it, met with every place that relies on it.
        /// </summary>
        internal static List<Probe> Promises()
        {
            const string holds = "[Invariant][Pure] protected bool V() => X > 0;";
            var kinds = new (string name, string types, string made)[]
            {
                ("an initializer", $"public class T {{ public int X {{ get; init; }} = 1; {holds} }}", "new T {{ X = {0} }}"),
                ("a constructor", $"public class T {{ public int X {{ get; }} public T(int x) {{ X = x; }} {holds} }}", "new T({0})"),
                ("a primary constructor", $"public class T(int x) {{ public int X {{ get; }} = x; {holds} }}", "new T({0})"),
                ("a readonly field", $"public class T {{ public readonly int X; public T(int x) {{ X = x; }} {holds} }}", "new T({0})"),
                ("a derived class's initializer", $"public class T {{ public int X {{ get; init; }} = 1; {holds} }} public class D : T {{ }}", "new D {{ X = {0} }}"),
                ("a derived class's constructor", $"public class T {{ public int X {{ get; init; }} = 1; {holds} }} public class D : T {{ public D(int x) {{ X = x; }} }}", "new D({0})"),
                ("a derived primary constructor", $"public class T(int x) {{ public int X {{ get; }} = x; {holds} }} public class D(int y) : T(y) {{ }}", "new D({0})"),
                ("a mutable derived class", $"public class T {{ public int X {{ get; init; }} = 1; {holds} }} public class D : T {{ public int Y; }}", "new D {{ X = {0}, Y = 2 }}"),
                ("a mutable derived class's constructor", $"public class T {{ public int X {{ get; init; }} = 1; {holds} }} public class D : T {{ public int Y; public D(int x) {{ X = x; Y = 2; }} }}", "new D({0})"),
                ("an abstract base", $"public abstract class T {{ public int X {{ get; init; }} = 1; {holds} }} public class D : T {{ public D(int x) {{ X = x; }} }}", "new D({0})"),
                ("a base's abstract property", $"public abstract class T {{ public abstract int X {{ get; }} {holds} }} public class D : T {{ public override int X {{ get; }} public D(int x) {{ X = x; }} }}", "new D({0})"),
                ("two levels", $"public class T {{ public int X {{ get; init; }} = 1; {holds} }} public class C : T {{ }} public class D : C {{ }}", "new D {{ X = {0} }}"),
                ("a second invariant", $"public class T {{ public int X {{ get; init; }} = 1; {holds} }} public class D : T {{ [Invariant][Pure] private bool W() => X < 100; }}", "new D {{ X = {0} }}"),
                ("a record", $"public record T(int X) {{ {holds} }}", "new T({0})"),
                ("a record's initializer", $"public record T {{ public int X {{ get; init; }} = 1; {holds} }}", "new T {{ X = {0} }}"),
                ("with", $"public record T(int X) {{ {holds} }}", "new T(1) with {{ X = {0} }}"),
                ("a derived record", $"public record T(int X) {{ {holds} }} public record D(int X, int Y) : T(X);", "new D({0}, 1)"),
            };
            var uses = new (string name, string members, string code, string observed)[]
            {
                ("read", "", "T t = {0};", "t.X > 0"),
                ("a parameter", "static bool G(T t) { Spec.Requires(t != null); Spec.Ensures<bool>(r => r == (t.X > 0)); return t.X > 0; }", "T t = {0}; bool g = G(t);", "g"),
                ("a parameter's promise", "static bool G(T t) { Spec.Requires(t != null); Spec.Ensures<bool>(r => r); return t.X > 0; }", "T t = {0}; bool g = G(t);", "g"),
                ("a function", "[Pure] static bool G(T t) { Spec.Requires(t != null); Spec.Ensures<bool>(r => r); return t.X > 0; }", "T t = {0}; bool g = G(t);", "g"),
                ("a result", "static T G() => {0};", "T t = G();", "t.X > 0"),
                ("an array", "", "T[] a = new T[] {{ {0} }};", "a[0].X > 0"),
                ("a field", "sealed class H { public T? F; }", "var h = new H(); h.F = {0};", "h.F!.X > 0"),
                ("a part", "sealed record P(T F);", "var p = new P({0});", "p.F.X > 0"),
                ("a type test", "", "object o = {0};", "o is T t && t.X > 0"),
                ("a lambda", "", "Func<T> f = () => {0};", "f().X > 0"),
            };
            var all = new List<Probe>();
            foreach (var (kind, types, made) in kinds)
                foreach (var (use, members, code, observed) in uses)
                    foreach (var value in new[] { "-1", "1" })
                    {
                        string Put(string x) => x.Replace("{0}", string.Format(made, value)).Replace("{{", "{").Replace("}}", "}");
                        all.Add(new Probe { Name = $"{kind}, {use}, {value}", Members = types + "\n" + (members.Contains("{0}") ? members.Replace("{0}", string.Format(made, value)) : members), Code = Put(code), Observed = observed });
                    }
            return all;
        }

        [Fact]
        public void AFunctionsAxioms_AreOfItsParametersTypes()
        {
            Run(Sample(Domains(), 150), out _, out int exact);
            Assert.True(exact >= 5, $"only {exact} proved to be what they are");
        }

        /// <summary>
        /// A function a specification applies to a term that is no value of its parameter's type (n + 1 past the range, a
        /// null suppressed, a record its invariant refuses): what the function says of values of that type then says
        /// nothing, however it says it, and wherever it is applied.
        /// </summary>
        internal static List<Probe> Domains()
        {
            // (a parameter's type, the code before, the argument, what no value of the type satisfies)
            var arguments = new (string type, string members, string before, string argument, string fact, string never)[]
            {
                ("int", "", "int n = int.MaxValue;", "n + 1", "x <= int.MaxValue", "n < int.MaxValue"),
                ("uint", "", "uint n = 0;", "n - 1", "x >= 0", "n > 0"),
                ("byte", "", "int n = 300;", "(byte)n", "x <= 255", "n <= 255"),
                ("long", "", "long n = long.MaxValue;", "n + 1", "x <= long.MaxValue", "n < long.MaxValue"),
                ("string", "", "string n = null!;", "n!", "x != null", "n != null"),
                ("R", "public sealed record R(int X) { [Invariant][Pure] private bool V() => X > 0; }", "int n = -1;", "new R(n)", "x == null || x.X > 0", "n > 0"),
                ("W", "public sealed record R(int X) { [Invariant][Pure] private bool V() => X > 0; } public sealed record W(R P);", "int n = -1;", "new W(new R(n))", "x == null || x.P == null || x.P.X > 0", "n > 0"),
            };
            var functions = new (string name, string text, string applied)[]
            {
                ("a postcondition", "[Pure] static bool Q({0} x) {{ Spec.Ensures<bool>(r => r); return {1}; }}", "Q({0})"),
                ("a body", "[Pure] static bool Q({0} x) => {1};", "Q({0})"),
                ("a constant", "[Pure] static int Q({0} x) {{ Spec.Ensures<int>(r => r == 1 && ({1})); return 1; }}", "Q({0}) == 1"),
                ("recursion", "[Pure] static bool Q({0} x, int k) {{ Spec.Requires(k >= 0); Spec.Ensures<bool>(r => r); Spec.Decreases(k); return k == 0 ? {1} : Q(x, k - 1); }}", "Q({0}, 2)"),
                ("an instance's", "sealed class F {{ [Pure] public bool Q({0} x) {{ Spec.Ensures<bool>(r => r); return {1}; }} }}", "new F().Q({0})"),
                ("a virtual one", "class F {{ [Pure] public virtual bool Q({0} x) {{ Spec.Ensures<bool>(r => r); return {1}; }} }} static F Make() {{ Spec.Ensures<F>(r => r != null); return new F(); }}", "f.Q({0})"),
                ("a ghost function", "[GhostFunction] static bool Q({0} x) {{ Spec.Ensures<bool>(r => r); return {1}; }}", "Q({0})"),
                ("an opaque result", "[Pure] static {0} Q({0} x) => x; [Pure] static bool S({0} x) {{ Spec.Ensures<bool>(r => r); return {1}; }}", "S(Q({0}))"),
            };
            var places = new (string name, string code)[]
            {
                ("asserted", "Spec.Assert({0});"),
                ("in a disjunction", "Spec.Assert({1} || {0});"),
                ("under a quantifier", "Spec.Assert(Spec.Forall(0, 3, i => {0}));"),
                ("in a loop's invariant", "for (int i = 0; i < 2; i++) {{ Spec.Invariant({0}); }}"),
                ("in a lemma's precondition", "L(n);"),
            };
            var all = new List<Probe>();
            foreach (var (type, members, before, argument, fact, never) in arguments)
                foreach (var (function, text, applied) in functions)
                    foreach (var (place, code) in places)
                    {
                        var application = string.Format(applied, argument);
                        var variable = before.Split(' ')[0];
                        all.Add(new Probe
                        {
                            Name = $"{function} of {type}, {place}",
                            Members = members + "\n" + string.Format(text, type, fact) + (place.Contains("lemma") && !application.StartsWith("f.")
                                ? $"\n[Conditional(\"CSVERIFY_SPEC\")][Lemma] static void L({variable} n) {{ Spec.Requires({application}); Spec.Ensures({never}); }}" : ""),
                            Code = before + (application.StartsWith("f.") ? " var f = Make(); " : " ") + string.Format(code, application, never),
                            Observed = never,
                        });
                    }
            return all;
        }

        [Fact]
        public void StaticInitialization_IsDotNets()
        {
            Run(Sample(Starts(), 120), out _, out int exact);
            Assert.True(exact >= 5, $"only {exact} proved to be what they are");
        }

        /// <summary>Every use that may be a type's first, with everything its initialization may do; and every way to read a static member too early.</summary>
        internal static List<Probe> Starts()
        {
            var effects = new (string name, string does, string set, string observed)[]
            {
                ("a static", "S.N = 5;", "S.N = 0;", "S.N"),
                ("an object", "S.O.N = 5;", "S.O.N = 0;", "S.O.N"),
                ("an array", "S.A[0] = 5;", "S.A[0] = 0;", "S.A[0]"),
                ("a callee's", "S.Set();", "S.N = 0;", "S.N"),
                ("a lambda's", "Action g = () => { S.N = 5; }; g();", "S.N = 0;", "S.N"),
                ("another type's", "U.F();", "S.N = 0;", "S.N"),
                ("an exception", "if (S.O.N == 0) { throw new InvalidOperationException(); }", "S.O.N = 0;", "r"),
            };
            var uses = new (string name, string members, string code)[]
            {
                ("a call", "", "T.F();"),
                ("a field read", "", "int u = T.V;"),
                ("a field written", "", "T.V = 3;"),
                ("a property", "", "int u = T.P;"),
                ("an operator", "", "T? t = null; int u = t + 1;"),
                ("an object", "", "var t = new T();"),
                ("a derived object", "public class D : T { }", "var t = new D();"),
                ("a static base", "public class D : T { public static void H() { F(); } }", "D.H();"),
                ("a lambda", "", "Action f = () => T.F(); f();"),
                ("a method group", "", "Action f = T.F; f();"),
                ("a local function", "", "void L() { T.F(); } L();"),
                ("a method", "static void M() { T.F(); }", "M();"),
                ("a pure method", "[Pure] static int M() { return T.V; }", "int u = M();"),
                ("a field's initializer", "sealed class H { public int X = T.V; }", "var h = new H();"),
                ("a default argument's callee", "static void M(int i = 1) { T.V = i; }", "M();"),
                ("a loop", "", "for (int i = 0; i < 2; i++) { T.F(); }"),
                ("a condition", "", "if (T.V > 7 || T.P > 7) { r = 2; }"),
                ("a using", "sealed class H : IDisposable { public void Dispose() { T.F(); } }", "using (new H()) { }"),
            };
            // (what the type's initialization changed isn't known, as it may have run before; what it doesn't change is)
            var all = (from e in effects from u in uses from observed in new[] { e.observed, "S.K" }
                       select new Probe
                       {
                           Name = $"{e.name}, by {u.name}, {observed}",
                           Members = $"public sealed class C {{ public int N; }}\npublic static class S {{ public static int N, K; public static readonly C O = new C(); public static readonly int[] A = new int[1]; public static void Set() {{ N = 5; }} }}\n" +
                                     $"public static class U {{ static U() {{ S.N = 5; }} public static void F() {{ }} }}\n" +
                                     $"public class T {{ static T() {{ {e.does} }} public static int V; public static int P => 1; public static void F() {{ }} public static int operator +(T? a, int b) => b; }}\n{u.members}",
                           Code = $"int r = 0; S.K = 7; {e.set}\ntry {{ {u.code} }} catch (TypeInitializationException) {{ r = 1; }}",
                           Observed = observed,
                       }).ToList();
            var kept = new (string name, string type, string value, string read)[]
            {
                ("a string", "string", "\"abc\"", "{0}.Length"),
                ("an array", "int[]", "new int[3]", "{0}.Length"),
                ("an integer", "int", "3", "{0}"),
                ("an object", "C", "new C()", "({0}.N + 3)"),
                ("a nullable", "string?", "\"abc\"", "({0} == null ? 0 : 3)"),
            };
            var members = new (string name, string text)[] { ("a readonly field", "public static readonly {0} X = {1};"), ("a field", "public static {0} X = {1};"), ("a property", "public static {0} X {{ get; }} = {1};") };
            var early = new (string name, string before, string after)[]
            {
                ("directly", "public static readonly int E = {0};", ""),
                ("by a method", "public static readonly int E = M(); static int M() { return {0}; }", ""),
                ("by an object", "sealed class H { public readonly int V; public H() { V = {0}; } } public static readonly int E = new H().V;", ""),
                ("by a lambda", "static readonly Func<int> G = () => {0}; public static readonly int E = G();", ""),
                ("by another type", "static class Z { public static readonly int V = {0}; public static void F() { } } public static readonly int E = Z.V;", ""),
                ("in time", "", "public static readonly int E = {0};"),
                ("in a loop", "public static readonly int E = Enumerable.Range(0, 2).Select(i => {0}).Sum();", ""),
            };
            all.AddRange(from k in kept from m in members from e in early
                         select new Probe
                         {
                             Name = $"{k.name} in {m.name}, read {e.name}",
                             Members = $"public sealed class C {{ public int N; }}\npublic static class T {{ {e.before.Replace("{0}", string.Format(k.read, "T.X"))}\n{string.Format(m.text, k.type, k.value)}\n{e.after.Replace("{0}", string.Format(k.read, "T.X"))} }}",
                             Code = "int k = T.E;",
                             Observed = e.name == "in time" ? "k > 3" : "k",
                         });
            return all;
        }

        [Fact]
        public void Filters_RunBeforeCleanup()
        {
            Run(Sample(Filters(), 120), out _, out int exact);
            Assert.True(exact >= 5, $"only {exact} proved to be what they are");
        }

        /// <summary>Every kind of cleanup, between every kind of throw and every kind of filter.</summary>
        internal static List<Probe> Filters()
        {
            var places = new (string name, string init, string place)[] { ("a local", "int n = 0;", "n"), ("a static", "S.N = 0;", "S.N"), ("a field", "var c = new C();", "c.N") };
            var throws = new (string name, string code)[]
            {
                ("a throw", "throw new InvalidOperationException();"),
                ("a callee's", "Throw();"),
                ("a lambda's", "Action t = () => throw new InvalidOperationException(); t();"),
                ("a rethrow", "try { throw new InvalidOperationException(); } catch (InvalidOperationException) { throw; }"),
                ("another", "try { throw new ArgumentException(); } catch (ArgumentException) { throw new InvalidOperationException(); }"),
            };
            var cleanups = new (string name, string code, bool async)[]
            {
                ("none", "{0} ", false),
                ("finally", "try {{ {0} }} finally {{ {1} = 1; }}", false),
                ("two", "try {{ try {{ {0} }} finally {{ {1} += 1; }} }} finally {{ {1} *= 3; }}", false),
                ("using", "using (new H(() => {{ {1} = 1; }})) {{ {0} }}", false),
                ("a finally that catches", "try {{ {0} }} finally {{ try {{ throw new ArgumentException(); }} catch (ArgumentException) {{ {1} = 1; }} }}", false),
                ("a catch of another", "try {{ try {{ {0} }} catch (ArgumentException) {{ {1} = 4; }} }} finally {{ {1} += 1; }}", false),
                ("a filter that refuses", "try {{ try {{ {0} }} catch (InvalidOperationException) when ({1} > 0) {{ {1} = 4; }} }} finally {{ {1} += 1; }}", false),
                ("a local function's", "void L() {{ try {{ {0} }} finally {{ {1} = 1; }} }} L();", false),
                ("a finally that awaits", "try {{ {0} }} finally {{ await Task.Yield(); {1} = 1; }}", true),
                ("a loop's", "for (int i = 0; i < 2; i++) {{ try {{ if (i == 1) {{ {0} }} }} finally {{ {1} += 1; }} }}", false),
            };
            var filters = new (string name, string text)[]
            {
                ("none", ""), ("not yet", "when ({0} == 0)"), ("done", "when ({0} == 1)"), ("a function", "when (Is0({0}))"),
                ("one that throws", "when (1 / {0} == 1)"), ("the exception's", "when (e != null && {0} < 1)"), ("one that writes", "when (({0} = {0} + 5) > 5)"),
            };
            return (from p in places from t in throws from c in cleanups from f in filters from after in new[] { "r", p.place }
                    select new Probe
                    {
                        Name = $"{t.name}, {c.name}, {f.name}, {p.name}, {after}",
                        Async = c.async,
                        Members = "public sealed class C { public int N; }\npublic static class S { public static int N; }\nstatic void Throw() { throw new InvalidOperationException(); }\n[Pure] static bool Is0(int i) => i == 0;\n" +
                                  (c.name == "using" ? "public sealed class H : IDisposable { readonly Action A; public H(Action a) { A = a; } public void Dispose() { A(); } }" : ""),
                        Code = $"int r = 0; {p.init}\ntry {{ {string.Format(c.code, t.code, p.place)} }}\ncatch (InvalidOperationException e) {string.Format(f.text, p.place)} {{ r = 1 + {p.place}; }}\ncatch (InvalidOperationException) {{ r = 10 + {p.place}; }}",
                        Observed = after,
                    }).ToList();
        }

        [Fact]
        public void ArrayStores_AreOfTheArraysOwnType()
        {
            Run(Sample(Covariance(), 120), out _, out int exact);
            Assert.True(exact >= 5, $"only {exact} proved to be what they are");
        }

        /// <summary>Every way to come by an array, with every way to write one.</summary>
        internal static List<Probe> Covariance()
        {
            var made = new (string name, string members, string code)[]
            {
                ("its own", "", "object[] a = new object[2];"),
                ("a conversion", "", "object[] a = new string[2];"),
                ("a cast", "", "object o = new string[2]; object[] a = (object[])o;"),
                ("as", "", "object o = new string[2]; object[] a = o as object[] ?? new object[1];"),
                ("a type test", "", "object o = new string[2]; object[] a = o is object[] x ? x : new object[1];"),
                ("a result", "static object[] M() { return new string[2]; }", "object[] a = M();"),
                ("a field", "sealed class H { public object[] F = new string[2]; }", "object[] a = new H().F;"),
                ("a generic one", "static object[] M<T>() where T : class { return new T[2]; }", "object[] a = M<string>();"),
                ("a parameter's type", "static object[] M<T>(T[] x) where T : class { return x; }", "object[] a = M(new string[2]);"),
                ("an element", "", "object[][] b = new object[][] { new string[2] }; object[] a = b[0];"),
                ("a jagged one", "", "object[][] b = new string[1][]; b[0] = new string[2]; object[] a = b[0];"),
                ("a delegate", "", "Func<string[]> g = () => new string[2]; Func<object[]> f = g; object[] a = f();"),
                ("a sequence", "", "IEnumerable<object[]> s = new List<string[]> { new string[2] }; object[] a = s.First();"),
                ("a tuple", "", "(object[] x, int y) t = (new string[2], 1); object[] a = t.x;"),
                ("a conditional", "", "int z = 1; object[] a = z == 1 ? new string[2] : new object[2];"),
                ("??", "", "string[]? q = new string[2]; object[] a = q ?? new object[2];"),
                ("a tuple taken apart", "", "(string[], int) t = (new string[2], 1); (object[] a, int k) = t;"),
                ("a switch", "", "int z = 1; object[] a = z switch { 1 => new string[2], _ => new object[2] };"),
                ("an out parameter", "static void M(out object[] x) { x = new string[2]; }", "M(out object[] a);"),
            };
            var writes = new (string name, string members, string code)[]
            {
                ("=", "", "a[0] = new object();"),
                ("= null", "", "a[0] = null!;"),
                ("??=", "", "a[0] ??= new object();"),
                ("a tuple", "", "(a[0], _) = (new object(), 1);"),
                ("ref", "static void W(ref object x) { x = new object(); }", "W(ref a[0]);"),
                ("ref local", "", "ref object x = ref a[0]; x = new object();"),
                ("out", "static void W(out object x) { x = new object(); }", "W(out a[0]);"),
                ("a callee", "static void W(object[] x) { Spec.Requires(x.Length > 0); x[0] = new object(); }", "W(a);"),
                ("a lambda", "", "Action w = () => { a[0] = new object(); }; w();"),
                ("a list", "", "IList<object> l = a; l[0] = new object();"),
                ("a list not generic", "", "System.Collections.IList l = a; l[0] = new object();"),
                ("a span", "", "Span<object> x = a; x[0] = new object();"),
                ("AsSpan", "", "a.AsSpan()[0] = new object();"),
                ("AsMemory", "", "a.AsMemory().Span[0] = new object();"),
                ("a segment", "", "var x = new ArraySegment<object>(a); x[0] = new object();"),
                ("Fill", "", "Array.Fill(a, new object());"),
                ("Copy", "", "Array.Copy(new object[] { new object() }, a, 1);"),
                ("SetValue", "", "a.SetValue(new object(), 0);"),
                ("Exchange", "", "Interlocked.Exchange(ref a[0], new object());"),
                ("a read", "", "object? x = a[0];"),
                ("a callee that reads", "static int R(object[] x) => x.Length;", "int k = R(a);"),
                ("a loop that reads", "", "int k = 0; for (int i = 0; i < a.Length; i++) { if (a[i] != null) { k = 1; } }"),
                ("a comparison", "", "bool k = a == null || a.Length == 0;"),
            };
            return (from m in made from w in writes
                    select new Probe { Name = $"{m.name}, {w.name}", Members = $"{m.members}\n{w.members}", Code = $"{m.code}\n{w.code}", Observed = "a.Length" }).ToList();
        }

        [Fact]
        public void Queries_ReadWhatWasMade()
        {
            Run(Sample(Reads(), 110), out _, out int exact);
            Assert.True(exact >= 20, $"only {exact} proved to be what they are");
        }

        /// <summary>Every way to make what a query reads (with what is done to it as it is made), with every way to read it: read once, as it is.</summary>
        internal static List<Probe> Reads()
        {
            var made = new (string name, string members, string before, string value)[]
            {
                ("a list with an initializer", "", "", "new List<int> { 1, 2 }"),
                ("an array", "", "", "new[] { 1, 2 }"),
                ("a list", "", "", "new List<int>()"),
                ("a list of a list", "", "", "new List<int>(new List<int> { 1, 2 }) { 3 }"),
                ("a set", "", "", "new HashSet<int> { 1, 2 }"),
                ("a queue", "", "var q = new Queue<int>(); q.Enqueue(1);", "q"),
                ("a list changed", "", "var q = new List<int> { 1 }; q.Add(2);", "q"),
                ("a list, conditional", "", "bool c = true;", "(c ? new List<int> { 1 } : new List<int>())"),
                ("a list, ??", "", "List<int>? q = null;", "(q ?? new List<int> { 1 })"),
                ("a method's", "static int Calls = 0; static List<int> M() { Spec.Ensures<List<int>>(r => r.Count == 1); Calls++; return new List<int> { 1 }; }", "", "M()"),
                ("a method's sequence", "static int Calls = 0; static IEnumerable<int> M() { Calls++; return new List<int> { 1 }; }", "", "M()"),
                ("a query's list", "", "", "new List<int> { 1, 2 }.Where(x => x > 1).ToList()"),
                ("a query", "", "", "new List<int> { 1, 2 }.Where(x => x > 1)"),
                ("a query of a list changed", "", "var q = new List<int> { 1 }; var w = q.Where(x => x > 0); q.Add(2);", "w"),
                ("a dictionary's values", "", "", "new Dictionary<int, int> { [1] = 2 }.Values"),
                ("a property's", "static List<int> P => new List<int> { 1 };", "", "P"),
            };
            var read = new (string name, string code)[]
            {
                ("Select, ToList", "int k = V.Select(x => x).ToList().Count;"),
                ("Select, a conditional in it", "int z = 1; int k = V.Select(x => x).Count(x => x > (z > 0 ? 0 : 1));"),
                ("Count", "int k = V.Count();"),
                ("Count of some", "int k = V.Count(x => x > 0);"),
                ("Any", "bool k = V.Any();"),
                ("Contains", "bool k = V.Contains(1);"),
                ("Concat", "int z = 1; int k = V.Concat(z > 0 ? new List<int> { 5 } : new List<int>()).Count();"),
                ("Append", "int k = V.Append(3).Count();"),
                ("Take", "int k = V.Take(1).ToList().Count;"),
                ("a foreach", "int k = 0; foreach (var x in V) { k = 1; }"),
                ("a list made of it", "int k = new List<int>(V).Count;"),
                ("AddRange", "var l = new List<int>(); l.AddRange(V); int k = l.Count;"),
                ("FirstOrDefault", "int k = V.FirstOrDefault();"),
            };
            return (from m in made from r in read
                    select new Probe { Name = $"{m.name}, {r.name}", Members = m.members, Code = m.before + "\n" + r.code.Replace("V", m.value), Observed = m.members.Contains("Calls") ? "(k, Calls)" : "k" }).ToList();
        }

        [Fact]
        public void NoNull_IsWhereATypeSaysThereIsNone()
        {
            // (those without a null, all of them: none is reported, but where a type that allows null is taken for one that
            // doesn't, or the value is a field of a type parameter's type, of which nothing is assumed)
            var programs = Sample(Nulls(), 110).Concat(Nulls().Where(p => p.Name.StartsWith("none,"))).DistinctBy(p => p.Name).ToList();
            Run(programs, out _, out _);
            Assert.Empty(programs.Where(p => p.Name.StartsWith("none,") && p.Name is not ("none, a list of nullables" or "none, an array of nullables" or "none, an object" or "none, a generic class") && p.Why?.Contains("CSV1014") == true).Select(p => p.Name + ": " + p.Why));
        }

        /// <summary>Every way to come by a null (or no null) of a type that says there is none, with every way for a value to go from there to where it is read.</summary>
        internal static List<Probe> Nulls()
        {
            var made = new (string name, string members, string value)[]
            {
                ("none", "", "\"ab\""),
                ("null!", "", "null!"),
                ("default", "", "default(string)!"),
                ("an array's", "", "new string[1][0]"),
                ("a struct's", "struct Z { public string N; }", "new Z().N"),
                ("a tuple's", "", "default((string, int)).Item1"),
                ("a generic method's", "static X Nil<X>() => default!;", "Nil<string>()"),
                ("a nullable one's", "static string? Q() => null;", "Q()!"),
                ("a list's", "", "new List<string>().FirstOrDefault()!"),
            };
            // (V is the value, r what is read)
            var ways = new (string name, string members, string code)[]
            {
                ("a local", "", "string r = V;"),
                ("a parameter", "static int L(string x) => x.Length; static string P(string x) { int k = L(x); return x; }", "string r = P(V);"),
                ("a list", "", "var l = new List<string>(); l.Add(V); string r = l[0];"),
                ("a list's initializer", "", "var l = new List<string> { V }; string r = l[0];"),
                ("a list, each", "", "var l = new List<string> { V }; string r = \"\"; foreach (var x in l) { r = x; }"),
                ("an array", "", "var a = new[] { V }; string r = a[0];"),
                ("an array's cell", "", "var a = new string[1]; a[0] = V; string r = a[0];"),
                ("an array, a sequence", "static string F(IEnumerable<string> s) { string r = \"\"; foreach (var x in s) { r = x; } return r; }", "string r = F(new[] { V });"),
                ("an array, a list's interface", "static string F(IReadOnlyList<string> s) { return s.Count > 0 ? s[0] : \"\"; }", "string r = F(new[] { V });"),
                ("a sequence, its array written after", "static string F(IReadOnlyList<string> s) { return s.Count > 0 ? s[0] : \"\"; }", "var a = new[] { \"a\" }; IReadOnlyList<string> s = a; a[0] = V; string r = F(s);"),
                ("params", "static string F(params string[] s) { return s.Length > 0 ? s[0] : \"\"; }", "string r = F(V);"),
                ("params, an array", "static string F(params string[] s) { return s.Length > 0 ? s[0] : \"\"; }", "var a = new string[1]; a[0] = V; string r = F(a);"),
                ("ToList", "", "var l = new[] { V }.ToList(); string r = l[0];"),
                ("Where, ToList", "", "var l = new[] { V }.Where(x => true).ToList(); string r = l.Count > 0 ? l[0] : \"\";"),
                ("Select", "", "var l = new[] { 1 }.Select(x => V).ToList(); string r = l.Count > 0 ? l[0] : \"\";"),
                ("Select itself", "", "string r = \"\"; foreach (var x in new[] { V }.Select(x => x)) { r = x; }"),
                ("GroupBy", "", "string r = \"\"; foreach (var g in new[] { V }.GroupBy(x => 1)) { foreach (var x in g) { r = x; } }"),
                ("Append", "", "string r = \"\"; foreach (var x in new List<string>().Append(V)) { r = x; }"),
                ("Repeat", "", "string r = \"\"; foreach (var x in Enumerable.Repeat<string>(V, 2)) { r = x; }"),
                ("ToHashSet", "", "string r = \"\"; foreach (var x in new[] { V }.ToHashSet()) { r = x; }"),
                ("a dictionary's value", "", "var d = new Dictionary<int, string>(); d[1] = V; string r = d[1];"),
                ("a dictionary's values", "", "var d = new Dictionary<int, string>(); d[1] = V; string r = \"\"; foreach (var x in d.Values) { r = x; }"),
                ("a dictionary's pair", "", "var d = new Dictionary<int, string>(); d[1] = V; string r = \"\"; foreach (var x in d) { r = x.Value; }"),
                ("a queue", "", "var q = new Queue<string>(); q.Enqueue(V); string r = q.Dequeue();"),
                ("a tuple", "static string F((string, int) t) => t.Item1;", "string r = F((V, 1));"),
                ("a list of tuples", "", "var l = new List<(string, int)> { (V, 1) }; string r = l[0].Item1;"),
                ("a struct", "struct A { public string N; } static string F(A a) { return a.N; }", "var a = new A { N = V }; string r = F(a);"),
                ("a struct, not set", "struct A { public string N; } static string F(A a) { return a.N; }", "var b = new A[1]; string r = V; r = F(b[0]);"),
                ("a list of structs", "struct A { public string N; }", "var l = new List<A> { default }; string r = V; r = l[0].N;"),
                ("a field", "sealed class A { public string N = \"\"; }", "var a = new A(); a.N = V; string r = a.N;"),
                ("a static", "static string N = \"\";", "N = V; string r = N;"),
                ("a record", "sealed record A(string N);", "var a = new A(V); string r = a.N;"),
                ("a generic class", "sealed class A<X> { public X N; public A(X n) { N = n; } }", "var a = new A<string>(V); string r = a.N;"),
                ("a generic list", "static List<X> One<X>(X x) { var l = new List<X>(); l.Add(x); return l; }", "var l = One<string>(V); string r = l.Count > 0 ? l[0] : \"\";"),
                ("a generic default", "static List<X> One<X>(X x) { var l = new List<X>(); l.Add(default!); return l; }", "var l = One<string>(V); string r = l.Count > 0 ? l[0] : \"\";"),
                ("a generic result", "static X Same<X>(X x) { return x; }", "string r = Same<string>(V);"),
                ("a lambda's result", "", "Func<string> f = () => V; string r = f();"),
                ("a method made a delegate", "static string M() { return V; }", "Func<string> f = M; string r = f();"),
                ("a lambda's argument", "", "Func<string, int> f = x => x.Length; int k = f(V); string r = V;"),
                ("yield", "static IEnumerable<string> S() { yield return V; }", "string r = \"\"; foreach (var x in S()) { r = x; }"),
                ("a generic yield", "static IEnumerable<X> S<X>(X x) { yield return x; }", "string r = \"\"; foreach (var x in S<string>(V)) { r = x; }"),
                ("ref", "static void W(ref string x) { x = V; }", "string r = \"\"; W(ref r);"),
                ("ref, a cell", "static void W(ref string x) { x = V; }", "var a = new[] { \"\" }; IReadOnlyList<string> s = a; W(ref a[0]); string r = s.First();"),
                ("out", "static void W(out string x) { x = V; }", "W(out string r);"),
                ("a list of nullables", "static string F(List<string> l) { return l.Count > 0 ? l[0] : \"\"; }", "var l = new List<string?> { V }; string r = F(l!);"),
                ("an object", "", "object o = new List<string?> { V }; string r = ((List<string>)o).First();"),
                ("an array of nullables", "", "var a = new[] { \"\" }; string?[] b = a; b[0] = V; IReadOnlyList<string> s = a; string r = s.First();"),
                ("Array.Clear", "", "var a = new[] { V }; IReadOnlyList<string> s = a; Array.Clear(a, 0, 1); string r = s.First();"),
                ("Array.Fill", "", "var a = new string[1]; Array.Fill(a, V); IReadOnlyList<string> s = a; string r = s.First();"),
                ("Array.Resize", "", "var a = new[] { V }; Array.Resize(ref a, 2); string r = a[1];"),
                ("a span", "", "var a = new[] { \"\" }; IReadOnlyList<string> s = a; Span<string> x = a; x[0] = V; string r = s.First();"),
                ("a memory", "", "var a = new[] { V }; Memory<string> x = a; string r = x.Span[0];"),
                ("async", "static async Task<string> M() { await Task.Yield(); return V; }", "string r = await M();"),
                ("async tuple", "static async Task<(string, int)> M() { await Task.Yield(); return (V, 1); }", "var t = await M(); string r = t.Item1;"),
            };
            return (from m in made from w in ways
                    select new Probe
                    {
                        Name = $"{m.name}, {w.name}",
                        Members = m.members + "\n" + w.members.Replace("V;", m.value + ";").Replace("(V, 1)", $"({m.value}, 1)"),
                        Code = System.Text.RegularExpressions.Regex.Replace(w.code, @"\bV\b", _ => m.value) + "\nint n = r.Length;",
                        Observed = "n",
                        Async = w.name.StartsWith("async"),
                    }).ToList();
        }

        internal static string Data(string file) => Path.Combine(Harness.RepoRoot(), "tests", "CsVerify.Tests", "Fuzz", file);

        internal static List<Probe> Sample(List<Probe> all, int count)
        {
            var random = new Random(7);
            all = all.OrderBy(_ => random.Next()).ToList();
            return Environment.GetEnvironmentVariable("CSVERIFY_GRID")?.Split('/') is { Length: 2 } part
                ? all.Where((_, i) => i % int.Parse(part[1]) == int.Parse(part[0])).ToList() : all.Take(count).ToList();
        }

        internal const string Usings = "#nullable enable annotations\nusing System; using System.Collections.Generic; using System.Diagnostics; using System.Linq; using System.Threading; using System.Threading.Tasks; using CsVerify;\n";

        internal static string Class(string name, Probe p, string tail, string returns) =>
            $"public static class {name}\n{{\n{p.Members}\n public static {(!p.Async ? returns : returns == "void" ? "async Task" : $"async Task<{returns}>")} Run()\n {{\n{p.Code}\n{tail}\n }}\n}}\n";

        internal static CSharpCompilation Compile(List<Probe> probes, string types) => CSharpCompilation.Create("Grid" + Guid.NewGuid().ToString("N"),
            probes.Select((p, i) => CSharpSyntaxTree.ParseText(Usings + Class("K" + i, p, $"return {p.Observed};", "object"), new CSharpParseOptions(LanguageVersion.Latest), "K" + i))
                .Append(CSharpSyntaxTree.ParseText(Usings + types, new CSharpParseOptions(LanguageVersion.Latest), "types")),
            Engine.FrameworkReferences().Append(MetadataReference.CreateFromFile(typeof(Spec).Assembly.Location)),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, checkOverflow: true));

        /// <summary>Runs the programs that are C# (a grid has some that aren't), then asks the verifier of each whether it is what it isn't, and what it is.</summary>
        /// <returns>The programs proved to be what they are.</returns>
        private List<Probe> Run(List<Probe> probes, out int ran, out int exact)
        {
            var proved = new List<Probe>();
            var types = File.ReadAllText(Data("GridTypes.txt"));
            var wrong = Compile(probes, types).GetDiagnostics().Where(d => d.Severity == DiagnosticSeverity.Error).Select(d => d.Location.SourceTree.FilePath).ToHashSet();
            Assert.DoesNotContain("types", wrong);
            probes = probes.Where((_, i) => !wrong.Contains("K" + i)).ToList();
            var bytes = new MemoryStream();
            var emitted = Compile(probes, types).Emit(bytes);
            Assert.True(emitted.Success, string.Join("\n", emitted.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error).Take(5)));
            var program = Assembly.Load(bytes.ToArray());
            for (int i = 0; i < probes.Count; i++)
            {
                try
                {
                    var seen = program.GetType("K" + i).GetMethod("Run").Invoke(null, null);
                    seen = seen is Task<object> later ? later.GetAwaiter().GetResult() : seen;
                    probes[i].Actual = Regex.Replace(seen.ToString(), "True|False", m => m.Value.ToLowerInvariant());
                }
                catch (Exception e)
                {
                    probes[i].Threw = (e.InnerException ?? e).GetType().Name;
                }
            }
            (ran, exact) = (probes.Count, 0);
            var wrongly = new List<string>();
            foreach (var batch in probes.Select((p, i) => (p, i)).Chunk(60))
            {
                // (each program is a file of its own: what is reported in it is the program's, its members' too)
                var files = new List<(string, string)> { ("types.cs", Usings + types) };
                foreach (var (p, i) in batch)
                {
                    // (one that throws: verified at all, it is said not to)
                    files.Add(($"F{i}.cs", Usings + Class("F" + i, p, p.Threw != null ? "" : $"Spec.Assert(!(({p.Observed}) == {p.Actual}));", "void")));
                    if (p.Threw == null)
                        files.Add(($"T{i}.cs", Usings + Class("T" + i, p, $"Spec.Assert(({p.Observed}) == {p.Actual});", "void")));
                }
                var result = Engine.VerifySources(files, new VerifierOptions { CheckOverflow = true, TimeoutMs = 2000, MethodBudgetMs = 4000 });
                Assert.Empty(result.CompilationErrors);
                Assert.Null(result.BoogieFailure);
                // (file:line, a lambda's file:line:column)
                var units = result.Methods.ToLookup(m => m.Declared == null ? "" : m.Declared.Split(':')[0]);
                // (what the programs rely on of the types they use is proved, or [Trusted] and true)
                Assert.Empty(units["types.cs"].Concat(units[""]).Where(m => !m.Verified).Select(m => m.Name + ": " + m.Diagnostics.FirstOrDefault(d => d.IsError)?.Message));
                bool Verified(string name) => units[name + ".cs"].Any(m => m.Name == name + ".Run") && units[name + ".cs"].All(m => m.Verified) && !result.AnalyzerErrors.Any(e => Path.GetFileName(e.Span.Path) == name + ".cs");
                foreach (var (p, i) in batch)
                {
                    if (Verified("F" + i))
                        wrongly.Add($"{p.Name}: {(p.Threw != null ? "it throws " + p.Threw + ", and is verified" : $"{p.Observed} is {p.Actual}, and proved not to be")}\n{p.Members}\n{p.Code}");
                    else if (p.Threw == null && Verified("T" + i))
                    {
                        exact++;
                        proved.Add(p);
                    }
                    else if (p.Threw == null)
                    {
                        p.Why = string.Join("; ", units["T" + i + ".cs"].SelectMany(m => m.Diagnostics.Where(d => d.IsError).Select(d => $"{m.Name}: {d.Id} {d.Message}")).Take(3));
                    }
                }
            }
            _out.WriteLine($"{ran} programs, {wrongly.Count} false proofs, {exact} proved to be what they are");
            Assert.True(wrongly.Count == 0, $"{wrongly.Count} false proofs:\n\n" + string.Join("\n\n", wrongly));
            return proved;
        }

        internal static List<Probe> Writes()
        {
            // (each place: the variable it is in, which other code is handed)
            var places = new (string name, string type, string root, string init, string place)[]
            {
                ("local", "int", "n", "int n = 1;", "n"),
                ("struct field", "S", "s", "S s = new S(); s.N = 1;", "s.N"),
                ("nested struct", "SS", "t", "SS t = new SS(); t.In.N = 1;", "t.In.N"),
                ("tuple", "(int a, int b)", "t", "(int a, int b) t = (1, 0);", "t.a"),
                ("class field", "C", "c", "var c = new C(); c.N = 1;", "c.N"),
                ("struct in class", "C", "c", "var c = new C(); c.St.N = 1;", "c.St.N"),
                ("property", "C", "c", "var c = new C(); c.P = 1;", "c.P"),
                ("static", "int", "unused", "int unused = 0; G.Stat = 1;", "G.Stat"),
                ("cell", "int[]", "xs", "var xs = new int[2]; xs[0] = 1;", "xs[0]"),
                ("struct cell", "S[]", "ss", "var ss = new S[2]; ss[0].N = 1;", "ss[0].N"),
                ("list", "List<int>", "l", "var l = new List<int>(); l.Add(1);", "l[0]"),
                ("dictionary", "Dictionary<int, int>", "d", "var d = new Dictionary<int, int>(); d[0] = 1;", "d[0]"),
            };
            var forms = new (string name, string s)[]
            {
                ("=", "X = 2;"),
                ("+=", "X += 1;"),
                ("x++", "X++;"),
                ("--x", "--X;"),
                ("(x,_)=", "(X, _) = (2, 0);"),
                ("nested tuple", "((_, X), _) = ((0, 2), 0);"),
                ("out", "H.Set(out X);"),
                ("ref", "H.Inc(ref X);"),
                ("ref local", "ref int r = ref X; r = 2;"),
                ("foreach tuple", "foreach ((X, _) in new[] { (2, 0) }) { }"),
                ("this ref", "X.Bump();"),
                ("Interlocked", "Interlocked.Increment(ref X);"),
                ("Deconstruct", "(X, _) = new D();"),
                ("in condition", "if ((X = 2) > 5) { }"),
                ("|=", "X |= 2;"),
                ("ref return", "H.Same(ref X) = 2;"),
                ("ref ?:", "(H.Yes ? ref X : ref X) = 2;"),
                ("nested =", "int z = X = 2;"),
            };
            var contexts = new (string name, string s, bool async)[]
            {
                ("direct", "{ X }", false),
                ("lambda", "Action f = () => { X }; f();", false),
                ("local function", "void F() { X } F();", false),
                ("handed lambda", "H.Call(() => { X });", false),
                ("List.ForEach", "new List<int> { 1 }.ForEach(e => { X });", false),
                ("Select", "var q = new[] { 1 }.Select(e => { X return e; }).ToList();", false),
                ("for", "for (int i = 0; i < 1; i++) { X }", false),
                ("foreach", "foreach (var e in new[] { 1 }) { X }", false),
                ("finally", "try { } finally { X }", false),
                ("catch", "try { throw new Exception(); } catch (Exception) { X }", false),
                ("async local function", "async Task F() { await Task.Yield(); X } await F();", true),
                ("Task.Run", "await Task.Run(() => { X });", true),
                ("WhenAll", "await Task.WhenAll(Task.Run(() => { X }), Task.Run(() => { }));", true),
                ("lambda in lambda", "Action f = () => { Action g = () => { X }; g(); }; f();", false),
                ("multicast", "Action f = () => { }; f += () => { X }; f();", false),
                ("method group", "void F() { X } Action f = F; f();", false),
                ("held in object", "var h = new Hold(() => { X }); h.Go();", false),
                ("getter", "var h = new Hold(() => { X }); int g = h.Get;", false),
                ("operator", "var h = new Hold(() => { X }); int g = h + 1;", false),
                ("Dispose", "using (new Hold(() => { X })) { }", false),
                ("constructor", "var h = new Runs(() => { X });", false),
                ("Lazy", "var h = new Lazy<int>(() => { X return 0; }); int g = h.Value;", false),
                ("iterator", "IEnumerable<int> F() { X yield return 1; } foreach (var e in F()) { }", false),
                ("conversion", "var h = new Hold(() => { X }); int g = h;", false),
            };
            // (and in members of their own: what a call of each changes is what its code is found to write)
            var members = new (string name, string member, string use)[]
            {
                ("method", "static void W(ref T V) { X }", "W(ref V);"),
                ("two methods that call each other", "static void W(ref T V, int k) { if (k > 0) { U(ref V, k - 1); } X } static void U(ref T V, int k) { if (k > 0) { W(ref V, k - 1); } }", "U(ref V, 1);"),
                ("a class's getter", "sealed class A { public T V; public A(T v) { V = v; } public int Go { get { X return 0; } } }", "var a = new A(V); a.V = V; int g = a.Go; V = a.V;"),
                ("a class's operator", "sealed class A { public T V; public A(T v) { V = v; } public static A operator +(A a, int k) { a.Go(); return a; } void Go() { X } }", "var a = new A(V); a.V = V; a += 1; V = a.V;"),
                ("a class's Dispose", "sealed class A : IDisposable { public T V; public A(T v) { V = v; } public void Dispose() { X } }", "var a = new A(V); a.V = V; using (a) { } V = a.V;"),
                ("a struct's method", "struct A { public T V; public void Go() { X } }", "var a = new A(); a.V = V; a.Go(); V = a.V;"),
                ("a struct's getter", "struct A { public T V; public int Go { get { X return 0; } } }", "var a = new A(); a.V = V; int g = a.Go; V = a.V;"),
                ("a primary constructor's parameter", "sealed class A(T V) { public void Go() { X } public T Now => V; }", "var a = new A(V); a.Go(); V = a.Now;"),
            };
            static string At(string form, string place) => "unchecked { " + form.Replace("X", place) + " }";
            string Named(string text, string type, string root) => Regex.Replace(Regex.Replace(text, @"\bT\b", type), @"\bV\b", root);
            return (from p in places from f in forms from c in contexts
                    select new Probe { Name = $"{p.name} | {f.name} | {c.name}", Code = $"{p.init}\n{c.s.Replace("X", At(f.s, p.place))}\nint seen = {p.place};", Observed = "seen", Async = c.async })
                .Concat(from p in places from f in forms from m in members
                        select new Probe { Name = $"{p.name} | {f.name} | {m.name}", Members = Named(m.member, p.type, p.root).Replace("X", At(f.s, p.place)), Code = $"{p.init}\n{Named(m.use, p.type, p.root)}\nint seen = {p.place};", Observed = "seen" }).ToList();
        }

        internal static List<Probe> Equality()
        {
            var types = new (string t, string[] vs)[]
            {
                ("int", new[] { "1", "2" }),
                ("double", new[] { "double.NaN", "0.0", "-0.0" }),
                ("float", new[] { "float.NaN", "-0f", "0f" }),
                ("decimal", new[] { "1.0m", "1.00m" }),
                ("string", new[] { "\"a\"", "new string('a', 1)", "null" }),
                ("int?", new[] { "null", "1" }),
                ("double?", new[] { "null", "double.NaN" }),
                ("Plain", new[] { "new Plain(1)", "null" }),
                ("Own", new[] { "new Own(1)", "new Own(2)", "null" }),
                ("OwnBase", new[] { "new Own(1)", "new OwnBase()" }),
                ("IThing", new[] { "new Own(1)", "new Plain(1)", "null" }),
                ("object", new[] { "new Own(1)", "(object)1", "(object)1L", "(object)double.NaN", "\"a\"", "null", "(object)new S { N = 1 }", "(object)new Rec(1)" }),
                ("Rec", new[] { "new Rec(1)", "null", "new Rec(2)" }),
                ("RecD", new[] { "new RecD(double.NaN)", "new RecD(-0.0)", "new RecD(0.0)" }),
                ("RecArr", new[] { "new RecArr(new[] { 1 })" }),
                ("BaseRec", new[] { "new BaseRec(1)", "new DerRec(1, 2)", "new DerRec(1, 3)" }),
                ("RecOwn", new[] { "new RecOwn(new Own(1))" }),
                ("RecObj", new[] { "new RecObj(new Own(1))", "new RecObj(1)", "new RecObj(null)" }),
                ("S", new[] { "new S { N = 1 }", "default(S)" }),
                ("SD", new[] { "new SD { X = double.NaN }", "new SD { X = -0.0 }", "new SD { X = 0.0 }" }),
                ("RS", new[] { "new RS(1)" }),
                ("RSOwn", new[] { "new RSOwn(new Own(1))" }),
                ("Odd", new[] { "new Odd(1)", "new Odd(2)" }),
                ("OpOnly", new[] { "new OpOnly(1)" }),
                ("(int, string)", new[] { "(1, \"a\")", "(1, null)" }),
                ("(double, Own)", new[] { "(double.NaN, new Own(1))", "(-0.0, null)" }),
                ("Hue", new[] { "Hue.Red", "Hue.Also" }),
                ("int[]", new[] { "new[] { 1 }" }),
                ("DateTime", new[] { "new DateTime(5, DateTimeKind.Utc)", "new DateTime(5, DateTimeKind.Local)" }),
                ("Func<int>", new[] { "K.F" , "null" }),
                ("Uri", new[] { "new Uri(\"http://a/#x\")", "new Uri(\"http://a/#y\")" }),
                ("List<int>", new[] { "new List<int> { 1 }" }),
                ("Type", new[] { "typeof(int)", "typeof(string)" }),
            };
            var obs = new[] { "a == b", "a != b", "a.Equals(b)", "Equals(a, b)", "((object)a) == ((object)b)", "ReferenceEquals(a, b)", "((object)a).Equals(b)", "((object)a) == null", "a is null", "EqualityComparer<T>.Default.Equals(a, b)", "new List<T> { a }.Contains(b)", "new List<object> { a }.Contains(b)", "new T[] { a }.Contains(b)", "((ICollection<T>)new List<T> { a }).Contains(b)", "((IEnumerable<T>)new List<T> { a }).Contains(b)",
                "new HashSet<T> { a }.Contains(b)", "new[] { a, b }.Distinct().Count()", "new[] { (object)a, b }.Distinct().Count()", "new List<T> { a }.IndexOf(b)", "new[] { a }.SequenceEqual(new[] { b })", "new[] { a, b }.GroupBy(x => x).Count()", "new[] { a }.Except(new[] { b }).Count()", "new[] { a }.Union(new[] { b }).Count()", "Array.IndexOf(new[] { a }, b)", "(a, 1) == (b, 1)", "(a, 1).Equals((b, 1))", "new Dictionary<T, int> { [a] = 1 }.ContainsKey(b)", "new Wrap<T>(a) == new Wrap<T>(b)", "new Wrap<T>(a).Equals(new Wrap<T>(b))", "Gen.Same(a, b)", "Gen.Is<T, int>(a)", "a is object", "((object)a) is IThing", "((object)a) is int", "Gen.Null(a)", "new { V = a }.Equals(new { V = b })", "Gen.Box(a) == null", "a?.Equals(b) == true" };
            var list = new List<Probe>();
            foreach (var (t, vs) in types)
            for (int i = 0; i < vs.Length; i++)
                    for (int j = 0; j < vs.Length; j++)
                        foreach (var o in obs)
                        {
                            string ob = Regex.Replace(o, @"\bT\b", t);
                            list.Add(new Probe { Name = $"{t} | {vs[i]} , {vs[j]} | {ob}", Code = $"{t} a = {vs[i]}; {t} b = {vs[j]}; var seen = {ob};", Observed = "seen" });
                            if (i == j) list.Add(new Probe { Name = $"{t} | same {vs[i]} | {ob}", Code = $"{t} a = {vs[i]}; {t} b = a; var seen = {ob};", Observed = "seen" });
                        }
            return list;
        }
    }
}
