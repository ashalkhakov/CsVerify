using System.Linq;
using CsVerify.Verifier;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// What code writes has one definition (Verifier.Writes). Of a variable the compiler has its own answer, its data-flow
    /// analysis: the definition gives the same one of every form of a write, and so can be relied on for fields and
    /// elements, of which the compiler says nothing.
    /// </summary>
    public class WritesTests
    {
        private const string Types = @"
using System; using System.Collections.Generic; using System.Threading; using System.Runtime.CompilerServices;
public struct S { public int N; public S2 In; public int Q { readonly get => N; set => N = value; } public int Next { get { N++; return N; } } public void Mut() { N = 2; } public readonly int Get() => N; public int this[int i] { get => N; set => N = value; } }
public struct S2 { public int M; public void Mut() { M = 2; } }
public class D { public void Deconstruct(out int a, out int b) { a = 1; b = 2; } }
[InlineArray(2)] public struct Buf { private int _e; }
public static class H { public static void Set(out int x) { x = 2; } public static void Inc(ref int x) { } public static void See(in int x) { } public static void Take(int x) { } public static ref int Same(ref int x) => ref x; public static void Bump(this ref int x) { } public static void Look(this in int x) { } public static void On(Span<int> s) { } }
";

        [Theory]
        [InlineData("n = 2;")] [InlineData("n += 2;")] [InlineData("n++;")] [InlineData("--n;")] [InlineData("(n) = 2;")] [InlineData("(n, _) = (2, 0);")]
        [InlineData("((_, n), _) = ((0, 2), 0);")] [InlineData("(n, _) = new D();")] [InlineData("foreach (var (a, b) in new[] { (1, 2) }) n = a;")]
        [InlineData("H.Set(out n);")] [InlineData("H.Inc(ref n);")] [InlineData("H.See(in n);")] [InlineData("H.See(n);")] [InlineData("H.Take(n);")] [InlineData("n.Bump();")] [InlineData("n.Look();")]
        [InlineData("ref int r = ref n; r = 2;")] [InlineData("(b ? ref n : ref k) = 2;")] [InlineData("ref int r = ref b ? ref n : ref k;")] [InlineData("H.Same(ref n) = 2;")]
        [InlineData("if ((n = 2) > 1) { }")] [InlineData("int z = -n + (~n);")] [InlineData("int z = n;")] [InlineData("int z = checked(n + 1);")] [InlineData("var z = (n, k);")]
        [InlineData("o ??= new object();")] [InlineData("o!.ToString();")] [InlineData("Interlocked.Increment(ref n);")] [InlineData("Action g = () => n = 2;")]
        [InlineData("s.N = 2;")] [InlineData("s.In.M = 2;")] [InlineData("s.N++;")] [InlineData("(s.N, _) = (2, 0);")] [InlineData("s.Q = 2;")] [InlineData("s[0] = 2;")] [InlineData("H.Inc(ref s.N);")] [InlineData("s.N.Bump();")]
        [InlineData("int z = s.N;")] [InlineData("int z = s.Q;")] [InlineData("ref int r = ref s.In.M;")] [InlineData("s = new S { N = 2 };")] [InlineData("s = s with { N = 2 };")] [InlineData("t.a = 2;")]
        [InlineData("xs[0] = 2;")] [InlineData("xs[n] = 2;")] [InlineData("xs[0]++;")] [InlineData("ys[0].N = 2;")] [InlineData("foreach (ref int e in sp) e = 2;", false)]
        [InlineData("n = 2; k = n;")] [InlineData("H.Set(out var z);")] [InlineData("if (o is int z) k = z;")]
        // (what the compiler doesn't say: a struct's method, and a getter, that write it; an inline array's span)
        [InlineData("s.Mut();", true)] [InlineData("s.In.Mut();", true)] [InlineData("int z = s.Next;", true)] [InlineData("Span<int> sp2 = buf; sp2[0] = 2;", true)] [InlineData("H.On(buf);", true)] [InlineData("H.On(buf[..]);", true)] [InlineData("foreach (ref int e in (Span<int>)buf) e = 2;", true)]
        public void AVariable_IsWrittenWhereTheCompilerHasIt(string code, bool more = false)
        {
            bool local = !code.Contains("sp)");
            var text = Types + "public class T { static void M(bool b, int[] xs, S[] ys, object o) { int n = 1, k = 1; S s = new S(); (int a, int c) t = (1, 2); Buf buf = new Buf(); " +
                       (local ? "" : "Span<int> sp = xs; ") + (local ? "Action f = () => { " + code + " };" : "{ " + code + " }") + " } }";
            var tree = CSharpSyntaxTree.ParseText(text, new CSharpParseOptions(LanguageVersion.Latest));
            var compilation = CSharpCompilation.Create("W", new[] { tree }, Engine.FrameworkReferences(), new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
            Assert.Empty(compilation.GetDiagnostics().Where(d => d.Severity == DiagnosticSeverity.Error));
            CsVerify.Verifier.Boogie.KernelTypes.Compilation = compilation;
            var model = compilation.GetSemanticModel(tree);
            SyntaxNode region = local ? tree.GetRoot().DescendantNodes().OfType<ParenthesizedLambdaExpressionSyntax>().First() : tree.GetRoot().DescendantNodes().OfType<BlockSyntax>().Last(b => b.Statements.Count > 0);
            var flow = region is ExpressionSyntax e ? model.AnalyzeDataFlow(e) : model.AnalyzeDataFlow((StatementSyntax)region);
            string Names(System.Collections.Generic.IEnumerable<ISymbol> symbols) => string.Join(" ", symbols.Where(x => !flow.VariablesDeclared.Contains(x, SymbolEqualityComparer.Default)).Select(x => x.Name).Distinct().OrderBy(x => x));
            var written = Names(region.DescendantNodes().OfType<IdentifierNameSyntax>().Where(id => Writes.At(id, model)).Select(id => model.GetSymbolInfo(id).Symbol).Where(x => x is ILocalSymbol or IParameterSymbol));
            if (more)
            {
                Assert.NotEmpty(written);
            }
            else
            {
                Assert.Equal(Names(flow.WrittenInside), written);
            }
            // (and all of it is what the region is said to write)
            Assert.Equal(written, Names(Writes.Outside(region, model)));
        }
    }
}
