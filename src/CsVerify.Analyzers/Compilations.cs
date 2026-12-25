using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Microsoft.CodeAnalysis;

namespace CsVerify.Analyzers
{
    /// <summary>
    /// The program as compilations: the project's, which references its projects' and the Spec library's
    /// (CompilationReference). A tree's semantic model is its own compilation's.
    /// </summary>
    public static class Compilations
    {
        private static readonly ConditionalWeakTable<Compilation, Dictionary<SyntaxTree, Compilation>> _owners =
            new ConditionalWeakTable<Compilation, Dictionary<SyntaxTree, Compilation>>();

        /// <summary>The compilations of the program: this one and those it references, transitively.</summary>
        public static IEnumerable<Compilation> Referenced(this Compilation c)
        {
            var seen = new HashSet<Compilation>();
            var work = new Stack<Compilation>();
            work.Push(c);
            while (work.Count > 0)
            {
                var x = work.Pop();
                if (!seen.Add(x))
                {
                    continue;
                }
                yield return x;
                foreach (var r in x.References.OfType<CompilationReference>())
                {
                    work.Push(r.Compilation);
                }
            }
        }

        private static Dictionary<SyntaxTree, Compilation> Owners(Compilation c) =>
            _owners.GetValue(c, x => x.Referenced().SelectMany(r => r.SyntaxTrees.Select(t => (t, r))).GroupBy(p => p.t).ToDictionary(g => g.Key, g => g.First().r));

        // (Compilation.GetSemanticModel makes a new model each time, which binds again every body it is asked of)
        private static readonly ConditionalWeakTable<Compilation, ConcurrentDictionary<SyntaxTree, SemanticModel>> _models =
            new ConditionalWeakTable<Compilation, ConcurrentDictionary<SyntaxTree, SemanticModel>>();

        /// <summary>The semantic model of a tree of the program, from the compilation that holds it: one of each tree.</summary>
        public static SemanticModel ModelOf(this Compilation c, SyntaxTree tree) =>
            _models.GetValue(c, _ => new ConcurrentDictionary<SyntaxTree, SemanticModel>()).GetOrAdd(tree, t =>
                (c.ContainsSyntaxTree(t) ? c : Owners(c).TryGetValue(t, out var owner) ? owner : c).GetSemanticModel(t));

        /// <summary>The trees of the program: this compilation's and its referenced compilations'.</summary>
        public static IEnumerable<SyntaxTree> ProgramTrees(this Compilation c) => Owners(c).Keys;

        /// <summary>Is the tree one of the program's?</summary>
        public static bool HoldsTree(this Compilation c, SyntaxTree tree) => c.ContainsSyntaxTree(tree) || Owners(c).ContainsKey(tree);
    }
}
