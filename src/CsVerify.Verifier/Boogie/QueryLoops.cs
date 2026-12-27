using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Which loops over a query may change what the query has yet to read. A foreach over a query that nothing in its
    /// body can change is as if the query ran where the loop starts; any other reads it step by step
    /// (Lowering.QueryLoops). What is read is level 2's statements where the loop starts (MLoopReads): the maps and
    /// variables in them. What is written is the loop's frame (HLoopFrame), a call's by CsVerify's effects analysis.
    /// </summary>
    internal static class QueryLoops
    {
        /// <summary>What a loop's query reads: maps, at any object or only at a confined local's; variables.</summary>
        private sealed class Reads
        {
            public readonly HashSet<string> Maps = new HashSet<string>(StringComparer.Ordinal), Variables = new HashSet<string>(StringComparer.Ordinal);
            public readonly HashSet<(string map, string confined)> Own = new HashSet<(string, string)>();
            /// <summary>A function of the state (what is behind an interface), of arrays' cells.</summary>
            public bool State, Cells;

            public bool Heap => Maps.Count > 0 || State || Cells;

            /// <summary>Is a map read, at objects that aren't a confined local's?</summary>
            public bool Of(string map) =>
                Maps.Contains(map) || Cells && Stored(map) ||
                // (what is behind an interface is a library's collection of lists and arrays, or an object of the program's)
                State && (IsModelMap(map) || Stored(map) || _anyClass);

            private readonly bool _anyClass;

            public Reads(bool anyClass)
            {
                _anyClass = anyClass;
            }

            private static bool Stored(string map) => IsElementMap(map) || map == BoxItems;
        }

        /// <summary>The heads of the loops whose body may change what their query reads.</summary>
        public static List<int> Changed(MProcedure p, HProcedure h, Func<IMethodSymbol, Contract> contractOf)
        {
            var heads = p.Blocks.SelectMany(b => b.Stmts).OfType<MLoopReads>().Where(r => !r.End).Select(r => r.Head).Distinct().ToList();
            if (heads.Count == 0)
            {
                return heads;
            }
            var confined = ConfinedOf(p);
            return heads.Where(head => h.LoopFrames.TryGetValue(head, out var frame) && Changes(frame, ReadBy(p, head, confined), confined, contractOf)).ToList();
        }

        /// <summary>The variables that hold a confined local's object: it, and the temporaries it is copied to.</summary>
        private static Dictionary<string, string> ConfinedOf(MProcedure p)
        {
            var assigns = p.Blocks.SelectMany(b => b.Stmts).SelectMany(s => s.Assigns().Where(v => v != null).Select(v => (v, value: (s as MAssign)?.Value))).ToLookup(x => x.v, x => x.value);
            var of = p.Source.Confined.ToDictionary(c => c, c => c);
            for (bool more = true; more;)
            {
                more = false;
                foreach (var g in assigns.Where(g => !of.ContainsKey(g.Key)))
                {
                    var from = g.Select(v => v is MVar x && of.TryGetValue(x.Name, out var c) ? c : null).Distinct().ToList();
                    if (from.Count == 1 && from[0] != null)
                    {
                        of[g.Key] = from[0];
                        more = true;
                    }
                }
            }
            return of;
        }

        private static Reads ReadBy(MProcedure p, int head, Dictionary<string, string> confined)
        {
            var reads = new Reads(new[] { "IList", "IReadOnlyList", "ICollection", "IReadOnlyCollection" }.Any(n =>
                KernelTypes.Compilation?.GetTypeByMetadataName($"System.Collections.Generic.{n}`1") is not INamedTypeSymbol d || ImplementedHere(d)));
            var given = new HashSet<string>(StringComparer.Ordinal);
            void Note(MExpr e)
            {
                switch (e)
                {
                    case null:
                        return;
                    case MOp { Op: "sel", Args: [MVar map, MVar at, ..] } sel when IsHeapMap(map.Name) && confined.TryGetValue(at.Name, out var own):
                        reads.Own.Add((map.Name, own));
                        foreach (var a in sel.Args.Skip(1))
                        {
                            Note(a);
                        }
                        return;
                    case MVar v when IsHeapMap(v.Name):
                        reads.Maps.Add(v.Name);
                        return;
                    case MVar v:
                        reads.Variables.Add(v.Name);
                        return;
                    case MOp { Op: "$state" }:
                        reads.State = true;
                        return;
                    // (a function of the state: the maps it takes, arrays' cells where it reads any)
                    case MFnApp f:
                        reads.Maps.UnionWith(f.Fields);
                        reads.Cells |= f.Callee == null || KernelTypes.Fields?.ReadsArrays(f.Callee) != false;
                        reads.State |= f.MapsAt != null;
                        break;
                }
                foreach (var c in e.Children())
                {
                    Note(c);
                }
            }
            bool within = false;
            foreach (var s in p.Blocks.SelectMany(b => b.Stmts))
            {
                if (s is MLoopReads r)
                {
                    within = r.Head == head ? !r.End : within;
                    continue;
                }
                if (!within)
                {
                    continue;
                }
                s.Map(e =>
                {
                    Note(e);
                    return e;
                });
                given.UnionWith(s.Assigns().Where(v => v != null));
                // (a lambda's own code, called on an element: what it reads, and what it calls does)
                if (s is MCall { Callee: { MethodKind: MethodKind.AnonymousFunction } lambda } && lambda.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is SyntaxNode code)
                {
                    foreach (var f in KernelTypes.Fields.EffectsOf(new[] { code }, lambda.ContainingType).reads)
                    {
                        reads.Maps.UnionWith(f is IMethodSymbol model ? AllMaps(m => BoogieTranslator.IsModelOf(m, model)) : new[] { FieldMap(f) });
                    }
                    reads.Cells |= KernelTypes.Fields.CallsIn(code, lambda.ContainingType).callees.Any(KernelTypes.Fields.ReadsArrays);
                }
            }
            reads.Variables.ExceptWith(given);
            return reads;
        }

        private static bool Changes(HLoopFrame loop, Reads reads, Dictionary<string, string> confined, Func<IMethodSymbol, Contract> contractOf)
        {
            // (a variable the query names, a lambda's captured one: assigned in the loop)
            if (reads.Variables.Overlaps(loop.Assigned))
            {
                return true;
            }
            // (code not known reaches no confined object)
            if (reads.Heap && (loop.RunsOthers || loop.Invokes.Count > 0))
            {
                return true;
            }
            string OwnOf(MExpr at) => at is MVar v && confined.TryGetValue(v.Name, out var c) ? c : null;
            foreach (var (map, at) in loop.Stores)
            {
                // (an object made since the loop started, which nothing the query reads names)
                if (at is MLit { Text: "null" })
                {
                    continue;
                }
                var own = OwnOf(at);
                if (own != null ? reads.Own.Contains((map, own)) : reads.Of(map) || at == null && reads.Own.Any(o => o.map == map))
                {
                    return true;
                }
            }
            return loop.Calls.Any(c => CallChanges(c.callee, c.receiver, OwnOf(c.receiver), reads, contractOf));
        }

        private static bool CallChanges(IMethodSymbol callee, MExpr receiver, string own, Reads reads, Func<IMethodSymbol, Contract> contractOf)
        {
            if (SpecSymbols.IsGhostMethod(callee) || !reads.Heap && own == null)
            {
                return false;
            }
            // (a collection's member changes its own collection, where its stub says it changes any)
            if (IsCollection(callee.ContainingType))
            {
                bool changes = callee.MethodKind != MethodKind.Constructor && contractOf(callee) is not Contract { Modifies: null };
                var maps = ModelsOf(callee.ContainingType).Select(m => m.Name);
                if (changes && !(receiver is MLit) && maps.Any(m => own != null ? reads.Own.Contains((m, own)) : reads.Of(m)))
                {
                    return true;
                }
            }
            var (written, all) = FieldEffectsOf?.Invoke(callee) ?? (null, true);
            if (reads.Heap && all)
            {
                return true;
            }
            if (written != null && written.Any(f => f is IMethodSymbol model ? !IsCollection(callee.ContainingType) && AllMaps(m => BoogieTranslator.IsModelOf(m, model)).Any(reads.Of) : reads.Of(FieldMap(f))))
            {
                return true;
            }
            if (AllMaps(Closures.IsCell).Any(reads.Of) && IsNested(callee))
            {
                return true;
            }
            return AllMaps(m => IsElementMap(m) || m == BoxItems).Any(reads.Of) && MayWriteHeap?.Invoke(callee) != false && contractOf(callee) is not Contract { IsPure: true };
        }
    }
}
