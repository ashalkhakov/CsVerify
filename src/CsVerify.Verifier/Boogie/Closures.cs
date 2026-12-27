using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Closure conversion (between Checks and Heap): a variable a lambda, a local function or a query captures, and that is
    /// written once it has its value, is shared between activations, so it is not a local of any of them. As the C#
    /// compiler does, it is in an object, its cell: a new one each time its scope is entered. A read of it is a read of
    /// memory (a map of its own, from cells to values, as a collection's model is), a write a store, and who may change it
    /// is what may write that map: the effects Heap computes for every map. What captures it takes the cell, not a value. A variable never written again is its value, in each.
    /// </summary>
    internal static class Closures
    {
        /// <summary>Is the map a shared variable's?</summary>
        public static bool IsCell(string map) => MapOf(map) is { Kind: MapKind.Cell };

        public static ITypeSymbol TypeOf(ISymbol variable) => variable is ILocalSymbol l ? l.Type : ((IParameterSymbol)variable).Type;

        /// <summary>The name of the variable's map.</summary>
        public static string NameOf(ISymbol variable)
        {
            var member = variable.ContainingSymbol;
            while (member is IMethodSymbol m && IsNested(m))
            {
                member = member.ContainingSymbol;
            }
            return "$F.$cell." + Ident($"{member?.ToDisplayString()}.{variable.Name}") + "$" + Position(variable);
        }

        public static int Position(ISymbol variable) => variable.Locations.FirstOrDefault()?.SourceSpan.Start ?? 0;

        /// <summary>How a variable is shared: not at all, written by its own method alone (which others read), or by what captures it too.</summary>
        public enum Sharing { None, OwnersWrites, AnyonesWrites }

        /// <summary>Is the variable captured by code that runs later, and written other than where it is declared?</summary>
        public static Sharing Of(ISymbol variable)
        {
            if (variable is not (ILocalSymbol { RefKind: RefKind.None, IsConst: false } or IParameterSymbol { RefKind: RefKind.None }) ||
                variable is IParameterSymbol p && IsPrimaryParameter(p) || KernelTypes.Compilation == null ||
                variable.ContainingSymbol?.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is not { } owner || !KernelTypes.Compilation.HoldsTree(owner.SyntaxTree))
            {
                return Sharing.None;
            }
            var model = KernelTypes.Compilation.ModelOf(owner.SyntaxTree);
            bool captured = false, written = false, inside = false;
            foreach (var id in owner.DescendantNodes().OfType<IdentifierNameSyntax>())
            {
                if (id.Identifier.ValueText != variable.Name || !SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(id).Symbol, variable))
                {
                    continue;
                }
                // (a specification's lambda runs nowhere)
                bool later = id.Ancestors().TakeWhile(a => a != owner).Any(a => RunsLater(a) && !Declares(a, variable) && !InSpecification(a));
                bool writes = Writes.At(id, model);
                captured |= later;
                written |= writes;
                inside |= later && writes;
            }
            // (a goto back to before its declaration gives it a value again)
            written |= variable is ILocalSymbol && owner.DescendantNodes().OfType<LabeledStatementSyntax>().Any();
            return !captured || !written ? Sharing.None : inside ? Sharing.AnyonesWrites : Sharing.OwnersWrites;
        }

        /// <summary>Code that runs when something calls it, not where it stands: a lambda, a local function, a query's clauses.</summary>
        public static bool RunsLater(SyntaxNode n) => n is AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax or QueryExpressionSyntax;

        private static bool Declares(SyntaxNode code, ISymbol variable) =>
            variable.DeclaringSyntaxReferences.Any(r => r.SyntaxTree == code.SyntaxTree && code.Span.Contains(r.Span));

        private static bool InSpecification(SyntaxNode n) =>
            n.Ancestors().OfType<ArgumentSyntax>().Any(a => a.Parent?.Parent is InvocationExpressionSyntax call && Lowering.IsSpecCall(call));

        // ------------------------------------------------------------------ the pass

        /// <summary>The shared variables' reads and writes made the heap's, in place.</summary>
        public static MProcedure Run(MProcedure p)
        {
            var cells = p.Source.Cells;
            if (cells.Count == 0)
            {
                return p;
            }
            MExpr At(MExpr e) => Read(e, cells);
            foreach (var s in p.Requires.Concat(p.Ensures))
            {
                s.Expr = At(s.Expr);
            }
            p.Frame = At(p.Frame);
            p.ReadsFrame = At(p.ReadsFrame);
            p.InferredReads = At(p.InferredReads);
            p.FunctionBody = At(p.FunctionBody);
            p.Entry = Converted(p, p.Entry);
            foreach (var b in p.Blocks)
            {
                b.Stmts = Converted(p, b.Stmts);
            }
            p.Source.Locals.RemoveAll(l => cells.ContainsKey(l.Name));
            return p;
        }

        /// <summary>An expression with each shared variable in it read where it is kept, in the state the expression is of (old's, under old).</summary>
        public static MExpr Read(MExpr e, Dictionary<string, (ISymbol variable, string cell)> cells) =>
            cells.Count == 0 ? e : e?.Rewrite(x => x switch
            {
                MVar v => cells.TryGetValue(v.Name, out var c) ? Sel(CellMap(c.variable).Name, new MVar(c.cell)) : null,
                MAcc a => new MAcc { Obj = Read(a.Obj, cells), Type = a.Type, At = a.At },
                MCells a => new MCells { Arr = Read(a.Arr, cells), Lo = Read(a.Lo, cells), Hi = Read(a.Hi, cells), Read = a.Read, At = a.At },
                MFieldAcc a => new MFieldAcc { Obj = Read(a.Obj, cells), Field = a.Field, Type = a.Type, At = a.At },
                MInst a => new MInst { Pred = a.Pred, Args = a.Args.Select(y => Read(y, cells)).ToArray(), At = a.At },
                _ => null,
            });

        private static List<MStmt> Converted(MProcedure p, List<MStmt> stmts)
        {
            var cells = p.Source.Cells;
            var made = new List<MStmt>();
            void Store(string var, MExpr value) => made.Add(new MRow { Map = CellMap(cells[var].variable).Name, Ref = new MVar(cells[var].cell), Value = value });
            foreach (var s in stmts)
            {
                s.Map(e => Read(e, cells));
                switch (s)
                {
                    case MAssign a when cells.ContainsKey(a.Var):
                        Store(a.Var, a.Value);
                        break;
                    case MHavoc h when cells.TryGetValue(h.Var, out var c):
                    {
                        var any = "h$" + h.Var;
                        if (!p.Source.Locals.Any(l => l.Name == any))
                        {
                            p.Source.AddLocal(new KLocal { Name = any, Type = TypeOf(c.variable), Symbol = c.variable });
                        }
                        made.Add(MHavoc.Of(any));
                        Store(h.Var, new MVar(any));
                        break;
                    }
                    default:
                        // (what gives a variable a value otherwise, a call or an allocation, gives it to a temporary: Lowering's)
                        if (s.Assigns().FirstOrDefault(v => v != null && cells.ContainsKey(v)) is string shared)
                        {
                            throw new InvalidOperationException($"{s.GetType().Name} assigns the shared variable {shared} itself");
                        }
                        made.Add(s);
                        break;
                }
            }
            return made;
        }
    }

    internal abstract partial class MStmt
    {
        /// <summary>Each expression in it replaced by what <paramref name="f"/> gives, in place: every kind of level 2's.</summary>
        public void Map(Func<MExpr, MExpr> f)
        {
            MExpr[] All(MExpr[] es) => es?.Select(f).ToArray();
            List<MExpr> Each(List<MExpr> es) => es?.Select(f).ToList();
            switch (this)
            {
                case MAssign s: s.Value = f(s.Value); break;
                case MFieldStore s: (s.Instance, s.Value) = (f(s.Instance), f(s.Value)); break;
                case MRoots s: (s.Container, s.Child) = (f(s.Container), f(s.Child)); break;
                case MNewObj s: s.Args = All(s.Args); break;
                case MRow s: (s.Ref, s.Value) = (f(s.Ref), f(s.Value)); break;
                case MFill s: (s.Lo, s.Hi, s.Value) = (f(s.Lo), f(s.Hi), f(s.Value)); break;
                case MStore s: (s.Array, s.Index, s.Value) = (f(s.Array), f(s.Index), f(s.Value)); break;
                case MNew s: (s.Size, s.Elements, s.Cells) = (f(s.Size), All(s.Elements), f(s.Cells)); break;
                case MNewCollection s: s.Rows = s.Rows.Select(r => (r.map, f(r.value))).ToArray(); break;
                case MCall s: (s.Receiver, s.Args) = (f(s.Receiver), All(s.Args)); break;
                case MFork s:
                    s.Overflow = f(s.Overflow);
                    s.Call?.Map(f);
                    break;
                case MInvoke s: (s.Delegate, s.Args) = (f(s.Delegate), All(s.Args)); break;
                case MLambda s: (s.Pre, s.Posts, s.PreS, s.Reads, s.PostsS, s.Changes) = (f(s.Pre), Each(s.Posts), f(s.PreS), f(s.Reads), Each(s.PostsS), f(s.Changes)); break;
                case MCallFrame s:
                    s.Receiver = f(s.Receiver);
                    s.Given = s.Given.Select(g => (f(g.guard), f(g.atom))).ToList();
                    break;
                case MHavocAll s: s.Unless = f(s.Unless); break;
                case MAwait s: s.When = f(s.When); break;
                case MAssert s: s.Cond = f(s.Cond); break;
                case MAssume s: s.Cond = f(s.Cond); break;
                case MMapUpdate s: (s.Ref, s.Index, s.Value) = (f(s.Ref), f(s.Index), f(s.Value)); break;
                case MHavoc or MNewExc or MKeep or MAtomicSteps or MSide or MLoopReads: break;
                default: throw new InvalidOperationException("a level 2 statement Map doesn't know: " + GetType().Name);
            }
        }

        /// <summary>The variables it gives a value (null for none).</summary>
        public IEnumerable<string> Assigns() => this switch
        {
            MAssign s => new[] { s.Var },
            MHavoc s => new[] { s.Var },
            MNewObj s => new[] { s.Var },
            MNew s => new[] { s.Var },
            MNewCollection s => new[] { s.Var },
            MNewExc s => new[] { s.Var },
            MLambda s => new[] { s.Var },
            MInvoke s => new[] { s.Result },
            MCall s => s.RefOuts.Select(x => x.var).Append(s.Result).Append(s.ThisOut),
            MFork { Call: { } s } => s.RefOuts.Select(x => x.var).Append(s.ThisOut),
            _ => Enumerable.Empty<string>(),
        };
    }
}
