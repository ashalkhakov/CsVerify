using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Pass 3, level 2 to level 3 (in place): memory as Dafny encodes it. A write of an array's element (checked by now) is an update of its element
    /// type's map, and a write of a field one of the field's map; new T[n] is a reference not allocated before, of
    /// length n, then allocated, its elements the default (or the initializer's); new C(...) is an object allocated
    /// so, its fields their defaults, then its constructor called on it. What a procedure writes it modifies (the
    /// program closes it over calls); what it writes only at this object in a constructor, or at objects it
    /// allocates, is unchanged at every other object.
    /// </summary>
    internal static class Heap
    {
        /// <summary>The globals, in the order a modifies clause lists them (the field maps after these, by name).</summary>
        public static string[] Globals => new[] { "$Alloc" }.Concat(ElementTypes.Select(ElementMap)).Append("$root").ToArray();

        /// <summary>
        /// Allocates t: not null, not allocated before (so no reference in hand), nor when the method was entered
        /// (what is allocated stays so: said here, as a loop's head keeps it only of the objects its variables hold), now allocated.
        /// </summary>
        private static void Allocate(MProcedure p, List<IHeapStmt> stmts, string var, MExpr extra = null)
        {
            var t = new MVar(var);
            stmts.Add(MHavoc.Of(var));
            MExpr fresh = AndAlso(NotNull(t), Not(Sel("$Alloc", t)));
            if (p.Source.Locals.Any(l => l.Name == "alloc$entry"))
            {
                fresh = AndAlso(fresh, Not(Sel("alloc$entry", t)));
            }
            stmts.Add(MAssume.Of(extra == null ? fresh : AndAlso(fresh, extra), Why.Made));
            stmts.Add(MMapUpdate.Of("$Alloc", t, MLit.True));
        }

        /// <summary>A map's row at an object is this value: where the value is a lambda, at each index (the row's reads the triggers).</summary>
        private static MExpr RowIs(string map, MExpr at, MExpr value)
        {
            if (!(value is MMapLambda lambda))
            {
                return Eq(Sel(map, at), value);
            }
            var cell = Sel(new MVar(map), at, new MBound(0));
            return new MQuant(true, lambda.Type, null, Eq(cell, lambda.Body), new MExpr[] { cell });
        }

        /// <summary>Level 2 to level 3: each block's statements made level 3's, then the loop frames added.</summary>
        public static HProcedure Run(MProcedure p)
        {
            // (what Checks asserts at entry is level 3's already: its well-definedness, nothing stored or allocated)
            var entry = p.Entry.Select(s => s as IHeapStmt ?? throw new System.InvalidOperationException("a store or an allocation at entry: " + s.GetType().Name)).ToList();
            var made = MadeHere(p);
            var blocks = p.Blocks.Select(b => HBlock.Of(b, Statements(p, b, made))).ToList();
            // (a collection's member called only on collections made here writes no collection a caller had)
            var calls = p.Blocks.SelectMany(b => b.Stmts).OfType<MCall>().Where(c => IsCollection(c.Callee.ContainingType) && c.Callee.MethodKind != MethodKind.Constructor).ToList();
            foreach (var callee in calls.Select(c => c.Callee).Distinct<IMethodSymbol>(SymbolEqualityComparer.Default))
            {
                if (calls.Where(c => SymbolEqualityComparer.Default.Equals(c.Callee, callee)).All(c => c.Receiver is MVar on && made.Contains(on.Name)))
                {
                    p.Source.CallsOnItsOwn.Add(callee);
                }
            }
            var h = HProcedure.Of(p, entry, blocks);
            LoopFrames(p, h);
            return h;
        }

        /// <summary>
        /// The variables that hold only objects this procedure made, or null: each a local assigned only by an
        /// allocation (a new array, a new object, a collection's constructor) or from another such variable. A write
        /// through one is at no object a caller had, so it is not one of the procedure's writes at such objects
        /// (KProcedure.AnyWrites): the map is as it was at every object allocated before the call.
        /// </summary>
        private static HashSet<string> MadeHere(MProcedure p)
        {
            var from = new Dictionary<string, HashSet<string>>();
            var not = new HashSet<string>();
            void Made(string v)
            {
                if (v != null && !from.ContainsKey(v))
                {
                    from[v] = new HashSet<string>();
                }
            }
            void Other(string v)
            {
                if (v != null)
                {
                    not.Add(v);
                }
            }
            foreach (var s in p.Blocks.SelectMany(b => b.Stmts))
            {
                switch (s)
                {
                    case MNew n: Made(n.Var); break;
                    case MNewCollection c: Made(c.Var); break;
                    case MNewObj o: Made(o.Var); break;
                    case MAssign { Value: MVar copied } a:
                        Made(a.Var);
                        from[a.Var].Add(copied.Name);
                        break;
                    case MAssign { Value: MLit { Text: "null" } } a: Made(a.Var); break;
                    case MAssign a: Other(a.Var); break;
                    case MCall c:
                        if (c.Callee.MethodKind == MethodKind.Constructor && IsCollection(c.Callee.ContainingType))
                        {
                            Made(c.Result);
                        }
                        else
                        {
                            Other(c.Result);
                        }
                        foreach (var (_, given) in c.RefOuts)
                        {
                            Other(given);
                        }
                        Other(c.ThisOut);
                        break;
                    case MInvoke iv: Other(iv.Result); break;
                    case MLambda lam: Other(lam.Var); break;
                    case MHavoc h: Other(h.Var); break;
                    case MNewExc e: Other(e.Var); break;
                }
            }
            // (a parameter, this, what a lambda captures: a caller's)
            var locals = p.Source.Locals.Where(l => !(l.Symbol is IParameterSymbol)).Select(l => l.Name).ToHashSet();
            not.UnionWith(p.Source.Captured.Select(c => c.input));
            var made = from.Keys.Where(v => locals.Contains(v) && v != "this" && !not.Contains(v)).ToHashSet();
            for (bool shrank = true; shrank;)
            {
                shrank = made.RemoveWhere(v => from[v].Any(source => !made.Contains(source))) > 0;
            }
            return made;
        }

        /// <summary>A block's statements at level 3: stores map updates, allocations made, the rest as they are.</summary>
        private static List<IHeapStmt> Statements(MProcedure p, MBlock b, HashSet<string> made)
        {
            {
                var stmts = new List<IHeapStmt>();
                foreach (var s in b.Stmts)
                {
                    switch (s)
                    {
                        case MFieldStore fs:
                        {
                            var map = FieldMap(fs.Field);
                            p.Source.AddModifies(map);
                            // (an [Owned] object's field is written only with its view: framed by the views a call gets)
                            if (!(p.Source.IsCtor && fs.OnThis) && !fs.Initial && !IsOwnedField(fs.Field))
                            {
                                p.Source.AddAnyWrite(map);
                            }
                            if (fs.Initial && !fs.OnThis)
                            {
                                stmts.Add(new HAllocation(done: false));
                                stmts.Add(MMapUpdate.Of(map, fs.Instance, fs.Value));
                                stmts.Add(new HAllocation(done: true, of: fs.Instance));
                                break;
                            }
                            stmts.Add(MMapUpdate.Of(map, fs.Instance, fs.Value));
                            break;
                        }
                        case MNewObj n:
                        {
                            var t = new MVar(n.Var);
                            p.Source.AddModifies("$Alloc");
                            p.Source.AddAnyWrite("$Alloc");
                            stmts.Add(new HAllocation(done: false));
                            Allocate(p, stmts, n.Var);
                            foreach (var field in InstanceFields(n.Type))
                            {
                                var map = FieldMap(field);
                                // (declared, though nothing else names it: a field only an initializer writes)
                                p.Source.AddField(field);
                                p.Source.AddModifies(map);
                                // (a generic class's field of T: the default of a T the class doesn't know, a box nothing is known of)
                                if (!IsTypeParameter(FieldType(field)))
                                {
                                    stmts.Add(MMapUpdate.Of(map, t, MathTypes.Default(FieldType(field))));
                                }
                            }
                            if (n.Ctor != null)
                            {
                                stmts.Add(new HAllocation(done: true));
                                // (or it throws, as a call may)
                                if (n.ThrowsTo != null)
                                {
                                    stmts.Add(new MFork { Call = MCall.Thrown(n.Ctor, t, n.Args, new List<(int, string)>()), Target = n.ThrowsTo });
                                }
                                stmts.Add(MCall.OfConstructor(n, t));
                            }
                            else
                            {
                                // an implicit constructor runs the initializers: what they make isn't known here (a non-nullable field's is set)
                                foreach (var field in InstanceFields(n.Type).Where(f => HasInitializer(f) || MathTypes.SaysNotNull(FieldType(f))))
                                {
                                    if (n.Given?.Contains(field) == true)
                                    {
                                        continue;
                                    }
                                    var u = "u$" + FieldMap(field);
                                    if (!p.Source.Locals.Any(l => l.Name == u))
                                    {
                                        p.Source.AddLocal(new KLocal
                                        {
                                            Name = u,
                                            Type = FieldType(field),
                                        });
                                    }
                                    stmts.Add(MHavoc.Of(u));
                                    stmts.Add(MMapUpdate.Of(FieldMap(field), t, new MVar(u)));
                                }
                                stmts.Add(new HAllocation(done: true));
                            }
                            break;
                        }
                        case MRow row when row.Ref == null:
                            // (the whole map: a library call's arrays, any of them)
                            p.Source.AddModifies(row.Map);
                            p.Source.AddAnyWrite(row.Map);
                            stmts.Add(MAssign.Of(row.Map, row.Value));
                            break;
                        case MRow row:
                            p.Source.AddModifies(row.Map);
                            if (!(row.Ref is MVar ownRow && made.Contains(ownRow.Name)))
                            {
                                p.Source.AddAnyWrite(row.Map);
                            }
                            stmts.Add(MMapUpdate.Of(row.Map, row.Ref, row.Value));
                            break;
                        case MFill fill:
                        {
                            p.Source.AddModifies(fill.Map);
                            p.Source.AddAnyWrite(fill.Map);
                            var j = new MVar("j$");
                            stmts.Add(MMapUpdate.Of(
                                fill.Map,
                                MLit.Null,
                                MapLambda("j$", "int",
                        Ite(AndAlso(Le(fill.Lo, j), Lt(j, fill.Hi)), fill.Value, Sel(fill.Map, MLit.Null, j)))));
                            break;
                        }
                        case MStore st:
                        {
                            var map = st.Map;
                            p.Source.AddModifies(map);
                            // (an array made here: no cell a caller had; memory's row is everyone's)
                            if (st.Memory || !(st.Array is MVar ownArray && made.Contains(ownArray.Name)))
                            {
                                p.Source.AddAnyWrite(map);
                            }
                            stmts.Add(MMapUpdate.Of(map, st.Array, index: st.Index, value: st.Memory ? st.Value : MathTypes.ToItem(st.Value, ((IArrayTypeSymbol)st.ArrayType).ElementType)));
                            break;
                        }
                        case MNew n:
                        {
                            var map = Elements(n.ArrayType);
                            var t = new MVar(n.Var);
                            p.Source.AddModifies("$Alloc");
                            p.Source.AddAnyWrite("$Alloc");
                            // (a negative size throws: the path ends)
                            stmts.Add(MAssume.Of(Ge(n.Size, MLit.Zero), Why.Library));
                            Allocate(p, stmts, n.Var, AndAlso(Eq(Length(t), n.Size), AndAlso(new MOp("$arr", t), MathTypes.OfElementKind(t, n.ArrayType) ?? MLit.True)));
                            // (of a type parameter's values: each cell the default of a T generic code doesn't know, a box
                            // nothing is known of; the cells an initializer gives are those)
                            if (IsBoxArray(n.ArrayType))
                            {
                                if (n.Cells != null)
                                {
                                    stmts.Add(MAssume.Of(RowIs(map, t, n.Cells), Why.Made));
                                }
                                for (int k = 0; k < (n.Elements?.Length ?? 0); k++)
                                {
                                    stmts.Add(MAssume.Of(Eq(Sel(new MVar(map), t, MLit.Of(k)), n.Elements[k]), Why.Made));
                                }
                                break;
                            }
                            // (a struct's array: each cell the struct's default value)
                            var element = ((IArrayTypeSymbol)n.ArrayType).ElementType;
                            MExpr cell = MathTypes.ToItem(MathTypes.Default(element), element);
                            // (the new array's cells are what it is made with: an object not allocated before has cells
                            // nothing was known of, so they are these, and no array's cells change. Cell by cell, the
                            // initializer's and then every other: a row's equality with a lambda is hard on the solver)
                            if (n.Cells != null)
                            {
                                stmts.Add(MAssume.Of(RowIs(map, t, n.Cells is MMapLambda cells ? new MMapLambda(cells.Type, MathTypes.ToItem(cells.Body, element)) : MathTypes.ToRow(n.Cells, element)), Why.Made));
                                break;
                            }
                            int given = n.Elements?.Length ?? 0;
                            for (int k = 0; k < given; k++)
                            {
                                stmts.Add(MAssume.Of(Eq(Sel(new MVar(map), t, MLit.Of(k)), MathTypes.ToItem(n.Elements[k], element)), Why.Made));
                            }
                            var j = new MVar("j$");
                            stmts.Add(MAssume.Of(MQuant.ForAll("j$", Eq(Sel(new MVar(map), t, j), cell),
                                given == 0 ? null : OrElse(Lt(j, MLit.Zero), Le(MLit.Of(given), j))), Why.Made));
                            break;
                        }
                        // (as a new array: its models' rows are what it is made with, and no collection's change)
                        case MNewCollection n:
                            p.Source.AddModifies("$Alloc");
                            p.Source.AddAnyWrite("$Alloc");
                            Allocate(p, stmts, n.Var);
                            foreach (var (map, value) in n.Rows)
                            {
                                stmts.Add(MAssume.Of(RowIs(map, new MVar(n.Var), value), Why.Made));
                            }
                            break;
                        case MLambda lam:
                            // (a new reference, or one made before: the compiler keeps the delegate of a static method, or
                            // of a lambda that captures nothing, or nothing new)
                            p.Source.AddModifies("$Alloc");
                            p.Source.AddAnyWrite("$Alloc");
                            Allocate(p, stmts, lam.Var);
                            stmts.Add(MHavoc.Of(lam.Var));
                            stmts.Add(MAssume.Of(AndAlso(NotNull(new MVar(lam.Var)), Sel("$Alloc", new MVar(lam.Var))), Why.Made));
                            stmts.Add(lam);
                            break;
                        case IHeapStmt same:
                            stmts.Add(same);
                            break;
                        default: throw new System.InvalidOperationException("a level 2 statement Heap doesn't know: " + s.GetType().Name);
                    }
                }
                return stmts;
            }
        }

        /// <summary>
        /// After a statement: the variables that hold an object made since the loop was entered. One assigned a new
        /// object, or such a variable, is one; one assigned anything else no longer is.
        /// </summary>
        private static void Made(HashSet<string> fresh, MStmt s)
        {
            switch (s)
            {
                case MNewObj o: fresh.Add(o.Var); break;
                case MNew n: fresh.Add(n.Var); break;
                case MNewCollection c: fresh.Add(c.Var); break;
                case MAssign { Value: MVar from } a when fresh.Contains(from.Name): fresh.Add(a.Var); break;
                case MAssign a: fresh.Remove(a.Var); break;
                case MHavoc h: fresh.Remove(h.Var); break;
                case MLambda lam: fresh.Remove(lam.Var); break;
                case MInvoke iv when iv.Result != null: fresh.Remove(iv.Result); break;
                case MNewExc e: fresh.Remove(e.Var); break;
                case MCall c:
                    foreach (var x in c.RefOuts.Select(x => x.var).Append(c.ThisOut).Append(c.Result).Where(x => x != null))
                    {
                        fresh.Remove(x);
                    }
                    // (a constructor called for its object, a collection's: the object it makes)
                    if (c.Result != null && c.Callee.MethodKind == MethodKind.Constructor)
                    {
                        fresh.Add(c.Result);
                    }
                    break;
            }
        }

        /// <summary>
        /// On the way into each of a loop's blocks: the variables that hold an object made since the loop was entered,
        /// whatever the path from its head (none at the head: the first time, none was made).
        /// </summary>
        private static Dictionary<MBlock, HashSet<string>> MadeSinceEntry(List<MBlock> body, int head)
        {
            var byLabel = body.GroupBy(b => b.Label).ToDictionary(g => g.Key, g => g.First());
            var from = body.ToDictionary(b => b, _ => new List<MBlock>());
            foreach (var b in body)
            {
                foreach (var target in b.Jump is KGoto g ? g.Targets : new List<string>())
                {
                    if (byLabel.TryGetValue(target, out var to))
                    {
                        from[to].Add(b);
                    }
                }
            }
            // (null: not reached yet, every variable; the head, and a block nothing in the loop jumps to, none)
            var into = body.ToDictionary(b => b, b => b.Label == KBlock.Start(head) || from[b].Count == 0 ? new HashSet<string>() : null);
            for (bool changed = true; changed;)
            {
                changed = false;
                foreach (var b in body.Where(b => b.Label != KBlock.Start(head) && from[b].Count > 0))
                {
                    HashSet<string> met = null;
                    foreach (var pred in from[b].Where(x => into[x] != null))
                    {
                        var after = new HashSet<string>(into[pred]);
                        foreach (var s in pred.Stmts)
                        {
                            Made(after, s);
                        }
                        if (met == null)
                        {
                            met = after;
                        }
                        else
                        {
                            met.IntersectWith(after);
                        }
                    }
                    if (met != null && (into[b] == null || !into[b].SetEquals(met)))
                    {
                        into[b] = met;
                        changed = true;
                    }
                }
            }
            return body.ToDictionary(b => b, b => into[b] ?? new HashSet<string>());
        }

        /// <summary>A variable, and those of the procedure's that may hold the object it holds, copied from it or from one of them.</summary>
        private static HashSet<string> Copies(MProcedure p, string variable)
        {
            var copies = new HashSet<string> { variable };
            var assigns = p.Blocks.SelectMany(b => b.Stmts).OfType<MAssign>().ToList();
            while (assigns.Any(a => Holds(a.Value, copies) && copies.Add(a.Var)))
            {
            }
            return copies;
        }

        /// <summary>May this be what one of these variables holds: it, or a choice of it?</summary>
        private static bool Holds(MExpr e, HashSet<string> copies) =>
            e is MVar v && copies.Contains(v.Name) || e is MOp { Op: "ite" } choice && choice.Args.Skip(1).Any(x => Holds(x, copies));

        /// <summary>
        /// Each loop's frame at its head, and a snapshot on each way in (HLoopFrame). What a loop writes is read from
        /// level 2's blocks (its stores, allocations, calls); the frames go into level 3's, first in its head and last in
        /// each block into it.
        /// </summary>
        private static void LoopFrames(MProcedure p, HProcedure h)
        {
            foreach (var (head, blocks) in p.Source.LoopBodies)
            {
                var body = p.Blocks.Where(b => blocks.Contains(b.Ordinal)).ToList();
                var assigned = new HashSet<string>(body.SelectMany(b => b.Stmts).Select(s => s switch
                {
                    MAssign a => a.Var, MCall c => c.Result, MInvoke iv => iv.Result, MLambda lam => lam.Var, MNew n => n.Var, MNewCollection c => c.Var, MNewObj o => o.Var, MHavoc h => h.Var, _ => null,
                }).Where(x => x != null));
                var frame = new HLoopFrame { Head = head };
                var made = MadeSinceEntry(body, head);
                foreach (var block in body)
                {
                    var fresh = new HashSet<string>(made[block]);
                    // (an object made since the loop was entered wasn't there then: a store to it writes none that was,
                    // as a new object's own fields below; Dafny's fresh)
                    MExpr There(MExpr at) => at is MVar v && fresh.Contains(v.Name) ? MLit.Null : at;
                    foreach (var s in block.Stmts)
                    {
                        switch (s)
                        {
                            case MStore st:
                                frame.Stores.Add((st.Map, There(st.Array)));
                                break;
                            case MFieldStore fs:
                                frame.Stores.Add((FieldMap(fs.Field), There(fs.Instance)));
                                break;
                            // (a Guid's object, allocated as a new object is)
                            case MRow { Map: AllocMap }:
                                frame.Allocates = true;
                                break;
                            case MRow row:
                                frame.Stores.Add((row.Map, There(row.Ref)));
                                break;
                            case MFill fill:
                                frame.Stores.Add((fill.Map, null));
                                break;
                            // (a map assigned whole)
                            case MAssign { Var: var whole } when IsHeapMap(whole):
                                frame.Stores.Add((whole, null));
                                break;
                            case MHavoc { Var: var forgotten } when IsHeapMap(forgotten):
                                frame.Stores.Add((forgotten, null));
                                break;
                            // (a new object's fields: of an object that wasn't there when the loop was entered)
                            case MNewObj o:
                                frame.Allocates = true;
                                foreach (var field in InstanceFields(o.Type))
                                {
                                    frame.Stores.Add((FieldMap(field), MLit.Null));
                                }
                                if (o.Ctor != null)
                                {
                                    frame.Calls.Add((o.Ctor, MLit.Null, o.Args, true));
                                    if (o.ThrowsTo != null)
                                    {
                                        frame.Calls.Add((o.Ctor, MLit.Null, o.Args, false));
                                    }
                                }
                                break;
                            case MCall c:
                                // (a constructor called for its object: on the object it makes, as a new object's is)
                                frame.Calls.Add((c.Callee, c.Result != null && c.Callee.MethodKind == MethodKind.Constructor ? MLit.Null : There(c.Receiver), c.Args, c.Phase != 2));
                                break;
                            // (the way a call throws: its own procedure, which says less)
                            case MFork { Call: { } thrown }:
                                frame.Calls.Add((thrown.Callee, thrown.Receiver, thrown.Args, false));
                                break;
                            case MInvoke iv:
                                frame.Invokes.Add((iv.Delegate, iv.Key));
                                frame.Allocates = true;
                                break;
                            case MNew _: case MNewCollection _: case MLambda _:
                                frame.Allocates = true;
                                break;
                            case MHavocAll _: case MAwait _:
                                frame.Anything = true;
                                frame.RunsOthers |= s is not MHavocAll { Enumerates: true };
                                break;
                        }
                        Made(fresh, s);
                    }
                }
                frame.Assigned.UnionWith(assigned);
                frame.Assigned.UnionWith(body.SelectMany(b => b.Stmts).SelectMany(s => s switch
                {
                    MCall c => c.RefOuts.Select(x => x.var).Append(c.ThisOut),
                    MNewExc e => new[] { e.Var },
                    _ => Enumerable.Empty<string>(),
                }).Where(x => x != null));
                var entry = p.Blocks.FirstOrDefault(b => b.Label == KBlock.Start(head));
                var hEntry = h.Blocks.FirstOrDefault(b => b.Label == KBlock.Start(head));
                var hInto = h.Blocks.Where(b => b.Ordinal < head && b.Jump is KGoto g && g.Targets.Contains(KBlock.Start(head))).ToList();
                // (a loop that awaits or calls what may change anything: the confined objects it doesn't reassign still
                // hold what they held, but what it writes through them)
                var confined = p.Source.Confined.Where(c => !assigned.Contains(c)).ToList();
                if (entry != null && confined.Count > 0)
                {
                    var cf = new HConfinedFrame { Head = head };
                    foreach (var c in confined)
                    {
                        cf.Locals[c] = new HashSet<string>();
                    }
                    // (written through it, or through a copy of it, as a ref local's array is)
                    foreach (var c in confined)
                    {
                        var copies = Copies(p, c);
                        foreach (var (map, at) in frame.Stores)
                        {
                            if (at == null || Holds(at, copies))
                            {
                                cf.Locals[c].Add(map);
                            }
                        }
                        foreach (var call in body.SelectMany(b => b.Stmts).OfType<MCall>())
                        {
                            if (Holds(call.Receiver, copies))
                            {
                                cf.Locals[c].Add(AnyModel);
                            }
                            if (call.Args.Any(a => Holds(a, copies)))
                            {
                                cf.RemoveLocal(c);
                                break;
                            }
                        }
                    }
                    // (what may write any array or list doesn't write these)
                    foreach (var c in confined.Where(p.Source.LoopCopies.Contains))
                    {
                        cf.Locals[c] = new HashSet<string>();
                    }
                    if (cf.Locals.Count > 0)
                    {
                        hEntry.InsertStmt(0, cf);
                        foreach (var b in hInto)
                        {
                            b.AddStmt(new HConfinedSnapshot { Head = head });
                        }
                    }
                }
                // (the atomic fields at the loop's head: steps since the loop was entered, of a snapshot taken on the way in)
                if (entry?.Stmts.OfType<MAtomicSteps>().FirstOrDefault() is MAtomicSteps steps && steps.Head < 0)
                {
                    var atomic = p.Source.Fields.Where(f => Atomics.IsAtomic(f) && Atomics.StepOf(f) != null && IsField(f)).Select(f => (map: FieldMap(f), type: TypeOf(FieldType(f)))).Distinct().ToList();
                    var into = hInto;
                    if (atomic.Count > 0 && into.Count > 0)
                    {
                        steps.Head = head;
                        p.Source.AddLocal(KLocal.Of($"as{head}$Alloc", "[Ref]bool"));
                        foreach (var (map, _) in atomic)
                        {
                            steps.AddMap(map);
                        }
                        // (the fields' values then: the heap's, kept)
                        var kept = Variables(atomic.Select(a => a.map)).Select(of => (of, copy: Kept($"as{head}", of))).ToList();
                        foreach (var (_, copy) in kept)
                        {
                            p.Source.AddLocal(KLocal.Of(copy.name, copy.type));
                        }
                        foreach (var b in into)
                        {
                            b.AddStmt(MAssign.Of($"as{head}$Alloc", new MVar("$Alloc")));
                            foreach (var (of, copy) in kept)
                            {
                                b.AddStmt(MAssign.Of(copy.name, new MVar(of)));
                            }
                        }
                    }
                }
                // (the fields only construction writes: code the loop calls makes no object that was there on its entry.
                // Not where the loop's caller runs within it, at an await or an iterator's yield: that may be a constructor)
                var all = body.SelectMany(b => b.Stmts).ToList();
                if (entry != null && all.Any(s => s is MCall || s is MInvoke || s is MHavocAll || s is MNewObj) &&
                    !all.Any(s => s is MAwait || s is MHavocAll { Callers: true }))
                {
                    var stored = new HashSet<string>(all.OfType<MFieldStore>().Select(s => FieldMap(s.Field)));
                    var fixedFrame = new HFixedFrame { Head = head };
                    foreach (var f in p.Source.Fields.Where(f => IsField(f) && KernelTypes.FixedOnceMade(f)).OrderBy(FieldMap, System.StringComparer.Ordinal))
                    {
                        var map = FieldMap(f);
                        if (stored.Contains(map) || fixedFrame.Maps.Contains(map))
                        {
                            continue;
                        }
                        fixedFrame.Maps.Add(map);
                    }
                    foreach (var (name, type) in fixedFrame.Maps.Select(map => Kept($"fx{head}", map)).Distinct().ToList())
                    {
                        p.Source.AddLocal(KLocal.Of(name, type));
                    }
                    if (fixedFrame.Maps.Count > 0 && hInto.Count > 0)
                    {
                        p.Source.AddLocal(KLocal.Of($"fx{head}$Alloc", "[Ref]bool"));
                        hEntry.InsertStmt(0, fixedFrame);
                        foreach (var b in hInto)
                        {
                            b.AddStmt(new HFixedSnapshot { Frame = fixedFrame });
                        }
                    }
                }
                // (in a constructor, the object nobody was handed yet: code the loop calls reaches none of it)
                if (entry != null && p.Source.OwnTillHanded && hInto.Count > 0 && all.Any(s => s is MCall || s is MInvoke || s is MHavocAll || s is MNewObj))
                {
                    var stored = new HashSet<string>(all.OfType<MFieldStore>().Select(s => FieldMap(s.Field)));
                    var own = new HOwnFrame { Head = head, Escapes = p.Source.ThisEscapes };
                    foreach (var f in InstanceFields(p.Source.Method.ContainingType).Where(IsField))
                    {
                        var map = FieldMap(f);
                        if (stored.Contains(map) || own.Maps.Contains(map))
                        {
                            continue;
                        }
                        own.Maps.Add(map);
                        p.Source.AddLocal(KLocal.Of($"ow{head}{map}", TypeOf(FieldType(f))));
                    }
                    if (own.Maps.Count > 0)
                    {
                        hEntry.InsertStmt(0, own);
                        foreach (var b in hInto)
                        {
                            b.AddStmt(new HOwnSnapshot { Frame = own });
                        }
                    }
                }
                h.LoopFrames[head] = frame;
                if (frame.Anything || entry == null)
                {
                    continue;
                }
                hEntry.InsertStmt(0, frame);
                foreach (var b in hInto)
                {
                    b.AddStmt(new HSnapshot { Frame = frame });
                }
            }
        }

        private static bool HasInitializer(ISymbol field) =>
            field.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).Any(s =>
                s is Microsoft.CodeAnalysis.CSharp.Syntax.VariableDeclaratorSyntax v && v.Initializer != null ||
                s is Microsoft.CodeAnalysis.CSharp.Syntax.PropertyDeclarationSyntax pd && pd.Initializer != null);
    }
}
