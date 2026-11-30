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

        /// <summary>Allocates t: not null, not allocated before (so no reference in hand), now allocated.</summary>
        private static void Allocate(List<IHeapStmt> stmts, string var, MExpr extra = null)
        {
            var t = new MVar(var);
            stmts.Add(MHavoc.Of(var));
            MExpr fresh = AndAlso(NotNull(t), Not(Sel("$Alloc", t)));
            stmts.Add(MAssume.Of(extra == null ? fresh : AndAlso(fresh, extra)));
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
            var blocks = p.Blocks.Select(b => HBlock.Of(b, Statements(p, b))).ToList();
            var h = HProcedure.Of(p, entry, blocks);
            LoopFrames(p, h);
            return h;
        }

        /// <summary>A block's statements at level 3: stores map updates, allocations made, the rest as they are.</summary>
        private static List<IHeapStmt> Statements(MProcedure p, MBlock b)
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
                            stmts.Add(MMapUpdate.Of(map, fs.Instance, fs.Value));
                            break;
                        }
                        case MNewObj n:
                        {
                            var t = new MVar(n.Var);
                            p.Source.AddModifies("$Alloc");
                            p.Source.AddAnyWrite("$Alloc");
                            Allocate(stmts, n.Var);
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
                                stmts.Add(MCall.OfConstructor(n, t));
                            }
                            else
                            {
                                // an implicit constructor runs the initializers: what they make isn't known here (a non-nullable field's is set)
                                foreach (var field in InstanceFields(n.Type).Where(f => HasInitializer(f) || IsNullable(FieldType(f)) && NotNullable(FieldType(f))))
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
                            p.Source.AddAnyWrite(row.Map);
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
                            var map = Elements(st.ArrayType);
                            p.Source.AddModifies(map);
                            p.Source.AddAnyWrite(map);
                            stmts.Add(MMapUpdate.Of(map, st.Array, index: st.Index, value: st.Value));
                            break;
                        }
                        case MNew n:
                        {
                            var map = Elements(n.ArrayType);
                            var t = new MVar(n.Var);
                            p.Source.AddModifies("$Alloc");
                            p.Source.AddAnyWrite("$Alloc");
                            // (a negative size throws: the path ends)
                            stmts.Add(MAssume.Of(Ge(n.Size, MLit.Zero)));
                            Allocate(stmts, n.Var, AndAlso(Eq(Length(t), n.Size), new MOp("$arr", t)));
                            // (of a type parameter's values: each cell the default of a T generic code doesn't know, a box
                            // nothing is known of; the cells an initializer gives are those)
                            if (IsBoxArray(n.ArrayType))
                            {
                                if (n.Cells != null)
                                {
                                    stmts.Add(MAssume.Of(RowIs(map, t, n.Cells)));
                                }
                                for (int k = 0; k < (n.Elements?.Length ?? 0); k++)
                                {
                                    stmts.Add(MAssume.Of(Eq(Sel(new MVar(map), t, new MLit(k.ToString())), n.Elements[k])));
                                }
                                break;
                            }
                            var zero = ElementValue(map) switch { "bool" => "false", "Ref" => "null", _ => "0" };
                            // (a struct's array: each cell the struct's default value)
                            var element = ((IArrayTypeSymbol)n.ArrayType).ElementType;
                            MExpr cell = IsStruct(element) ? MathTypes.StructDefault(element)
                                : IsFloating(element) ? MathTypes.FloatLiteral(0.0, element)
                                : new MLit(zero);
                            // (the new array's cells are what it is made with: an object not allocated before has cells
                            // nothing was known of, so they are these, and no array's cells change. Cell by cell, the
                            // initializer's and then every other: a row's equality with a lambda is hard on the solver)
                            if (n.Cells != null)
                            {
                                stmts.Add(MAssume.Of(RowIs(map, t, n.Cells)));
                                break;
                            }
                            int given = n.Elements?.Length ?? 0;
                            for (int k = 0; k < given; k++)
                            {
                                stmts.Add(MAssume.Of(Eq(Sel(new MVar(map), t, new MLit(k.ToString())), n.Elements[k])));
                            }
                            var j = new MVar("j$");
                            stmts.Add(MAssume.Of(MQuant.ForAll("j$", Eq(Sel(new MVar(map), t, j), cell),
                                given == 0 ? null : OrElse(Lt(j, MLit.Zero), Le(new MLit(given.ToString()), j)))));
                            break;
                        }
                        // (as a new array: its models' rows are what it is made with, and no collection's change)
                        case MNewCollection n:
                            p.Source.AddModifies("$Alloc");
                            p.Source.AddAnyWrite("$Alloc");
                            Allocate(stmts, n.Var);
                            foreach (var (map, value) in n.Rows)
                            {
                                stmts.Add(MAssume.Of(RowIs(map, new MVar(n.Var), value)));
                            }
                            break;
                        case MLambda lam:
                            // (a new reference: no other delegate's facts are its)
                            p.Source.AddModifies("$Alloc");
                            p.Source.AddAnyWrite("$Alloc");
                            Allocate(stmts, lam.Var);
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
        /// Each loop's frame at its head, and a snapshot on each way in (HLoopFrame). What a loop writes is read from
        /// level 2's blocks (its stores, allocations, calls); the frames go into level 3's, first in its head and last in
        /// each block into it.
        /// </summary>
        private static void LoopFrames(MProcedure p, HProcedure h)
        {
            foreach (var (head, last) in p.Source.LoopBodies)
            {
                var body = p.Blocks.Where(b => b.Ordinal >= head && b.Ordinal <= last).ToList();
                var assigned = new HashSet<string>(body.SelectMany(b => b.Stmts).Select(s => s switch
                {
                    MAssign a => a.Var, MCall c => c.Result, MInvoke iv => iv.Result, MLambda lam => lam.Var, MNew n => n.Var, MNewCollection c => c.Var, MNewObj o => o.Var, MHavoc h => h.Var, _ => null,
                }).Where(x => x != null));
                var frame = new HLoopFrame { Head = head };
                foreach (var s in body.SelectMany(b => b.Stmts))
                {
                    switch (s)
                    {
                        case MStore st:
                            frame.Stores.Add((Elements(st.ArrayType), st.Array));
                            break;
                        case MFieldStore fs:
                            frame.Stores.Add((FieldMap(fs.Field), fs.Instance));
                            break;
                        case MRow row:
                            frame.Stores.Add((row.Map, row.Ref));
                            break;
                        case MFill fill:
                            frame.Stores.Add((fill.Map, null));
                            break;
                        // (a map assigned whole)
                        case MAssign { Var: var whole } when whole.StartsWith("$"):
                            frame.Stores.Add((whole, null));
                            break;
                        case MHavoc { Var: var forgotten } when forgotten.StartsWith("$"):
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
                            }
                            break;
                        case MCall c:
                            frame.Calls.Add((c.Callee, c.Receiver, c.Args, c.Phase != 2));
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
                            break;
                    }
                }
                frame.Assigned.UnionWith(assigned);
                frame.Assigned.UnionWith(body.SelectMany(b => b.Stmts).SelectMany(s => s switch
                {
                    MCall c => c.RefOuts.Select(x => x.var).Append(c.ThisOut),
                    MNewExc e => new[] { e.Var },
                    _ => Enumerable.Empty<string>(),
                }).Where(x => x != null));
                var entry = p.Blocks.FirstOrDefault(b => b.Label == $"b{head}");
                var hEntry = h.Blocks.FirstOrDefault(b => b.Label == $"b{head}");
                var hInto = h.Blocks.Where(b => b.Ordinal < head && b.Jump is KGoto g && g.Targets.Contains($"b{head}")).ToList();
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
                    foreach (var st in body.SelectMany(b => b.Stmts))
                    {
                        switch (st)
                        {
                            case MStore ks when ks.Array is MVar kv && cf.Locals.ContainsKey(kv.Name):
                                cf.Locals[kv.Name].Add(Elements(ks.ArrayType));
                                break;
                            case MFieldStore kf when kf.Instance is MVar fv && cf.Locals.ContainsKey(fv.Name):
                                cf.Locals[fv.Name].Add(FieldMap(kf.Field));
                                break;
                            case MCall kc when kc.Receiver is MVar rv && cf.Locals.ContainsKey(rv.Name):
                                cf.Locals[rv.Name].Add("$M.");
                                break;
                            case MCall kc2:
                                foreach (var a in kc2.Args.OfType<MVar>().Where(a => cf.Locals.ContainsKey(a.Name)))
                                {
                                    cf.RemoveLocal(a.Name);
                                }
                                break;
                        }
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
                        foreach (var (map, type) in atomic)
                        {
                            steps.AddMap(map);
                            p.Source.AddLocal(KLocal.Of($"as{head}{map}", "[Ref]" + type));
                        }
                        foreach (var b in into)
                        {
                            b.AddStmt(MAssign.Of($"as{head}$Alloc", new MVar("$Alloc")));
                            foreach (var (map, _) in atomic)
                            {
                                b.AddStmt(MAssign.Of($"as{head}{map}", new MVar(map)));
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
                        p.Source.AddLocal(KLocal.Of($"fx{head}{map}", "[Ref]" + TypeOf(FieldType(f))));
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
