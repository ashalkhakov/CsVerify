using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// EF's entries as values. ctx.Entry(o) is $entry(c, o), a reference its context and its entity are read back from
    /// ($ectx, $eobj); entry.Property(...) of one is $pentry(e, k), of an entry and a column of the model. As
    /// references they are kept in locals, passed to methods and returned like any other. An entry's State is the
    /// tracker's of its context and entity; a property entry's CurrentValue is the entity's property where the column
    /// is known where it's read (through locals and the program's methods read as their bodies), else a value of its
    /// type, as a shadow column's and an OriginalValue are. CurrentValues["P"] and OriginalValues["P"] of an entry are read as
    /// those; SetValues writes the columns, and Reference(...).Load() the navigation.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>EF's EntityEntry or PropertyEntry (generic or not).</summary>
        internal static bool IsEntryType(ITypeSymbol t) =>
            t is INamedTypeSymbol { Name: "EntityEntry" or "PropertyEntry" } n && n.ContainingNamespace?.ToDisplayString() == "Microsoft.EntityFrameworkCore.ChangeTracking";

        private static bool IsPropertyEntry(ITypeSymbol t) => t is INamedTypeSymbol { Name: "PropertyEntry" } && IsEntryType(t);

        /// <summary>A column's number, the same in every run: of its entity's and its own name.</summary>
        private static uint ColumnId(EfModel.Entity e, string name)
        {
            uint h = 2166136261;
            foreach (char c in e?.Type.ToDisplayString() + "." + name)
            {
                h = (h ^ c) * 16777619;
            }
            return h & 0x7fffffff;
        }

        /// <summary>
        /// The entry an operation is, as a term: Entry(o) and Property(...) by what they are of; any other (a local, a
        /// parameter, a call's result) the reference it is, which must not be null where it's used.
        /// </summary>
        private KExpr EntryTerm(IOperation op, IParameterSymbol result, bool spec)
        {
            op = Unconverted(op);
            switch (op)
            {
                case IInvocationOperation { TargetMethod.Name: "Entry", Instance: { } ctx, Arguments: [var arg] } entry when KernelTypes.Ef.IsContextType(ctx.Type):
                {
                    if (KernelTypes.Ef.EntityOf(Unconverted(arg.Value).Type) == null && !IsRefParameter(Unconverted(arg.Value).Type))
                    {
                        throw new NotTranslated("EF's Entry of what isn't an entity");
                    }
                    if (spec)
                    {
                        var c = Spec(ctx, result);
                        var o = Spec(Unconverted(arg.Value), result);
                        return new KOp("$need", AndAlso(NotNull(c), NotNull(o)), new KOp("$entry", c, o));
                    }
                    var (ec, eo, _) = EntryOf(entry) ?? throw new NotTranslated("EF's Entry of what isn't an entity");
                    return new KOp("$entry", ec, eo);
                }
                case IInvocationOperation { TargetMethod.Name: "Property", Instance: { } of, Arguments.Length: 1 } prop when IsEntryType(of.Type):
                {
                    // (of a type parameter's entity: the column its name says, of whichever entity it is called with)
                    if ((of.Type as INamedTypeSymbol)?.TypeArguments.FirstOrDefault() is ITypeParameterSymbol && prop.Arguments[0].Value.ConstantValue is { HasValue: true, Value: string named })
                    {
                        return new KOp("$pentry", EntryTerm(of, result, spec), KLit.Of(ColumnId(null, named)));
                    }
                    var (e, p, shadow, _) = ColumnOfEntry(prop) ?? throw new NotTranslated("EF's entry, of a column the model hasn't");
                    return new KOp("$pentry", EntryTerm(of, result, spec), KLit.Of(ColumnId(e, p?.Name ?? shadow)));
                }
                // (a method of the program that gives an entry of its arguments and does nothing else, an extension naming a
                // column say: the entry its body is, of the arguments)
                case IInvocationOperation call when call.TargetMethod.DeclaringSyntaxReferences.Length > 0 && InlinedBody(call) is var (locals, value) && locals.Count == 0 &&
                                                    IsEntryType(value.Type) && Pure(value, null, 0):
                {
                    if (spec)
                    {
                        return SpecInlined(call, result);
                    }
                    var bound = new List<IParameterSymbol>();
                    foreach (var a in call.Arguments.OrderBy(a => a.Parameter.Ordinal))
                    {
                        var x = Once(a.Value);
                        if (x is not KVar { Name: var name })
                        {
                            name = Declare("t$" + _temps++, a.Value.Type);
                            Emit(KAssign.Of(name, x));
                        }
                        var parameter = a.Parameter.OriginalDefinition;
                        if (_assigned.ContainsKey(parameter))
                        {
                            throw new NotTranslated("an entry's method called within itself");
                        }
                        _assigned[parameter] = name;
                        bound.Add(parameter);
                    }
                    try
                    {
                        return EntryTerm(value, null, spec: false);
                    }
                    finally
                    {
                        foreach (var parameter in bound)
                        {
                            _assigned.Remove(parameter);
                        }
                    }
                }
                default:
                {
                    if (spec)
                    {
                        var v = Spec(op, result);
                        return new KOp("$need", NotNull(v), v);
                    }
                    var x = Once(op);
                    Emit(KCheck.Of(NotNull(x), "CSV1013", op.Syntax, $"'{op.Syntax}' might be null: an entry is read of it"));
                    return x;
                }
            }
        }

        /// <summary>
        /// The column a Property call of an entry names, without evaluating anything: by a lambda of the row's property,
        /// or by its name (the class's property of the name, else the model's shadow column), of the type the call
        /// says. Null where the model has no such column.
        /// </summary>
        private (EfModel.Entity e, IPropertySymbol p, string shadow, ITypeSymbol type)? ColumnOfEntry(IInvocationOperation prop, EfModel.Entity of = null)
        {
            // (of: the entity where the entry is read, for a generic method's entry of its type parameter)
            var entity = (prop.Instance?.Type as INamedTypeSymbol)?.TypeArguments.FirstOrDefault() is ITypeSymbol et && KernelTypes.Ef.EntityOf(et) is EfModel.Entity own ? own : of;
            if (entity == null)
            {
                return null;
            }
            var arg = prop.Arguments[0].Value;
            if (arg.ConstantValue is { HasValue: true, Value: string name })
            {
                var (p, type) = NamedColumn(entity, name) ?? default;
                var said = prop.TargetMethod.TypeArguments.FirstOrDefault();
                return type == null || said != null && !SymbolEqualityComparer.Default.Equals(type, said) ? null : (entity, p, p == null ? name : null, type);
            }
            return PureLambda(arg) is var (body, p1, _) && Unconverted(body) is IPropertyReferenceOperation { Instance: IParameterReferenceOperation r, Property: var lp } &&
                   SymbolEqualityComparer.Default.Equals(r.Parameter, p1) && IsField(lp)
                ? (entity, lp, null, lp.Type)
                : null;
        }

        /// <summary>
        /// The column a property entry is of, where that is known where it's read: its Property call, through locals
        /// set once, the flow graph's captures and the program's methods read as their bodies. Else null.
        /// </summary>
        private (EfModel.Entity e, IPropertySymbol p, string shadow, ITypeSymbol type)? StaticColumn(IOperation op, int depth = 0, EfModel.Entity entity = null)
        {
            op = Unconverted(op);
            // (the entity, from where it's read: a generic method's body names only its type parameter)
            entity ??= IsPropertyEntry(op.Type) && ((INamedTypeSymbol)op.Type).TypeArguments.FirstOrDefault() is ITypeSymbol et ? KernelTypes.Ef.EntityOf(et) : null;
            switch (op)
            {
                case IInvocationOperation { TargetMethod.Name: "Property", Instance: { } of, Arguments.Length: 1 } prop when IsEntryType(of.Type):
                    return ColumnOfEntry(prop, entity);
                case ILocalReferenceOperation l when depth < 8 && Initializer(l) is IOperation init:
                    return StaticColumn(init, depth + 1, entity);
                case IFlowCaptureReferenceOperation c when depth < 8 && _captured.TryGetValue(c.Id, out var cv):
                    return StaticColumn(cv, depth + 1, entity);
                case IInvocationOperation call when depth < 8 && call.TargetMethod.DeclaringSyntaxReferences.Length > 0 && InlinedBody(call) is var (_, value):
                    return StaticColumn(value, depth + 1, entity);
                default:
                    return null;
            }
        }

        /// <summary>
        /// The column a property entry of a type parameter's entity is of, by its name and type, followed as
        /// <see cref="StaticColumn"/> follows one: which entity's isn't known. Else null.
        /// </summary>
        private (string name, ITypeSymbol type)? ColumnOfParameter(IOperation op, int depth = 0)
        {
            op = Unconverted(op);
            return op switch
            {
                IInvocationOperation { TargetMethod.Name: "Property", Instance: { } of, Arguments: [{ Value.ConstantValue: { HasValue: true, Value: string name } }], TargetMethod.TypeArguments: [var type] }
                    when IsEntryType(of.Type) && (of.Type as INamedTypeSymbol)?.TypeArguments.FirstOrDefault() is ITypeParameterSymbol => (name, type),
                ILocalReferenceOperation l when depth < 8 && Initializer(l) is IOperation init => ColumnOfParameter(init, depth + 1),
                IFlowCaptureReferenceOperation c when depth < 8 && _captured.TryGetValue(c.Id, out var cv) => ColumnOfParameter(cv, depth + 1),
                IInvocationOperation call when depth < 8 && call.TargetMethod.DeclaringSyntaxReferences.Length > 0 && InlinedBody(call) is var (_, value) => ColumnOfParameter(value, depth + 1),
                _ => null,
            };
        }

        /// <summary>
        /// A column of a name and a type set, of an entity whose type isn't known here: the property written, of an
        /// entity whose class has it; what tracks it told, of any that has the column. One that has none makes EF throw.
        /// </summary>
        private void WriteColumnOfAny(string name, ITypeSymbol type, KExpr o, KExpr value, SyntaxNode at)
        {
            var having = KernelTypes.Ef.Entities.Select(e => (e, column: NamedColumn(e, name)))
                .Where(x => x.column is var (_, t) && SymbolEqualityComparer.Default.Equals(t, type)).Select(x => (x.e, x.column.Value.p)).ToList();
            if (having.FirstOrDefault(x => x.p == null ? !x.e.ShadowPlain.Contains(name) : x.e.ForeignKeys.Values.Any(k => SymbolEqualityComparer.Default.Equals(k.OriginalDefinition, x.p.OriginalDefinition))) is { e: { } linked })
            {
                throw new NotTranslated($"EF's CurrentValue of {name}, set, of an entity that may be {linked.Type.Name}, whose {name} is a key or a foreign key");
            }
            value = Hoisted(value, type);
            _p.AddWarning(new VerificationDiagnostic("CSV1900", false, $"'{at}': whether the entity has a column {name} of this type isn't checked, as its type isn't known", at.GetLocation().GetLineSpan()));
            MayThrow();
            foreach (var group in having.GroupBy(x => x.p?.OriginalDefinition, SymbolEqualityComparer.Default))
            {
                var entities = group.Select(x => x.e).ToList();
                var required = group.Where(x => IsNullable(type) && (x.p != null ? NotNullable(x.p.Type) : x.e.ShadowNotNull.Contains(name))).Select(x => Isa(o, x.e)).ToList();
                if (required.Count > 0)
                {
                    Emit(KCheck.Of(OrElse(NotNull(value), Not(required.Aggregate(OrElse))), "CSV1014", at, $"'{at}' is set to a value that might be null, and the column {name} may not be nullable"));
                }
                var one = If(entities.Select(e => Isa(o, e)).Aggregate(OrElse));
                if (group.Key is IPropertySymbol property)
                {
                    WriteColumn(property, null, o, entities[0], value, at);
                }
                else
                {
                    ColumnWritten(o, entities);
                }
                Else(one);
                EndIf(one);
            }
        }

        /// <summary>A reference, evaluated once: itself, or a variable of its value.</summary>
        private KExpr RefOnce(KExpr e)
        {
            if (e is KVar || e is KLit)
            {
                return e;
            }
            var t = "t$" + _temps++;
            _p.AddLocal(KLocal.Of(t, "Ref"));
            Emit(KAssign.Of(t, e));
            return new KVar(t);
        }

        /// <summary>An entry's context, entity and entity type, of an operation of an entry's or a property entry's type.</summary>
        private (KExpr c, KExpr o, EfModel.Entity e) EntryParts(IOperation op, IParameterSymbol result, bool spec)
        {
            var x = EntryTerm(op, result, spec);
            var entry = IsPropertyEntry(Unconverted(op).Type) ? new KOp("$pof", x) : x;
            var entity = (Unconverted(op).Type as INamedTypeSymbol)?.TypeArguments.FirstOrDefault() is ITypeSymbol et ? KernelTypes.Ef.EntityOf(et) : null;
            return (new KOp("$ectx", entry), new KOp("$eobj", entry), entity);
        }

        /// <summary>
        /// A read of an entry's State, or a property entry's CurrentValue (the entity's property, where the column is
        /// known and the class has it; else a value of its type) or OriginalValue (a value of its type); null for
        /// another property.
        /// </summary>
        private KExpr EntryRead(IPropertyReferenceOperation pr, IParameterSymbol result, bool spec)
        {
            if (KernelTypes.Ef == null || pr.Instance == null || !IsEntryType(pr.Instance.Type) || pr.Property.Name is not ("State" or "CurrentValue" or "OriginalValue" or "Entity" or "IsModified"))
            {
                return null;
            }
            bool column = IsPropertyEntry(pr.Instance.Type);
            var known = column ? StaticColumn(pr.Instance) : null;
            var (c, o, _) = EntryParts(pr.Instance, result, spec);
            switch (pr.Property.Name)
            {
                case "State" when !column:
                    return State(c, o);
                // (the entity it is an entry of, never null: EF has no entry of null)
                case "Entity" when !column && InSubset(pr.Type):
                {
                    if (spec)
                    {
                        return o;
                    }
                    var entity = RefOnce(o);
                    Emit(KAssume.Of(Ne(entity, Null), Why.Library));
                    return entity;
                }
                // (whether the column is to be written: EF compares it with the value read, which isn't known here)
                case "IsModified" when column && !spec:
                    return Unknown(null, pr.Type, notNull: true);
                case "CurrentValue" or "OriginalValue" when column && (known is { p: { } } && pr.Property.Name == "CurrentValue" || InSubset(pr.Type)):
                    return ColumnValue(pr.Property.Name == "CurrentValue", known?.e, known?.p, o, pr.Type, pr.Syntax, spec);
                default:
                    throw new NotTranslated("EF's " + pr.Property.Name + " of an entry");
            }
        }

        /// <summary>
        /// A column's value in an entry: its current one the entity's property, where the class has the column (p); a
        /// shadow column's, and any original one, a value of its type, not null where the column isn't nullable.
        /// </summary>
        private KExpr ColumnValue(bool current, EfModel.Entity e, IPropertySymbol p, KExpr o, ITypeSymbol type, SyntaxNode at, bool spec)
        {
            if (current && p != null)
            {
                _p.AddField(p.OriginalDefinition);
                return Held(p, new KField
                {
                    Field = p.OriginalDefinition,
                    Instance = o,
                    OnThis = false,
                    NoNull = spec,
                    At = at,
                    InstanceAt = at,
                });
            }
            return spec ? Sel(new KVar(ValueMap(type)), o) : Unknown(null, type, notNull: type.IsValueType || p != null && e.NotNullColumn(p));
        }

        // ------------------------------------------------------------------ an entry's values by name

        /// <summary>Entry(o).CurrentValues or Entry(o).OriginalValues: the entry, and which; null for anything else.</summary>
        private (IOperation entry, bool current)? EntryValues(IOperation op) =>
            op != null && TrackerReceiverOf(op) is IPropertyReferenceOperation { Property.Name: "CurrentValues" or "OriginalValues", Instance: { } entry } pr &&
            IsEntryType(entry.Type) && !IsPropertyEntry(entry.Type) ? (entry, pr.Property.Name == "CurrentValues") : null;

        /// <summary>
        /// The parts of the entry whose values an operation is: kept by the flow graph, where a later argument branches or
        /// has an initializer, of the entry as it was read there (StatementOfFlowCapture).
        /// </summary>
        private (KExpr c, KExpr o) EntryPartsOfValues(IOperation values, IOperation entry)
        {
            if (Unconverted(values) is IFlowCaptureReferenceOperation r)
            {
                var kept = new KVar(Capture(r.Id, r.Type));
                return (new KOp("$ectx", kept), new KOp("$eobj", kept));
            }
            var (c, o, _) = EntryParts(entry, null, spec: false);
            return (c, o);
        }

        /// <summary>
        /// The column one of an entry's values is of, by a constant name: Entry(o).OriginalValues["P"], or
        /// .GetValue&lt;T&gt;("P"). Null for anything else, and for a name the model hasn't.
        /// </summary>
        private (IOperation entry, bool current, EfModel.Entity e, IPropertySymbol p, ITypeSymbol type)? NamedValue(IOperation op)
        {
            var (of, name) = Unconverted(op) switch
            {
                IPropertyReferenceOperation { Property.IsIndexer: true, Arguments: [{ Value.ConstantValue: { HasValue: true, Value: string x } }] } i => (i.Instance, x),
                IInvocationOperation { TargetMethod: { Name: "GetValue", Arity: 1 }, Arguments: [{ Value.ConstantValue: { HasValue: true, Value: string x } }] } g => (g.Instance, x),
                _ => (null, null),
            };
            if (KernelTypes.Ef == null || EntryValues(of) is not var (entry, current) || (entry.Type as INamedTypeSymbol)?.TypeArguments.FirstOrDefault() is not ITypeSymbol et ||
                KernelTypes.Ef.EntityOf(et) is not EfModel.Entity e || NamedColumn(e, name) is not var (p, type))
            {
                return null;
            }
            return (entry, current, e, p, type);
        }

        /// <summary>The column of a name: the class's property, or the model's shadow column (p null); with its type.</summary>
        private static (IPropertySymbol p, ITypeSymbol type)? NamedColumn(EfModel.Entity e, string name) =>
            EfModel.PropertiesOf(e.Type).FirstOrDefault(x => x.Name == name && IsField(x)) is IPropertySymbol p ? (p, p.Type) :
            e.Shadow.TryGetValue(name, out var shadow) ? (null, shadow) : null;

        /// <summary>
        /// A read of an entry's value by its column's name, as the type the program reads it at: the cast of the
        /// indexer's object, or GetValue's T. It must be the column's: EF gives the value boxed. Null for another operation.
        /// </summary>
        private KExpr NamedValueRead(IOperation op, IParameterSymbol result, bool spec)
        {
            var (read, at) = op switch
            {
                IConversionOperation { OperatorMethod: null } c when Unconverted(c.Operand) is IPropertyReferenceOperation { Property.IsIndexer: true } i => (i, c.Type),
                // (a cast to a class, which its reader looked through)
                IPropertyReferenceOperation { Property.IsIndexer: true, Parent: IConversionOperation { OperatorMethod: null } c } i => (i, c.Type),
                IInvocationOperation { TargetMethod.Name: "GetValue" } g => ((IOperation)g, g.Type),
                _ => (null, null),
            };
            if (read == null || NamedValue(read) is not var (entry, current, e, p, type))
            {
                return null;
            }
            if (!SymbolEqualityComparer.Default.Equals(type, at) || !InSubset(type))
            {
                throw new NotTranslated($"'{op.Syntax}': the column is of {type}");
            }
            var (_, o, _) = EntryParts(entry, result, spec);
            return ColumnValue(current, e, p, o, type, op.Syntax, spec);
        }

        /// <summary>Entry(o).CurrentValues["P"] = v: the entity's property written, as Property("P").CurrentValue = v writes it.</summary>
        private bool NamedValueAssign(ISimpleAssignmentOperation a)
        {
            if (a.Target is not IPropertyReferenceOperation { Property.IsIndexer: true } || NamedValue(a.Target) is not var (entry, current, e, p, type))
            {
                return false;
            }
            var given = a.Value;
            while (given is IConversionOperation { IsImplicit: true } boxed)
            {
                given = boxed.Operand;
            }
            if (!current || p == null || !SymbolEqualityComparer.Default.Equals(given.Type, type))
            {
                throw new NotTranslated($"'{a.Syntax}': a write of a value that isn't a property's of the class, or of another type than it");
            }
            var (by, of) = EntryPartsOfValues(((IPropertyReferenceOperation)a.Target).Instance, entry);
            var c = RefOnce(by);
            var o = RefOnce(of);
            WriteColumn(p, c, o, e, Expr(given), a.Target.Syntax);
            return true;
        }

        /// <summary>A column's current value set through an entry: the entity's property written, and what tracks it told.</summary>
        private void WriteColumn(IPropertySymbol column, KExpr c, KExpr o, EfModel.Entity e, KExpr value, SyntaxNode at)
        {
            if (IsNullable(column.Type) && NotNullable(column.Type))
            {
                Emit(KCheck.Of(NotNull(value), "CSV1014", at, $"'{at}' is set to a value that might be null, and {column.Name} isn't nullable"));
            }
            _p.AddField(column.OriginalDefinition);
            Emit(new KFieldStore
            {
                Field = column.OriginalDefinition,
                Instance = o,
                Value = ToHold(column, value),
                At = at,
                InstanceAt = at,
            });
            TrackerFieldWrite(column, o, e.Type, at);
            // (a foreign key set through the entry: EF links by it at once)
            if (e.ForeignKeys.Values.Any(k => SymbolEqualityComparer.Default.Equals(k.OriginalDefinition, column.OriginalDefinition)))
            {
                Relinked(c, o, e, at, Ne(State(c, o), I(EfDetached)));
            }
        }

        /// <summary>
        /// Entry(o).CurrentValues.SetValues(from): each column with the name of a property of from is set to it, from
        /// an entity or any other object, of a class nothing derives from (EF reads the object's own type). A key
        /// may not change: EF throws where it would (CSV1033).
        /// </summary>
        private void SetValues(IInvocationOperation inv)
        {
            var at = inv.Syntax;
            var from = Unconverted(inv.Arguments[0].Value);
            if (EntryValues(inv.Instance) is not (var entry, true) || (entry.Type as INamedTypeSymbol)?.TypeArguments.FirstOrDefault() is not ITypeSymbol et ||
                KernelTypes.Ef.EntityOf(et) is not EfModel.Entity e)
            {
                throw new NotTranslated("EF's SetValues of an entry of what isn't an entity");
            }
            if (from.Type is not INamedTypeSymbol { TypeKind: TypeKind.Class } source || source.DeclaringSyntaxReferences.Length == 0 ||
                !source.IsSealed && _model.Compilation.GetSymbolsWithName(_ => true, SymbolFilter.Type).OfType<INamedTypeSymbol>().Any(t => !SymbolEqualityComparer.Default.Equals(t, source) && Inherits(t, source)))
            {
                throw new NotTranslated($"EF's SetValues of a {from.Type}: only of a class of the program's that no other derives from");
            }
            // (every property, private ones too: EF looks each column's name up in the object's type)
            var given = new Dictionary<string, IPropertySymbol>();
            for (var b = source; b != null && b.SpecialType != SpecialType.System_Object; b = b.BaseType)
            {
                foreach (var q in b.GetMembers().OfType<IPropertySymbol>().Where(q => !q.IsStatic && !q.IsIndexer && q.GetMethod != null))
                {
                    given.TryAdd(q.Name, q);
                }
            }
            var derived = KernelTypes.Ef.Entities.Where(x => !ReferenceEquals(x, e) && Inherits(x.Type, e.Type)).SelectMany(x => x.Shadow.Keys.Concat(EfModel.PropertiesOf(x.Type).Where(q => Mapped(q, x)).Select(q => q.Name)));
            var own = EfModel.PropertiesOf(e.Type).Where(q => Mapped(q, e)).ToDictionary(q => q.Name);
            if (e.Shadow.Keys.Concat(derived.Where(n => !own.ContainsKey(n))).FirstOrDefault(given.ContainsKey) is string unread)
            {
                throw new NotTranslated($"EF's SetValues of a {source.Name}: its {unread} sets a column {e.Type.Name} doesn't declare");
            }
            var columns = own.Values.Where(q => !e.References.Contains(q) && !e.Collections.Contains(q) && given.ContainsKey(q.Name)).ToList();
            var (ec0, eo0) = EntryPartsOfValues(inv.Instance, entry);
            var c = RefOnce(ec0);
            var o = RefOnce(eo0);
            var x = Once(from);
            NotNullHere(x, from, at);
            // (every value is read, then each is set)
            var values = new List<(IPropertySymbol column, KExpr value)>();
            // (a column with accessors of its own: what they keep it in, some field that is no column, isn't known after)
            bool computed = false;
            foreach (var column in columns)
            {
                var q = given[column.Name];
                if (!IsField(column))
                {
                    computed = true;
                    continue;
                }
                if (!IsField(column) || !IsField(q) || !SymbolEqualityComparer.Default.Equals(q.Type, column.Type))
                {
                    throw new NotTranslated($"EF's SetValues of {column.Name}, of {column.Type}, from {source.Name}'s {q.Name}, of {q.Type}");
                }
                _p.AddField(q.OriginalDefinition);
                values.Add((column, Once(Column(q, x), q.Type)));
            }
            if (computed)
            {
                foreach (var kept in WholeFields(e.Type).Where(f => f is not IPropertySymbol p || !Mapped(p, e)))
                {
                    _p.AddField(kept.OriginalDefinition);
                    Emit(new KFieldStore { Field = kept.OriginalDefinition, Instance = o, Value = Unknown(FieldType(kept)), At = at, InstanceAt = at });
                }
                // (a write of a tracked entity: not saved yet, Lowering.EfTracker's TrackerFieldWrite)
                SetUnsaved(c, OrElse(Unsaved(c), Ne(State(c, o), I(EfDetached))));
                MayThrow();
            }
            foreach (var (column, value) in values)
            {
                if (e.IsKeyProperty(column))
                {
                    _p.AddField(column.OriginalDefinition);
                    TrackerCheck(ValuesEqual(Column(column, o), value, column.Type, at, 0) ?? Eq(Column(column, o), value), "CSV1033", at,
                        $"'{at}' may change {column.Name}, part of a key of {e.Type.Name}, and EF throws: copy from an object with the same key");
                    continue;
                }
                WriteColumn(column, c, o, e, value, at);
            }
        }

        // ------------------------------------------------------------------ a reference loaded

        /// <summary>
        /// Entry(o).Reference(x => x.Nav).Load(), or LoadAsync(): the entry's operation, the navigation and what it leads
        /// to, where they are written so. Null for anything else.
        /// </summary>
        private (IOperation entry, EfModel.Entity e, IPropertySymbol nav, EfModel.Entity principal)? ReferenceLoaded(IInvocationOperation load)
        {
            if (load.TargetMethod.Name is not ("Load" or "LoadAsync") || load.Arguments.Any(a => !IsToken(a.Parameter.Type)) ||
                load.Instance == null || Unconverted(load.Instance) is not IInvocationOperation { TargetMethod.Name: "Reference", Instance: { } entry, Arguments: [var by] } ||
                !IsEntryType(entry.Type) || (entry.Type as INamedTypeSymbol)?.TypeArguments.FirstOrDefault() is not ITypeSymbol et || KernelTypes.Ef.EntityOf(et) is not EfModel.Entity e)
            {
                return null;
            }
            var nav = by.Value.ConstantValue is { HasValue: true, Value: string name } ? e.References.FirstOrDefault(r => r.Name == name)
                : PureLambda(by.Value) is var (body, p, _) && Unconverted(body) is IPropertyReferenceOperation { Instance: IParameterReferenceOperation r, Property: var named } &&
                  SymbolEqualityComparer.Default.Equals(r.Parameter, p) ? named : null;
            return nav != null && e.References.Contains(nav) && IsField(nav) && KernelTypes.Ef.EntityOf(nav.Type) is EfModel.Entity principal ? (entry, e, nav, principal) : null;
        }

        /// <summary>
        /// Loads a reference: it is as it was, or the row its foreign key names, tracked from here on; null still where
        /// there is none. EF links what it tracks with the row it read, so the other navigations to and from it may be
        /// others after. Of an entity not tracked, EF throws before EF Core 8; since, the row isn't tracked either, and is
        /// read again where the navigation held one (null, then, where the key names none).
        /// </summary>
        private void LoadReference((IOperation entry, EfModel.Entity e, IPropertySymbol nav, EfModel.Entity principal) load, SyntaxNode at)
        {
            var (entry, e, nav, principal) = load;
            var (ec0, eo0, _) = EntryParts(entry, null, spec: false);
            var c = RefOnce(ec0);
            var o = RefOnce(eo0);
            UsableContext(c, at);
            KExpr tracked = Ne(State(c, o), I(EfDetached));
            if (KernelTypes.Ef.LoadsUntracked)
            {
                var kept = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
                Emit(KAssign.Of(kept, tracked));
                tracked = new KVar(kept);
            }
            else
            {
                TrackerCheck(tracked, "CSV1001", at,
                    $"'{at}' may load a reference of an entity the context doesn't track, and EF throws: load one it read with tracking, or attach it first");
                tracked = KLit.True;
            }
            _p.AddField(nav.OriginalDefinition);
            var was = RefOnce(Column(nav, o));
            var name = "t$" + _temps++;
            _p.AddLocal(KLocal.Of(name, "Ref"));
            Emit(KHavoc.Of(name));
            var row = new KVar(name);
            var read = AndAlso(Ne(row, Null), Isa(row, principal));
            if (e.ForeignKeys.TryGetValue(nav, out var fk) && principal.Key.Count == 1 && KeyMatches(fk, principal.Key[0]))
            {
                read = AndAlso(read, ForeignKey(fk, o, principal.Key[0], row));
            }
            Emit(KSpecStmt.AssumedFree(OrElse(OrElse(Eq(row, was), AndAlso(Not(tracked), Eq(row, Null))), read), at, argumentAt: at));
            EntityThere(row, principal);
            RowValid(row, principal, AndAlso(Ne(row, was), Eq(State(c, row), I(EfDetached))), at);
            SetStates(c, Store(States(c), row, Ite(AndAlso(AndAlso(tracked, AndAlso(Ne(row, Null), Ne(row, was))), Eq(State(c, row), I(EfDetached))), I(Unchanged), State(c, row))));
            NavigationsMayLink(c, new[] { principal }, at);
            Emit(new KFieldStore
            {
                Field = nav.OriginalDefinition,
                Instance = o,
                Value = row,
                At = at,
                InstanceAt = at,
            });
            MayThrow();
        }

        /// <summary>
        /// Entry(o).Collection(...).Load() or .Reference(...).Load(), or LoadAsync(): the entry's operation and the entity
        /// the navigation leads to; null for anything else.
        /// </summary>
        private static (IOperation entry, EfModel.Entity of)? NavigationLoaded(IInvocationOperation load) =>
            load.TargetMethod.Name is "Load" or "LoadAsync" && load.Arguments.All(a => IsToken(a.Parameter.Type)) && load.Instance != null &&
            Unconverted(load.Instance) is IInvocationOperation { TargetMethod.Name: "Collection" or "Reference", Instance: { } entry } nav && IsEntryType(entry.Type) &&
            nav.Type is INamedTypeSymbol { Name: "CollectionEntry" or "ReferenceEntry", TypeArguments: [_, var row] } && KernelTypes.Ef.EntityOf(row) is EfModel.Entity of ? (entry, of) : null;

        /// <summary>
        /// Loads a navigation not known as a field (LoadReference's): rows of the entity it leads to are tracked from here
        /// on, unchanged, and EF links them; which ones isn't known.
        /// </summary>
        private void LoadNavigation((IOperation entry, EfModel.Entity of) load, SyntaxNode at)
        {
            var (ec, eo, _) = EntryParts(load.entry, null, spec: false);
            var (c, o) = (RefOnce(ec), RefOnce(eo));
            UsableContext(c, at);
            if (!KernelTypes.Ef.LoadsUntracked)
            {
                TrackerCheck(Ne(State(c, o), I(EfDetached)), "CSV1001", at,
                    $"'{at}' may load a navigation of an entity the context doesn't track, and EF throws: load one it read with tracking, or attach it first");
            }
            var next = new KVar(LinqMap("[Ref]int"));
            var y = new KVar("y$");
            ShapeFact(KQuant.ForAll("y$", "Ref", OrElse(Eq(Sel(next, y), State(c, y)), AndAlso(Isa(y, load.of), AndAlso(Eq(State(c, y), I(EfDetached)), Eq(Sel(next, y), I(Unchanged)))))), at);
            SetStates(c, next);
            NavigationsMayLink(c, new[] { load.of }, at);
            MayThrow();
        }

        /// <summary>
        /// The context may have come to track rows of these types (where <paramref name="when"/>, if given): of the entities
        /// it tracks, the navigations to one of them, and their own, aren't known from here on. EF sets references, and
        /// adds to collections, whose keys match: a reference that held an entity still holds one, and what was in a
        /// collection still is.
        /// </summary>
        private void NavigationsMayLink(KExpr c, IEnumerable<EfModel.Entity> types, SyntaxNode at, KExpr when = null) =>
            NavigationsMayChange(types.ToList(), at, (y, _) => AndAlso(when ?? KLit.True, Ne(State(c, y), I(EfDetached))), _ => when ?? KLit.True, c, linksOnly: true);

        /// <summary>
        /// EF may change the navigations of these entity types, and those that lead to them (types null: any): a reference
        /// of an entity <paramref name="of"/> holds of, and where <paramref name="lists"/>, the collections of those the
        /// context tracks (each given the type the navigation leads to). Only linking what matches (linksOnly), or
        /// taking out too. (c null: tracked by any context, one a call may have reached.)
        /// </summary>
        private void NavigationsMayChange(List<EfModel.Entity> types, SyntaxNode at, System.Func<KExpr, ITypeSymbol, KExpr> of, System.Func<ITypeSymbol, KExpr> lists, KExpr c, bool linksOnly)
        {
            if (_failed == null)
            {
                return;
            }
            bool Related(ITypeSymbol t) => t != null && (types == null || types.Any(e => Inherits(t, e.Type) || Inherits(e.Type, t)));
            IEnumerable<IPropertySymbol> Each(System.Func<EfModel.Entity, IEnumerable<IPropertySymbol>> navigations) =>
                KernelTypes.Ef.Entities.SelectMany(navigations).GroupBy(n => n.OriginalDefinition, SymbolEqualityComparer.Default).Select(g => g.First())
                    .Where(n => Related(n.ContainingType) || Related(EfModel.NavigationTarget(n.Type, out _) ?? n.Type)).OrderBy(n => n.ToDisplayString(), System.StringComparer.Ordinal);
            var y = new KVar("y$");
            foreach (var (nav, field) in Each(x => x.References).SelectMany(n => KeptIn(n).Select(f => (n, f))))
            {
                _p.AddField(field);
                var map = FieldMap(field);
                var other = new KVar(ValueMap(FieldType(field).WithNullableAnnotation(NullableAnnotation.Annotated)));
                if (linksOnly)
                {
                    Emit(KSpecStmt.AssumedFree(Said(y, Implies(Ne(Sel(map, y), Null), Ne(Sel(other, y), Null)), Sel(other, y)), at, argumentAt: at));
                }
                Emit(KRow.Of(map, null, MapLambda("y$", "Ref", Ite(of(y, nav.Type), Sel(other, y), Sel(map, y)))));
            }
            KExpr Tracked(IPropertySymbol nav) => AndAlso(lists(EfModel.NavigationTarget(nav.Type, out _)), c == null ? KLit.True : Ne(State(c, y), I(EfDetached)));
            var collections = Each(x => x.Collections).ToList();
            foreach (var (nav, field) in collections.SelectMany(n => KeptIn(n).Select(f => (n, f))))
            {
                _p.AddField(field);
                var map = FieldMap(field);
                // (one that is null, EF makes; one its class makes, and says is never null, isn't)
                if (FieldType(field).NullableAnnotation != NullableAnnotation.NotAnnotated || !MadeByItsClass(field))
                {
                    var other = new KVar(ValueMap(FieldType(field).WithNullableAnnotation(NullableAnnotation.Annotated)));
                    Emit(KRow.Of(map, null, MapLambda("y$", "Ref", Ite(AndAlso(Tracked(nav), Eq(Sel(map, y), Null)), Sel(other, y), Sel(map, y)))));
                }
            }
            // (by the type of the collections: the navigations whose entities may hold one)
            foreach (var group in collections.SelectMany(n => MayBeMadeAs(n).Select(m => (nav: n, made: m))).GroupBy(x => (ISymbol)x.made, x => x.nav, SymbolEqualityComparer.Default))
            {
                var made = (INamedTypeSymbol)group.Key;
                KExpr Holds(IPropertySymbol nav)
                {
                    var isOne = OrAny(KernelTypes.Ef.Entities.Where(x => x.Collections.Any(n => SymbolEqualityComparer.Default.Equals(n.OriginalDefinition, nav.OriginalDefinition))).Select(x => Isa(y, x)));
                    return IsField(nav) ? AndAll(new[] { Tracked(nav), isOne, Ne(Sel(FieldMap(nav.OriginalDefinition), y), Null) }) : AndAlso(Tracked(nav), isOne);
                }
                var l = new KVar("l$");
                var mayBe = new KVar(LinqMap("[Ref]bool"));
                // (one of an entity the context tracks: there is one that may hold it, asked of them all at once. Which it is
                // of each list would name an entity for every list the solver reads, with its own lists, at each step)
                var any = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
                Emit(KHavoc.Of(any));
                Emit(KSpecStmt.AssumedFree(Implies(new KVar(any), KQuant.Exists("y$", "Ref", OrAny(group.Select(Holds)))), at, argumentAt: at));
                Emit(KSpecStmt.AssumedFree(Said(l, Implies(Sel(mayBe, l), new KVar(any)), Sel(mayBe, l)), at, argumentAt: at));
                // (a list only the method holds is no entity's)
                foreach (var own in ListsOfItsOwn().Select(Local).Union(_opaque ? Enumerable.Empty<string>() : Unreached()))
                {
                    Emit(KSpecStmt.AssumedFree(Not(Sel(mayBe, new KVar(own))), at, argumentAt: at));
                }
                foreach (var copy in _opaque ? Enumerable.Empty<string>() : LoopCopies())
                {
                    Emit(KSpecStmt.AssumedFree(Not(Sel(mayBe, new KVar(copy))), at, argumentAt: at));
                }
                // (nor is what a loop around enumerates, where it can't be of the navigation's type)
                foreach (var (enumerated, _) in EnumeratedAround(at).Where(e => e.types.All(t => !MayBeOne(t, made) && !group.Any(n => MayBeOne(t, n.Type)))))
                {
                    Emit(KSpecStmt.AssumedFree(Not(Sel(mayBe, enumerated)), at, argumentAt: at));
                }
                // (and one of navigations declared of that very type is of it, where the program asks what is)
                if (KernelTypes.Enumerated.IsTested(made) && group.All(n => KeptIn(n) is { Count: > 0 } kept && kept.All(f => SymbolEqualityComparer.Default.Equals(FieldType(f), made))))
                {
                    Emit(KSpecStmt.AssumedFree(Said(l, Implies(Sel(mayBe, l), IsInstance(l, made)), Sel(mayBe, l)), at, argumentAt: at));
                }
                var size = ModelOf("Size", made);
                var sizes = "t$" + _temps++;
                _p.Models[size.Name] = size;
                _p.AddLocal(KLocal.Of(sizes, size.Type));
                Emit(KAssign.Of(sizes, new KVar(size.Name)));
                foreach (var m in ModelsOf(made))
                {
                    _p.Models[m.Name] = m;
                    var changed = new KVar(LinqMap(m.Type));
                    if (m.Name == size.Name)
                    {
                        Emit(KSpecStmt.AssumedFree(Said(l, Le(linksOnly ? Sel(m.Name, l) : KLit.Zero, Sel(changed, l)), Sel(changed, l)), at, argumentAt: at));
                    }
                    else if (linksOnly && IsList(made) && m.Name == ModelOf("Items", made).Name)
                    {
                        // (EF adds at the end)
                        var i = new KVar("i$");
                        Emit(KSpecStmt.AssumedFree(KQuant.ForAll("l$", "Ref", KQuant.ForAll("i$", "int",
                            Implies(AndAlso(Le(KLit.Zero, i), Lt(i, Sel(sizes, l))), Eq(Sel(changed, l, i), Sel(m.Name, l, i))))), at, argumentAt: at));
                    }
                    Emit(KRow.Of(m.Name, null, MapLambda("l$", "Ref", Ite(Sel(mayBe, l), Sel(changed, l), Sel(m.Name, l)))));
                }
            }
        }

        /// <summary>
        /// The fields a navigation is kept in: its own, an auto-property's; or those of its class that may hold what it
        /// leads to, whichever of them EF writes (by name, or as configured). None: a class read without its fields.
        /// </summary>
        private static List<ISymbol> KeptIn(IPropertySymbol nav)
        {
            if (IsField(nav))
            {
                return new List<ISymbol> { nav.OriginalDefinition };
            }
            var fields = new List<ISymbol>();
            var target = EfModel.NavigationTarget(nav.Type, out bool many);
            for (var b = nav.ContainingType; b != null && target != null; b = b.BaseType)
            {
                fields.AddRange(b.GetMembers().OfType<IFieldSymbol>().Where(f => !f.IsStatic && !f.IsImplicitlyDeclared && IsField(f) &&
                    EfModel.NavigationTarget(f.Type, out bool several) is { } to && several == many && (Inherits(to, target) || Inherits(target, to))).Select(f => f.OriginalDefinition));
            }
            return fields;
        }

        /// <summary>The types of collection a navigation's may be, of those modeled: the one it is declared or made as, or where that isn't known, a list or a set.</summary>
        private IEnumerable<INamedTypeSymbol> MayBeMadeAs(IPropertySymbol nav)
        {
            if ((MadeAsList(nav) ?? MadeAsSet(nav)) is INamedTypeSymbol made)
            {
                return new[] { made };
            }
            var kept = KeptIn(nav);
            if (kept.Count > 0 && kept.All(f => IsCollection(FieldType(f))))
            {
                return kept.Select(f => (INamedTypeSymbol)FieldType(f).WithNullableAnnotation(NullableAnnotation.None)).Distinct<INamedTypeSymbol>(SymbolEqualityComparer.Default);
            }
            return EfModel.NavigationTarget(nav.Type, out _) is not INamedTypeSymbol target ? Enumerable.Empty<INamedTypeSymbol>()
                : new[] { "System.Collections.Generic.List`1", "System.Collections.Generic.HashSet`1" }.Select(n => KernelTypes.Compilation.GetTypeByMetadataName(n).Construct(target)).Where(IsCollection);
        }

        /// <summary>Does the declaration of a navigation, or of the field it is kept in, make its collection: = new(), or []?</summary>
        private static bool MadeByItsClass(ISymbol kept) =>
            kept.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() switch
            {
                Microsoft.CodeAnalysis.CSharp.Syntax.PropertyDeclarationSyntax p => p.Initializer?.Value,
                Microsoft.CodeAnalysis.CSharp.Syntax.VariableDeclaratorSyntax v => v.Initializer?.Value,
                _ => null,
            } is Microsoft.CodeAnalysis.CSharp.Syntax.BaseObjectCreationExpressionSyntax or Microsoft.CodeAnalysis.CSharp.Syntax.CollectionExpressionSyntax;

        /// <summary>
        /// EF detects changes, for a save: it links an entity by the foreign key written since, and clears the links to and
        /// of what is deleted.
        /// </summary>
        private void LinksDetected(KExpr c, SyntaxNode at)
        {
            KeysMayFollow(c, at);
            // (an entity put into a collection, or taken out, isn't known to be changed itself)
            if ((LinksChanged & Links.Collections) != 0)
            {
                NavigationsMayChange(null, at, (y, _) => Ne(State(c, y), I(EfDetached)), _ => KLit.True, c, linksOnly: false);
                return;
            }
            var d = new KVar("d$");
            // (asked once, before: it is no question of the entity whose navigation is read)
            var some = new Dictionary<(ITypeSymbol, bool), KExpr>();
            KExpr Some(ITypeSymbol type, bool deleted)
            {
                if (KernelTypes.Ef.EntityOf(type) is not EfModel.Entity e)
                {
                    return KLit.True;
                }
                if (!some.TryGetValue((e.Type, deleted), out var any))
                {
                    var known = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
                    Emit(KHavoc.Of(known));
                    some[(e.Type, deleted)] = any = new KVar(known);
                    var changed = Eq(State(c, d), I(Deleted));
                    Emit(KSpecStmt.AssumedFree(Implies(any, KQuant.Exists("d$", "Ref", AndAlso(deleted ? changed : OrElse(Written(d, c), changed), Isa(d, e)))), at, argumentAt: at));
                }
                return any;
            }
            NavigationsMayChange(null, at,
                (y, to) => AndAlso(Ne(State(c, y), I(EfDetached)), OrElse(OrElse(Written(y, c), Eq(State(c, y), I(Deleted))), Some(to, deleted: true))),
                of => Some(of, deleted: false), c, linksOnly: false);
        }

        /// <summary>EF links this entity by the foreign key it has now (where <paramref name="when"/>), to a row it tracks.</summary>
        private void Relinked(KExpr c, KExpr o, EfModel.Entity e, SyntaxNode at, KExpr when = null)
        {
            when ??= KLit.True;
            // (the entity's own keys, by its references; and by its collections, of what they hold)
            bool collections = (LinksChanged & Links.Collections) != 0 && KernelTypes.Ef.ForeignKeyLinks().Any(l => l.ToDependent != null && Inherits(e.Type, l.ToDependent.ContainingType));
            KeysMayFollow(c, at, collections ? null : y => Eq(y, o));
            if (collections)
            {
                NavigationsMayChange(new List<EfModel.Entity> { e }, at, (y, _) => Ne(State(c, y), I(EfDetached)), _ => KLit.True, c, linksOnly: false);
            }
            var before = e.References.Where(IsField).Select(n =>
            {
                _p.AddField(n.OriginalDefinition);
                return (nav: n, was: RefOnce(Column(n, o)));
            }).ToList();
            // (an entity's links are its own references, and the collections of what they lead to)
            NavigationsMayChange(new List<EfModel.Entity> { e }, at, (y, _) => AndAlso(when, Eq(y, o)), of => KernelTypes.Ef.EntityOf(of) is EfModel.Entity to && (Inherits(e.Type, to.Type) || Inherits(to.Type, e.Type)) ? when : KLit.False, c, linksOnly: false);
            // (each as it was, or cleared, or the row its key names, which the context tracks)
            foreach (var (nav, was) in before)
            {
                if (e.ForeignKeys.TryGetValue(nav, out var fk) && KernelTypes.Ef.EntityOf(nav.Type) is EfModel.Entity p && p.Key.Count == 1 && KeyMatches(fk, p.Key[0]))
                {
                    var now = Column(nav, o);
                    Emit(KSpecStmt.AssumedFree(OrElse(OrElse(Eq(now, was), Eq(now, Null)),
                        AndAlso(AndAlso(Isa(now, p), Ne(State(c, now), I(EfDetached))), ForeignKey(fk, o, p.Key[0], now))), at, argumentAt: at));
                }
            }
        }

        /// <summary>The method's locals of a collection type set once, to a list a query or the method made, which nothing else comes to hold before it returns: enumerated, read by LINQ, a receiver, or returned.</summary>
        private IEnumerable<ILocalSymbol> ListsOfItsOwn()
        {
            var uses = _decl.DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.IdentifierNameSyntax>()
                .Select(x => (x, local: OperationAt(x) is ILocalReferenceOperation r ? r.Local : null)).Where(u => u.local != null && !u.local.IsRef && IsCollection(u.local.Type));
            return uses.GroupBy(u => u.local, SymbolEqualityComparer.Default).Where(g => g.All(u => u.x.Parent switch
            {
                Microsoft.CodeAnalysis.CSharp.Syntax.MemberAccessExpressionSyntax m => m.Expression == u.x &&
                    (m.Parent is not Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax call || KeepsNoList(call)),
                Microsoft.CodeAnalysis.CSharp.Syntax.ElementAccessExpressionSyntax a => a.Expression == u.x,
                Microsoft.CodeAnalysis.CSharp.Syntax.ForEachStatementSyntax f => f.Expression == u.x,
                Microsoft.CodeAnalysis.CSharp.Syntax.ReturnStatementSyntax r => r.FirstAncestorOrSelf<SyntaxNode>(n => n == _decl || n is Microsoft.CodeAnalysis.CSharp.Syntax.AnonymousFunctionExpressionSyntax or Microsoft.CodeAnalysis.CSharp.Syntax.LocalFunctionStatementSyntax) == _decl,
                _ => false,
            }) && (QueryList(OperationAt(g.First().x)) || DeclaredNew((ILocalSymbol)g.Key))).Select(g => (ILocalSymbol)g.Key);
        }

        /// <summary>A call of one of List's own methods, or of a LINQ operator, that hands the list itself to nothing (AsEnumerable, Cast and OfType may give it back).</summary>
        private bool KeepsNoList(Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax call) =>
            OperationAt(call) is IInvocationOperation { TargetMethod: { IsStatic: false, Name: "Add" or "AddRange" or "Insert" or "Remove" or "RemoveAt" or "Clear" or "Contains" or "IndexOf" or "ToArray" } } or
                IInvocationOperation { TargetMethod: { IsStatic: true, ContainingType: { Name: "Enumerable", ContainingNamespace: { Name: "Linq", ContainingNamespace.Name: "System" } }, Name: not ("AsEnumerable" or "Cast" or "OfType") } };

        /// <summary>A local its declaration sets to a new object, and nothing else sets (nor takes by reference).</summary>
        private bool DeclaredNew(ILocalSymbol local) =>
            local.DeclaringSyntaxReferences.Length == 1 &&
            local.DeclaringSyntaxReferences[0].GetSyntax() is Microsoft.CodeAnalysis.CSharp.Syntax.VariableDeclaratorSyntax { Initializer: { } init } &&
            init.Value is Microsoft.CodeAnalysis.CSharp.Syntax.BaseObjectCreationExpressionSyntax;

        /// <summary>
        /// Is the operation an entry's part that only reads: Entry(o) on a context, an entry's Property(...), or the
        /// lambda naming its column (an expression tree EF reads, never runs)?
        /// </summary>
        private static bool EntryReadOnly(IOperation op) => op switch
        {
            IInvocationOperation { TargetMethod.Name: "Entry", Instance: { } c } inv => KernelTypes.Ef != null && KernelTypes.Ef.IsContextType(c.Type) && inv.Arguments.Length == 1,
            IInvocationOperation { TargetMethod.Name: "Property", Instance: { } en } => IsEntryType(en.Type),
            IAnonymousFunctionOperation fn => ColumnLambda(fn),
            _ => false,
        };

        /// <summary>A lambda that names an entry's column or navigation, Property(x => x.P), Reference(x => x.N): an expression tree EF reads.</summary>
        private static bool ColumnLambda(IAnonymousFunctionOperation fn)
        {
            IOperation op = fn;
            while (op.Parent is IConversionOperation or IDelegateCreationOperation or IParenthesizedOperation)
            {
                op = op.Parent;
            }
            return op.Parent is IArgumentOperation { Parent: IInvocationOperation { TargetMethod.Name: "Property" or "Reference", Instance: { } en } } && IsEntryType(en.Type);
        }
    }
}
