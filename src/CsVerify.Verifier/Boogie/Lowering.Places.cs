using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Evaluation order (C# 12.4.1: operands left to right, each once). An expression's value is a term, read where the
    /// statement holding it is, so what a later operand may change is kept in a temporary where C# reads it: a variable
    /// another part of its expression writes (Now), any other term once a later operand is a statement of its own
    /// (Operands). A place, what an assignment writes or a call has by reference, is its operands' values (an array and an
    /// index, an object), taken once, in order; it is read and written through them after.
    /// </summary>
    internal sealed partial class Lowering
    {
        // ------------------------------------------------------------------ reads

        /// <summary>
        /// A variable's value where this expression reads it. One that may be another once the term is read, as code that
        /// shares it runs, or another part of the expression writes it, is kept as it is now.
        /// </summary>
        private KExpr Now(string variable, ITypeSymbol type, SyntaxNode at) =>
            _lift.Count == 0 && (_p.Cells.ContainsKey(variable) || WrittenAround(variable, at) && !InSpec(at)) ? Kept(variable, type) : new KVar(variable);

        /// <summary>What each whole expression writes of variables: the names written, and the code that does.</summary>
        private readonly Dictionary<SyntaxNode, List<(SyntaxNode name, SyntaxNode by)>> _writesIn = new Dictionary<SyntaxNode, List<(SyntaxNode, SyntaxNode)>>();

        /// <summary>
        /// Does another part of the expression this read is in write the variable? (Not what the read is an operand of,
        /// x = x + 1, which writes when it has its value.)
        /// </summary>
        private bool WrittenAround(string variable, SyntaxNode at)
        {
            var whole = at;
            for (var n = at; n != null && !(n is StatementSyntax or MemberDeclarationSyntax or VariableDeclaratorSyntax or AnonymousFunctionExpressionSyntax or AccessorDeclarationSyntax); n = n.Parent)
            {
                whole = n;
            }
            if (!_writesIn.TryGetValue(whole, out var writes))
            {
                var model = KernelTypes.Compilation.HoldsTree(whole.SyntaxTree) ? KernelTypes.Compilation.ModelOf(whole.SyntaxTree) : null;
                _writesIn[whole] = writes = model == null ? new List<(SyntaxNode, SyntaxNode)>() :
                    whole.DescendantNodesAndSelf(n => n == whole || !(n is AnonymousFunctionExpressionSyntax)).OfType<ExpressionSyntax>()
                        .Where(n => n is IdentifierNameSyntax || n is ThisExpressionSyntax && _p.StructThis)
                        .Where(n => Writes.At(n, model)).Select(n => (name: (SyntaxNode)n, by: Writer(n))).ToList();
            }
            return writes.Any(w => w.name != at && !(w.by.Contains(at) && w.by != at) && VariableOf(w.name) == variable);
        }

        /// <summary>The assignment that writes what it names here, or the count up or down; else the name itself (given by reference).</summary>
        private static SyntaxNode Writer(SyntaxNode name) =>
            name.Ancestors().TakeWhile(a => a is ExpressionSyntax or ArgumentSyntax).FirstOrDefault(a => a is AssignmentExpressionSyntax asg && asg.Left.Span.Contains(name.Span)) ?? name;

        /// <summary>The variable a name is of: a local's, a parameter's, what a ref local names, or a struct's this, of a member of it.</summary>
        private string VariableOf(SyntaxNode name) => (name is ThisExpressionSyntax ? null : SymbolAt(name).Symbol) switch
        {
            ILocalSymbol l => _refAlias.TryGetValue(l, out var alias) ? alias.Var : Local(l),
            IParameterSymbol p => _assigned.TryGetValue(p, out var v) ? v : Local(p),
            _ => _p.StructThis ? "this" : null,
        };

        // ------------------------------------------------------------------ places

        /// <summary>The operands of places being written or lent, and the value each had where it was evaluated.</summary>
        private readonly Dictionary<IOperation, KExpr> _operandOf = new Dictionary<IOperation, KExpr>();

        /// <summary>What a place is found by: an array and its indices, an object, an indexer's arguments; of a struct's member, what the struct is found by.</summary>
        private IEnumerable<IOperation> PlaceOperands(IOperation place)
        {
            switch (place)
            {
                case IArrayElementReferenceOperation cell:
                    return new[] { cell.ArrayReference }.Concat(cell.Indices);
                // (EF's Entry(o).State: of the tracker, which reads what the entry is of, TrackerAssign)
                case IMemberReferenceOperation { Instance: { } entry } when _failed != null && IsEntryType(entry.Type):
                    return Enumerable.Empty<IOperation>();
                case IPropertyReferenceOperation { Instance: { } span } cell when IsSpan(span.Type):
                    return new[] { span }.Concat(cell.Arguments.Select(a => a.Value));
                case IMemberReferenceOperation { Instance: { } instance } member:
                {
                    var given = (member as IPropertyReferenceOperation)?.Arguments.Select(a => a.Value) ?? Enumerable.Empty<IOperation>();
                    return (instance.Type?.IsValueType == true ? PlaceOperands(instance) : instance is IInstanceReferenceOperation ? Enumerable.Empty<IOperation>() : new[] { instance }).Concat(given);
                }
                case ITupleOperation tuple:
                    return tuple.Elements.SelectMany(PlaceOperands);
                default:
                    return Enumerable.Empty<IOperation>();
            }
        }

        /// <summary>
        /// An assignment: the target's operands, the value, then the write. An operand's term is as it was before the value
        /// was evaluated: kept in a temporary where evaluating the value is statements, as Operands keeps one.
        /// </summary>
        private void AssignTo(IOperation target, Func<KExpr> value) => AssignTo(target, value, v => Assign(target, v));

        private void AssignTo(IOperation target, Func<KExpr> value, Action<KExpr> assign)
        {
            var taken = new List<(IOperation operand, KExpr value, KBlock block, int after)>();
            foreach (var o in PlaceOperands(target).Where(o => InSubset(o.Type) && !_operandOf.ContainsKey(o)).ToList())
            {
                var term = Expr(o);
                _operandOf[o] = term;
                taken.Add((o, term, _block, _block.Stmts.Count));
            }
            try
            {
                var v = value();
                foreach (var (operand, term, block, after) in Enumerable.Reverse(taken))
                {
                    // (one target's operand may be another target, (i, a[i]) = (1, 4))
                    if ((block != _block || block.Stmts.Count != after) && !(term is KLit or KVar) || target is ITupleOperation && term is KVar)
                    {
                        var t = Declare("t$" + _temps++, operand.Type);
                        block.InsertStmt(after, KAssign.Of(t, term));
                        _operandOf[operand] = new KVar(t);
                    }
                }
                assign(v);
            }
            finally
            {
                foreach (var (operand, _, _, _) in taken)
                {
                    _operandOf.Remove(operand);
                }
            }
        }

        /// <summary>A place's operands evaluated here, for good: it is read and written through these values from now on.</summary>
        private List<IOperation> Found(IOperation place)
        {
            var found = PlaceOperands(place).Where(o => InSubset(o.Type) && !_operandOf.ContainsKey(o)).ToList();
            foreach (var o in found)
            {
                _operandOf[o] = Once(Expr(o), o.Type);
            }
            return found;
        }

        // ------------------------------------------------------------------ places lent to a call

        /// <summary>
        /// A place a call has by reference: a ref, out or in argument, or the struct a method is called on. The callee's
        /// parameter is a variable of its own, so the place's value is copied in at the call, and what the callee leaves
        /// copied back. That is what a reference does where the callee reaches the place no other way, which is checked: by
        /// another reference it is given (CSV1020), or in memory (CSV1901).
        /// </summary>
        private sealed class Lent
        {
            public IOperation Place;
            public SyntaxNode At;
            /// <summary>The variable it is, or is in; null of one in memory: an array's cell (its array), an object's field.</summary>
            public string Variable;
            public IOperation Cell;
            public RefAlias Alias;
            public ISymbol Field;
            /// <summary>The fields of structs from there to it.</summary>
            public List<int> Path = new List<int>();
            /// <summary>The variable the callee has: a copy, or the variable itself.</summary>
            public string Given;
            public bool Written;
            public List<IOperation> Operands;

            public bool Copied => Given != Variable;
        }

        /// <summary>The places lent to the call being lowered, by the operation each is given by.</summary>
        private readonly Dictionary<IOperation, Lent> _lending = new Dictionary<IOperation, Lent>();

        /// <summary>The place this names, to lend it; null where it is none (a value; a field, which can't be lent but as a receiver).</summary>
        private Lent LentOf(IOperation given, bool receiver)
        {
            // (one captured before an argument that branches: the place it was captured of)
            var place = Unconverted(given) is IFlowCaptureReferenceOperation fc && _lvalues.TryGetValue(fc.Id, out var kept) ? kept : given;
            var lent = new Lent { Place = place, At = given.Syntax };
            var root = place;
            // (a struct's property gives a copy)
            while (root is IFieldReferenceOperation && StructMember(root) is (IOperation whole, int k))
            {
                lent.Path.Insert(0, k);
                root = whole;
            }
            root = root is IFlowCaptureReferenceOperation rc && _lvalues.TryGetValue(rc.Id, out var keptRoot) && keptRoot is ILocalReferenceOperation or IParameterReferenceOperation or IInstanceReferenceOperation ? keptRoot : root;
            switch (root)
            {
                case ILocalReferenceOperation l when _refAlias.TryGetValue(l.Local, out var alias):
                    lent.Variable = alias.Var;
                    lent.Alias = alias;
                    break;
                case ILocalReferenceOperation { Local.RefKind: RefKind.None } l when InSubset(l.Local.Type):
                    lent.Variable = Declare(l.Local, l.Local.Type);
                    break;
                case IParameterReferenceOperation h when _helperArguments.ContainsKey(h.Parameter.OriginalDefinition) || _compiledParams.Contains(h.Parameter):
                    return null;
                case IParameterReferenceOperation p when InSubset(p.Parameter.Type) && !(IsPrimaryParameter(p.Parameter) && !_p.IsCtor):
                    lent.Variable = _assigned.TryGetValue(p.Parameter, out var v) ? v : Local(p.Parameter);
                    break;
                // (a value made here, an object initializer's: the variable it is kept in)
                case IFlowCaptureReferenceOperation made when receiver && InSubset(made.Type):
                    lent.Variable = Capture(made.Id, made.Type);
                    break;
                case IInstanceReferenceOperation when _p.StructThis:
                    lent.Variable = "this";
                    break;
                case IArrayElementReferenceOperation cell when IsArray(cell.ArrayReference.Type) && cell.Indices.Length == 1 || IsMultiArray(((IArrayElementReferenceOperation)root).ArrayReference.Type):
                    lent.Cell = root;
                    break;
                case IPropertyReferenceOperation { Property.IsIndexer: true, Instance: { } span, Arguments.Length: 1 } when IsSpan(span.Type):
                    lent.Cell = root;
                    break;
                case IFieldReferenceOperation { Field: var f } when receiver && IsField(f.OriginalDefinition):
                    lent.Field = f.OriginalDefinition;
                    break;
                default:
                    return null;
            }
            return lent;
        }

        /// <summary>
        /// Is a struct's method called on a copy of what it is called on, made where that is evaluated: of a readonly place
        /// (C# 12.8.7.1), where the method isn't readonly?
        /// </summary>
        private bool Copied(IOperation instance, IMethodSymbol callee)
        {
            var root = Unconverted(instance) is IFlowCaptureReferenceOperation fc && _lvalues.TryGetValue(fc.Id, out var kept) ? kept : instance;
            for (; root != null; root = root is IFieldReferenceOperation && StructMember(root) is (IOperation whole, int _) ? whole : null)
            {
                bool isReadonly = root switch
                {
                    IFieldReferenceOperation f => f.Field.IsReadOnly && !(_p.IsCtor || _p.StructThis && !_p.StructRefThis),
                    IParameterReferenceOperation p => p.Parameter.RefKind is RefKind.In or RefKind.RefReadOnlyParameter,
                    IPropertyReferenceOperation p => p.Property.RefKind == RefKind.RefReadOnly,
                    ILocalReferenceOperation l => l.Local.IsForEach || l.Local.IsUsing || l.Local.RefKind == RefKind.RefReadOnly,
                    _ => false,
                };
                if (isReadonly)
                {
                    return !callee.IsReadOnly && !callee.ContainingType.IsReadOnly;
                }
            }
            return false;
        }

        /// <summary>Lends a place to the call: where the callee can't have the variable itself, a copy.</summary>
        private Lent Lend(IOperation given, Lent lent, bool written)
        {
            lent.Written = written;
            lent.Given = lent.Variable != null && lent.Path.Count == 0 && !_p.Cells.ContainsKey(lent.Variable) ? lent.Variable : Declare("t$" + _temps++, lent.Place.Type);
            _lending[given] = lent;
            return lent;
        }

        /// <summary>A lent place where the call's operands are evaluated: its own operands are.</summary>
        private KExpr LentHere(Lent lent)
        {
            lent.Operands ??= Found(lent.Place);
            return new KVar(lent.Given);
        }

        /// <summary>
        /// May two places lent to one call be the same, or one a part of the other? What says they aren't; null where they
        /// can't be.
        /// </summary>
        private KExpr Apart(Lent x, Lent y)
        {
            if (x.Path.Zip(y.Path, (a, b) => a == b).Any(same => !same))
            {
                return null;
            }
            if (x.Variable != null || y.Variable != null)
            {
                return x.Variable == y.Variable ? KLit.False : null;
            }
            var (cx, cy) = (CellAt(x), CellAt(y));
            return cx.type == null || cy.type == null || !SymbolEqualityComparer.Default.Equals(((IArrayTypeSymbol)cx.type).ElementType, ((IArrayTypeSymbol)cy.type).ElementType) || cx.at.Length != cy.at.Length ? null
                : cx.at.Zip(cy.at, Ne).Aggregate(OrElse);
        }

        /// <summary>The array's cell a place lent is, or is in: the array's type, the array and its indices; of another place, none.</summary>
        private (ITypeSymbol type, KExpr[] at) CellAt(Lent lent)
        {
            var at = lent.Cell == null ? null : PlaceOperands(lent.Cell).Select(o => _operandOf.TryGetValue(o, out var v) ? v : Expr(o)).ToArray();
            switch (lent.Cell)
            {
                case IArrayElementReferenceOperation cell:
                    return (cell.ArrayReference.Type, at);
                case IPropertyReferenceOperation span:
                    var (array, index) = SpanCell(at[0], at[1], span.Syntax, inSpec: false, out _);
                    return (CellsOf(span.Instance.Type), new[] { array, index });
                default:
                    return lent.Alias?.Array != null ? (lent.Alias.ArrayType, new[] { lent.Alias.Array, lent.Alias.Index }) : (null, null);
            }
        }

        /// <summary>Each two places lent, one of them written, are apart (CSV1020).</summary>
        private void LentApart(List<Lent> lent, IMethodSymbol callee, SyntaxNode at)
        {
            for (int i = 0; i < lent.Count; i++)
            {
                for (int j = i + 1; j < lent.Count; j++)
                {
                    if (!(lent[i].Written || lent[j].Written) || !(Apart(lent[i], lent[j]) is KExpr apart))
                    {
                        continue;
                    }
                    // (a view, or a package of them, given twice: the analyzer's linearity error (CSV0007); its permissions
                    // twice, nothing to go on with)
                    if (lent[j].Place.Type is var type && (IsView(type) || IsMemView(type) || IsPackage(type)))
                    {
                        Emit(KAssume.Of(KLit.False, Why.Path));
                    }
                    else
                    {
                        Emit(KCheck.Of(
                            apart,
                            "CSV1020",
                            at,
                            $"'{lent[i].At}' and '{lent[j].At}' might be the same {(apart is KLit ? "variable" : "array cell")}, passed by reference to two parameters of '{callee.Name}'",
                            notAssumedAfter: apart is KLit));
                    }
                    // (a copy for the second, as Boogie can't give one variable twice)
                    if (lent[i].Given == lent[j].Given)
                    {
                        lent[j].Given = Declare("t$" + _temps++, lent[j].Place.Type);
                    }
                }
            }
        }

        /// <summary>The callee reaches what a place is in no other way: a variable its caller shares with a lambda, an array's cells, a field (CSV1901).</summary>
        private void OnlyLent(Lent lent, IMethodSymbol callee)
        {
            void Unless(string map, bool written, string how) => Emit(new KCheck
            {
                Cond = KLit.False,
                Id = "CSV1901",
                At = lent.At,
                NotAssumedAfter = true,
                UnlessTouches = (callee, map, written),
                Message = $"passing '{lent.At}' by reference to '{callee.Name}', which may also {how}, is not supported",
            });
            if (lent.Variable != null)
            {
                if (_p.Cells.TryGetValue(lent.Variable, out var cell))
                {
                    Unless(CellMap(cell.variable).Name, false, "reach it through a lambda or a local function that captures it");
                }
                return;
            }
            if (lent.Field != null)
            {
                Unless(FieldMap(lent.Field), !lent.Written, "reach the field it is");
            }
            else if (!lent.Written)
            {
                Unless(Elements(CellAt(lent).type), true, "write the array's cell it is");
            }
            else if (KernelTypes.MayTouchArrays == null || KernelTypes.MayTouchArrays(callee.OriginalDefinition))
            {
                Emit(KCheck.Of(
                    KLit.False,
                    "CSV1901",
                    lent.At,
                    notAssumedAfter: true,
                    message: $"passing the array cell '{lent.At}' by reference to '{callee.Name}', which may touch arrays itself, is not supported: the cell and the parameter would disagree (copy the element into a local)"));
            }
        }

        /// <summary>The copies made, once the call's operands are evaluated.</summary>
        private void CopyIn(List<Lent> lent)
        {
            foreach (var l in lent.Where(l => l.Copied))
            {
                Emit(KAssign.Of(l.Given, Expr(l.Place)));
            }
        }

        /// <summary>What the callee left in each place it may write; the call done, its places are lent no more.</summary>
        private void CopyBack(List<Lent> lent)
        {
            foreach (var l in lent.Where(l => l.Written && l.Copied))
            {
                if (l.Variable != null && l.Path.Count == 0)
                {
                    Emit(KAssign.Of(l.Variable, new KVar(l.Given)));
                }
                else
                {
                    Assign(l.Place, new KVar(l.Given));
                }
            }
            foreach (var o in lent.SelectMany(l => l.Operands ?? new List<IOperation>()))
            {
                _operandOf.Remove(o);
            }
        }
    }
}
