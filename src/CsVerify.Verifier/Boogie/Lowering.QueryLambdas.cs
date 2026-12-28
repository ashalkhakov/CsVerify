using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// The lambdas a query's operators take: expression trees, which the database evaluates. What the reader has no term
    /// for in one is an uninterpreted function of the lambda's parameters (a value of its type, the same for the same
    /// row). No code of the program runs in one but what EF runs itself, which is accounted for here: what depends on no
    /// row, evaluated before the query is sent, and what a last Select calls for each row.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>The expression trees read as lambdas (PureLambda).</summary>
        private readonly HashSet<IAnonymousFunctionOperation> _trees = new HashSet<IAnonymousFunctionOperation>();

        /// <summary>Expression trees that are values (a field's, a parameter's, what a method returns), and the delegate type each is of.</summary>
        private readonly Dictionary<IOperation, IMethodSymbol> _treeValues = new Dictionary<IOperation, IMethodSymbol>();

        private static bool IsTree(ITypeSymbol t) =>
            t is INamedTypeSymbol { Name: "Expression", Arity: 1 } n && n.ContainingNamespace?.ToDisplayString() == "System.Linq.Expressions";

        /// <summary>Is a lambda an expression tree (converted to Expression of its delegate type)?</summary>
        private static bool IsTree(IOperation lambda)
        {
            for (var op = lambda; op is IAnonymousFunctionOperation or IFlowAnonymousFunctionOperation or IDelegateCreationOperation or IConversionOperation or IParenthesizedOperation; op = op.Parent)
            {
                if (IsTree(op.Type))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>
        /// An operator's argument that is an expression tree written elsewhere: evaluated, and read as a lambda whose body
        /// is a value of its parameters not known. Null for any other.
        /// </summary>
        private (IOperation body, IParameterSymbol p1, IParameterSymbol p2)? TreeValue(IOperation arg)
        {
            var value = Unconverted(arg);
            if (KernelTypes.Ef == null || !IsTree(value.Type) || value is IAnonymousFunctionOperation or IFlowAnonymousFunctionOperation or IDelegateCreationOperation ||
                ((INamedTypeSymbol)value.Type).TypeArguments[0] is not INamedTypeSymbol { DelegateInvokeMethod: { ReturnsVoid: false } invoke } || !InSubset(invoke.ReturnType))
            {
                return null;
            }
            if (!_treeValues.ContainsKey(value))
            {
                _treeValues[value] = invoke;
                OutsideQuery(() => Expr(value));
            }
            return (value, invoke.Parameters.ElementAtOrDefault(0), invoke.Parameters.ElementAtOrDefault(1));
        }

        /// <summary>What is evaluated before a query is sent: as C# evaluates it, not as the database does.</summary>
        private T OutsideQuery<T>(System.Func<T> read)
        {
            var (reads, inDatabase, known, result, applying, index) = (_tableReads, _inDatabase, _known, _dbResult, _applying, _applyIndex);
            (_tableReads, _inDatabase, _known, _dbResult, _applying, _applyIndex) = (null, 0, null, null, 0, null);
            try
            {
                return read();
            }
            finally
            {
                (_tableReads, _inDatabase, _known, _dbResult, _applying, _applyIndex) = (reads, inDatabase, known, result, applying, index);
            }
        }

        /// <summary>Is an operation in an expression tree being read, in none of the lambdas nested in it?</summary>
        private bool InTree(IOperation e)
        {
            for (var up = e.Parent; up != null; up = up.Parent)
            {
                if (up is IAnonymousFunctionOperation fn)
                {
                    return _trees.Contains(fn) || IsTree((IOperation)fn);
                }
            }
            return false;
        }

        /// <summary>What an expression tree's operation is worth where the reader has no term for it (<paramref name="why"/>).</summary>
        private KExpr TreeTerm(IOperation e, IParameterSymbol result, NotTranslated why)
        {
            var rows = RowsOf(e);
            if (rows.Count == 0)
            {
                try
                {
                    return OutsideQuery(() => Hoisted(Expr(e), e.Type));
                }
                catch (NotTranslated) when (!RunsProgram(e))
                {
                    return ValueOf(e.Type, new List<(KExpr, ITypeSymbol)>());
                }
            }
            RunBefore(e, why);
            return ValueOf(e.Type, rows.Select(r => (Spec(r, result), r.Type)).ToList());
        }

        /// <summary>The parameters of lambdas around an operation that it reads, a reference of each.</summary>
        private static List<IParameterReferenceOperation> RowsOf(IOperation e)
        {
            var own = new HashSet<ISymbol>(e.DescendantsAndSelf().OfType<IAnonymousFunctionOperation>().SelectMany(f => f.Symbol.Parameters), SymbolEqualityComparer.Default);
            return e.DescendantsAndSelf().OfType<IParameterReferenceOperation>()
                .Where(p => p.Parameter.ContainingSymbol is IMethodSymbol { MethodKind: MethodKind.AnonymousFunction } && !own.Contains(p.Parameter))
                .GroupBy(p => p.Parameter, (IEqualityComparer<IParameterSymbol>)SymbolEqualityComparer.Default).Select(g => g.First()).ToList();
        }

        /// <summary>A value of a type, a function of those of the rows it is of, nothing else known of it.</summary>
        private KExpr ValueOf(ITypeSymbol type, List<(KExpr value, ITypeSymbol type)> rows) =>
            rows.Aggregate((KExpr)new KVar(ValueMap(type, rows.Select(r => TypeOf(r.type)).ToArray())), (map, row) => Sel(map, row.value));

        /// <summary>The member of the program's an operation runs; else null.</summary>
        private static IMethodSymbol ProgramMember(IOperation op)
        {
            var m = op switch
            {
                IInvocationOperation c => c.TargetMethod,
                IObjectCreationOperation c => c.Constructor,
                IPropertyReferenceOperation p when !IsField(p.Property) => p.Property.GetMethod,
                IBinaryOperation b => b.OperatorMethod,
                IUnaryOperation u => u.OperatorMethod,
                IConversionOperation v => v.OperatorMethod,
                _ => null,
            };
            m = (m?.ReducedFrom ?? m)?.OriginalDefinition;
            return m != null && !m.ContainingType.IsAnonymousType && (m.DeclaringSyntaxReferences.Length > 0 || m.ContainingType.DeclaringSyntaxReferences.Length > 0) && !SpecSymbols.IsSpecClass(m.ContainingType) ? m : null;
        }

        /// <summary>A column or a navigation of the model's: the database has its value, its getter doesn't run.</summary>
        private static bool OfTheModel(IOperation op) =>
            op is IPropertyReferenceOperation { Property: var p, Instance.Type: { } of } && KernelTypes.Ef?.EntityOf(of) is { } e &&
            (e.Columns.Contains(p) || e.References.Contains(p) || e.Collections.Contains(p));

        private static bool RunsProgram(IOperation e) => e.DescendantsAndSelf().Any(o => ProgramMember(o) != null);

        /// <summary>
        /// Does a member of the program require nothing and write nothing (a constructor: but the object it makes)? Of an
        /// abstract one, each that overrides it.
        /// </summary>
        private bool NeedsAndWritesNothing(IMethodSymbol m)
        {
            if (!(_contractOf?.Invoke(m) is null or { Requires.Count: 0 }))
            {
                return false;
            }
            if (m.IsAbstract)
            {
                return KernelTypes.OverridesOf?.Invoke(m) is { } overriding && overriding.All(o => !o.IsAbstract && NeedsAndWritesNothing(o));
            }
            return KernelTypes.MayWriteHeap?.Invoke(m) == false && KernelTypes.Fields?.WritesOf(m) is (var fields, false) &&
                   fields.All(f => m.MethodKind == MethodKind.Constructor && SymbolEqualityComparer.Default.Equals(f.ContainingType?.OriginalDefinition, m.ContainingType));
        }

        /// <summary>
        /// A computed property of the program's that is no function, read in a lambda of LINQ to Objects' of a plain
        /// value: its getter writes nothing and requires nothing, so it gives some value of each element.
        /// </summary>
        private bool QuietGetter(IPropertyReferenceOperation p) =>
            IsComputed(p.Property) && !IsAuto(p.Property.OriginalDefinition) && !DataTypes.IsDataField(p.Property.OriginalDefinition) && p.Arguments.Length == 0 && p.Property.GetMethod?.OriginalDefinition is { DeclaringSyntaxReferences.Length: > 0 } getter && InSubset(p.Type) &&
            !_isFunction(getter) && !(_contractOf?.Invoke(getter) is { IsPure: true }) && (p.Instance == null || PlainRead(p.Instance)) && NeedsAndWritesNothing(getter);

        /// <summary>An auto-property, a struct's too: a part of the value, which no code computes.</summary>
        private static bool IsAuto(IPropertySymbol p) =>
            p.ContainingType.GetMembers().OfType<IFieldSymbol>().Any(f => SymbolEqualityComparer.Default.Equals(f.AssociatedSymbol, p));

        /// <summary>
        /// The program's code a part of an expression tree runs that isn't read: what is of no row, evaluated here; what
        /// is of a row, only a member that requires nothing and writes nothing (else the part isn't read).
        /// </summary>
        private void RunBefore(IOperation e, NotTranslated why)
        {
            if (!RunsProgram(e))
            {
                return;
            }
            if (e is not (IAnonymousFunctionOperation or IArgumentOperation) && e.Type != null && RowsOf(e).Count == 0)
            {
                OutsideQuery(() => Expr(e));
                return;
            }
            // (a constructor writes the object it makes)
            if (!OfTheModel(e) && ProgramMember(e) is { } m && !NeedsAndWritesNothing(m))
            {
                throw why;
            }
            // (what an initializer sets is no value read)
            foreach (var child in e is ISimpleAssignmentOperation set ? new[] { set.Value } : e.ChildOperations.AsEnumerable())
            {
                RunBefore(child, why);
            }
        }
    }
}
