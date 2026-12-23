using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Calls of a verified library's members by the headers its spec assembly gives them ([SpecHeader]). What the
    /// library's proof assumes of a caller is the caller's to prove; where the header says that it can't be given, the
    /// body that has the call is refused.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>A call that must prove what its library's spec assembly can't say can't be verified.</summary>
        private void RefuseUnsaid()
        {
            if (_decl == null || _contractOnly && !_isFunction(_m))
            {
                return;
            }
            foreach (var o in Code().SelectMany(c => c.DescendantsAndSelf()))
            {
                foreach (var m in Runs(o))
                {
                    if (m != null && _contractOf?.Invoke(m.OriginalDefinition) is Contract { Header.UnsaidToCallers: { } why })
                    {
                        throw new NotTranslated($"'{o.Syntax}' needs {why}");
                    }
                }
            }
            // (and what it runs without naming it: a base's constructor, a Deconstruct, a Dispose)
            foreach (var m in KernelTypes.CallsOf?.Invoke(_m) ?? Enumerable.Empty<IMethodSymbol>())
            {
                if (_contractOf?.Invoke(m.OriginalDefinition) is Contract { Header.UnsaidToCallers: { } why })
                {
                    throw new NotTranslated($"it needs {why}");
                }
            }
        }

        /// <summary>The members an operation runs, or hands on to be run.</summary>
        private static IEnumerable<IMethodSymbol> Runs(IOperation o) => o switch
        {
            IInvocationOperation i => new[] { i.TargetMethod },
            IObjectCreationOperation n => new[] { n.Constructor },
            IPropertyReferenceOperation p when p.Syntax is ExpressionSyntax at && Verifier.Writes.At(at, p.SemanticModel) =>
                p.Parent is ISimpleAssignmentOperation set && set.Target == p ? new[] { p.Property.SetMethod } : new[] { p.Property.GetMethod, p.Property.SetMethod },
            IPropertyReferenceOperation p => new[] { p.Property.GetMethod },
            IMethodReferenceOperation r => new[] { r.Method },
            IBinaryOperation b => new[] { b.OperatorMethod },
            IUnaryOperation u => new[] { u.OperatorMethod },
            ICompoundAssignmentOperation c => new[] { c.OperatorMethod },
            IIncrementOrDecrementOperation c => new[] { c.OperatorMethod },
            IConversionOperation c => new[] { c.OperatorMethod },
            IEventAssignmentOperation { EventReference: IEventReferenceOperation e } a => new[] { a.Adds ? e.Event.AddMethod : e.Event.RemoveMethod },
            _ => Enumerable.Empty<IMethodSymbol>(),
        };
    }
}
