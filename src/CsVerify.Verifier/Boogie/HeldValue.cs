using System.Collections.Generic;
using System.Collections.Immutable;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.Operations;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// A value Lowering has already, as the receiver of a call it makes (a collection expression's list, whose Add it
    /// calls for each element). Only Lowering reads it; it never goes back to Roslyn.
    /// </summary>
#pragma warning disable RS1009
    internal sealed class HeldValue : IOperation
    {
        public HeldValue(IOperation of, KExpr value)
        {
            _of = of;
            Value = value;
        }

        private readonly IOperation _of;

        public KExpr Value { get; }
        public IOperation Parent => _of.Parent;
        public OperationKind Kind => OperationKind.None;
        public SyntaxNode Syntax => _of.Syntax;
        public ITypeSymbol Type => _of.Type;
        public Optional<object> ConstantValue => default;
#pragma warning disable CS0618
        public IEnumerable<IOperation> Children => new IOperation[0];
#pragma warning restore CS0618
        public IOperation.OperationList ChildOperations => throw new System.NotSupportedException();
        public string Language => _of.Language;
        public bool IsImplicit => true;
        public SemanticModel SemanticModel => _of.SemanticModel;
        public void Accept(OperationVisitor visitor) => visitor.DefaultVisit(this);
        public TResult Accept<TArgument, TResult>(OperationVisitor<TArgument, TResult> visitor, TArgument argument) => visitor.DefaultVisit(this, argument);
    }
#pragma warning restore RS1009
}
