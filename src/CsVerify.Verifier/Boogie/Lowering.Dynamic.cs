using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// C#'s dynamic: an object, whose members are found as the program runs. What an operation on one runs isn't known
    /// here, so it is code that may write anything and may throw; what it gives isn't known either.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>An operation bound as the program runs: a member, a call, an element or an operator of a dynamic, or a conversion from one.</summary>
        internal static bool IsDynamicOperation(IOperation e)
        {
            static bool Dynamic(IOperation x) => x?.Type is IDynamicTypeSymbol;
            return e switch
            {
                IDynamicInvocationOperation or IDynamicMemberReferenceOperation or IDynamicIndexerAccessOperation or IDynamicObjectCreationOperation => true,
                IBinaryOperation b => Dynamic(b.LeftOperand) || Dynamic(b.RightOperand),
                IUnaryOperation u => Dynamic(u.Operand),
                ICompoundAssignmentOperation c => Dynamic(c.Target) || Dynamic(c.Value),
                IIncrementOrDecrementOperation i => Dynamic(i.Target),
                // (to object it is the same reference)
                IConversionOperation c => Dynamic(c.Operand) && c.Type is not (null or IDynamicTypeSymbol or { SpecialType: SpecialType.System_Object }),
                _ => false,
            };
        }

        /// <summary>The value of a dynamic operation: its operands evaluated, in order, then code not known run.</summary>
        private KExpr DynamicValue(IOperation e)
        {
            if (e is ICompoundAssignmentOperation or IIncrementOrDecrementOperation || !InSubset(e.Type))
            {
                throw new NotTranslated("a dynamic operation: " + e.Syntax);
            }
            DynamicOperands(e);
            RunsDynamic(e.Syntax);
            return Unknown(null, e.Type, notNull: false);
        }

        /// <summary>A dynamic member or element set.</summary>
        private void DynamicAssign(IOperation target)
        {
            DynamicOperands(target);
            RunsDynamic(target.Syntax);
        }

        private void DynamicOperands(IOperation e)
        {
            foreach (var child in e.ChildOperations)
            {
                switch (child)
                {
                    // (the member called: only what it is a member of is read)
                    case IDynamicMemberReferenceOperation called when e is IDynamicInvocationOperation:
                        DynamicOperands(called);
                        break;
                    // (a delegate may state what it accepts, which nothing here would check)
                    case { Type: { } type } when InSubset(type) && !IsDelegate(type) && child is not IDelegateCreationOperation:
                        Evaluate(child);
                        break;
                    default:
                        throw new NotTranslated("a dynamic operation on " + child.Syntax);
                }
            }
            if (e is IDynamicInvocationOperation or IDynamicObjectCreationOperation or IDynamicIndexerAccessOperation &&
                e.Syntax.ChildNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.BaseArgumentListSyntax>().Any(l => l.Arguments.Any(a => !a.RefKindKeyword.IsKind(SyntaxKind.None))))
            {
                throw new NotTranslated("a dynamic call with an argument by reference: " + e.Syntax);
            }
        }

        private void RunsDynamic(SyntaxNode at)
        {
            DelegatesHere("a dynamic operation");
            _p.AddWarning(new VerificationDiagnostic("CSV1900", false, $"'{at}' is bound as the program runs: a precondition of what it runs isn't checked", at.GetLocation().GetLineSpan()));
            _p.HavocsAll = true;
            _p.CallsDelegates = true;
            Emit(new KHavocAll { At = at });
            MayThrow();
        }
    }
}
