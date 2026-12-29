using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Object invariants: proved and assumed.</summary>
    internal sealed partial class Checks
    {
        /// <summary>An immutable object (or null) of a class with invariants: they hold, as they did when it was built.</summary>
        private void ObjectInvariant(MExpr o, ITypeSymbol type)
        {
            if (Invariants(ObjectInvariants(type), o) is MExpr inv)
            {
                Assume(OrElse(IsNull(o), inv), Why.Invariant);
            }
        }

        /// <summary>The class's [Invariant]s of o (null if it has none).</summary>
        private MExpr Invariant(ITypeSymbol type, MExpr o) => Invariants(DataTypes.Invariants(type), o);

        private MExpr Invariants(IEnumerable<IMethodSymbol> invariants, MExpr o)
        {
            var parts = new List<MExpr>();
            foreach (var inv in invariants)
            {
                var m = inv.OriginalDefinition;
                if (!_program.IsFunction(m))
                {
                    throw new NotTranslated("the invariant " + m.Name);
                }
                parts.Add(new MFnApp
                {
                    Callee = m,
                    Function = FunctionName(m),
                    Fields = _program.FunctionFields(m),
                    Args = new[] { o },
                });
            }
            return parts.Count == 0 ? null : And(parts);
        }

        private void ProveInvariant(ITypeSymbol type, MExpr o, SyntaxNode at, string when) => Prove(Invariant(type, o), type, at, when);

        /// <summary>What is assumed of every object of the class (ObjectInvariant), proved of one being built.</summary>
        private void ProveObjectInvariant(ITypeSymbol type, MExpr o, SyntaxNode at, string when) => Prove(Invariants(ObjectInvariants(type), o), type, at, when);

        private void Prove(MExpr invariant, ITypeSymbol type, SyntaxNode at, string when)
        {
            if (invariant != null)
            {
                Assert(invariant, At("CSV1015", at, $"invariant of {type.Name} might not hold {when}"));
            }
        }

        /// <summary>
        /// Is a constructor's object built already, so that what is known of every object of its class is so of it: each
        /// non-nullable field set, and (but for what an invariant is made of) its invariants holding.
        /// </summary>
        private MExpr IsBuilt(bool forInvariant)
        {
            var type = _p.Method.ContainingType;
            var fields = InstanceFields(type).Where(ReadNonNull).Select(f =>
            {
                _p.AddField(f);
                return MathTypes.NoNulls(Sel(FieldMap(f), new MVar("this")), FieldType(f));
            });
            return ConjAll(fields.Append(forInvariant ? null : Invariants(ObjectInvariants(type), new MVar("this"))).Where(x => x != null));
        }

        private void AssumeInvariant(ITypeSymbol type, MExpr o)
        {
            if (Invariant(type, o) is MExpr inv)
            {
                Assume(inv, Why.Invariant);
            }
            // (what a view's object refers to was there before it: allocated, so nothing built later is any of it)
            if (KernelTypes.Trees && IsOwnedClass(type))
            {
                foreach (var g in InstanceFields(type).Where(g => IsRef(FieldType(g))))
                {
                    Assume(Allocated(o, Sel(FieldMap(g), o)), Why.Stored);
                }
            }
        }
    }
}
