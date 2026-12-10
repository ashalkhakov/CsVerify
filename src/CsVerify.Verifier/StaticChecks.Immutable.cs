using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;

namespace CsVerify.Verifier
{
    /// <summary>
    /// Immutable classes (KernelTypes.Immutable): a class, or a record that is no data type, whose instance fields (its
    /// own and its source bases') are all readonly, or auto-properties without a setter. An [Invariant] of one, as of a
    /// data type or an [Owned] class, is checked not to depend on what can change behind its back (CSV1015); of any
    /// other class it isn't used (a warning).
    /// </summary>
    internal sealed partial class StaticChecks
    {
        internal static bool IsImmutableClass(ITypeSymbol type) =>
            type is INamedTypeSymbol t && t.TypeKind == TypeKind.Class && !SpecSymbols.IsOwned(t) && Boogie.KernelTypes.Immutable(t);
    }
}
