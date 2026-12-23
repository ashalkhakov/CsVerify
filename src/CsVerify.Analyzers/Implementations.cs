using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Microsoft.CodeAnalysis;

namespace CsVerify.Analyzers
{
    /// <summary>
    /// Which method answers which interface member. That is a fact of the type that declares the interface, not of the
    /// method's own class, which may be a base that doesn't name it (<c>class C : A, I</c>, with I's member in A). So it
    /// is read off every type of a compilation. A default body in the interface is the member itself, and implements nothing.
    /// </summary>
    public static class Implementations
    {
        private static readonly ConditionalWeakTable<Compilation, ILookup<IMethodSymbol, IMethodSymbol>> Known = new ConditionalWeakTable<Compilation, ILookup<IMethodSymbol, IMethodSymbol>>();

        /// <summary>
        /// The interface members a method implements, in its own class or in another type of the compilation (by default
        /// the one that declares the method) that inherits it.
        /// </summary>
        public static IEnumerable<IMethodSymbol> MembersOf(IMethodSymbol m, Compilation within = null)
        {
            var own = (m.ContainingAssembly as ISourceAssemblySymbol)?.Compilation;
            within ??= own;
            var definition = m.OriginalDefinition;
            var here = within == null ? Enumerable.Empty<IMethodSymbol>() : Known.GetValue(within, Read)[definition];
            return within != null && within == own || m.ContainingType == null ? here
                : here.Concat(Of(definition.ContainingType).Where(x => SymbolEqualityComparer.Default.Equals(x.code.OriginalDefinition, definition)).Select(x => x.member))
                    .Distinct<IMethodSymbol>(SymbolEqualityComparer.Default);
        }

        /// <summary>Is <paramref name="m"/> what a call of an interface's member may run?</summary>
        public static bool Implements(IMethodSymbol m, IMethodSymbol member, Compilation within = null) =>
            member.ContainingType?.TypeKind == TypeKind.Interface && MembersOf(m, within).Any(x => SymbolEqualityComparer.Default.Equals(x.OriginalDefinition, member.OriginalDefinition));

        /// <summary>The members of a type's interfaces, each with the code that answers it in that type.</summary>
        public static IEnumerable<(IMethodSymbol member, IMethodSymbol code)> Of(INamedTypeSymbol type) =>
            from member in type.AllInterfaces.SelectMany(i => i.GetMembers().OfType<IMethodSymbol>())
            let code = type.FindImplementationForInterfaceMember(member) as IMethodSymbol
            where code != null && !SymbolEqualityComparer.Default.Equals(code.OriginalDefinition, member.OriginalDefinition)
            select (member, code);

        private static ILookup<IMethodSymbol, IMethodSymbol> Read(Compilation compilation) => Types(compilation.Assembly.GlobalNamespace).SelectMany(Of)
            .GroupBy<(IMethodSymbol member, IMethodSymbol code), IMethodSymbol>(x => x.code.OriginalDefinition, SymbolEqualityComparer.Default)
            .SelectMany(g => g.Select(x => x.member).Distinct<IMethodSymbol>(SymbolEqualityComparer.Default).Select(member => (code: g.Key, member)))
            .ToLookup(x => x.code, x => x.member, (IEqualityComparer<IMethodSymbol>)SymbolEqualityComparer.Default);

        private static IEnumerable<INamedTypeSymbol> Types(INamespaceOrTypeSymbol within) => within.GetMembers().OfType<INamespaceOrTypeSymbol>()
            .SelectMany(m => m is INamedTypeSymbol t ? Types(t).Concat(new[] { t }) : Types(m));
    }
}
