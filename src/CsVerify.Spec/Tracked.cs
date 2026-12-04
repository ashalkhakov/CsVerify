#nullable enable
using System;

namespace CsVerify.Ef
{
    /// <summary>
    /// What an Entity Framework context tracks, for the contracts of methods a context is passed to. (In this library,
    /// which doesn't reference EF Core, so that a program compiles with it: the context is any object here, and the
    /// verifier takes a DbContext.)
    /// </summary>
    public static class Tracked
    {
        /// <summary>
        /// The context tracks an entity of the type, in any state but detached, that the condition holds of. A context
        /// passed in may track anything, so its caller says what it doesn't:
        /// <c>Spec.Requires(!db.Tracks&lt;Member&gt;(m => m.Code == code))</c>, before an Add of a Member with that value of
        /// an alternate key.
        /// </summary>
        [GhostFunction]
        public static bool Tracks<T>(this object context, Func<T, bool> condition) where T : class => throw GhostException.Instance;
    }
}
