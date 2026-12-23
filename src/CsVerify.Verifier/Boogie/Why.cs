namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// What an assumption rests on. An assumption is sound only where something proves it, or it is one of the documented
    /// ones (docs/soundness.md, A1 to A12): each names which, so that a new one is made with its proof in mind. The table of
    /// docs/soundness.md has a row for each (AssumptionTests).
    /// </summary>
    internal enum Why
    {
        /// <summary>It defines what the translation has just made or havocked, and some value is as it says.</summary>
        Made,
        /// <summary>The path taken: a branch's condition, or the check that otherwise throws.</summary>
        Path,
        /// <summary>An obligation proved it on every way here.</summary>
        Proved,
        /// <summary>Its object's invariant: proved where the object was built, or its permission given up (CSV1015).</summary>
        Invariant,
        /// <summary>A contract: a callee's, proved of its body and its overrides; or the method's own requires, proved by its callers.</summary>
        Contract,
        /// <summary>What memory holds where it is read: allocated, of its declared type, not null where that says so: checked at each store.</summary>
        Stored,
        /// <summary>What the C# type of a value says that the runtime keeps to: its range, its dynamic type (A6).</summary>
        Typed,
        /// <summary>What C#'s nullable analysis says of an element (A9).</summary>
        Nullable,
        /// <summary>What a library member does (A8).</summary>
        Library,
        /// <summary>Permissions add up to at most one, as views are linear (A3).</summary>
        Linear,
        /// <summary>The program says so (A11).</summary>
        Trusted,
        /// <summary>Nothing wrote it since: what may have is what the method's writes are (Writes.cs).</summary>
        Unchanged,
    }
}
