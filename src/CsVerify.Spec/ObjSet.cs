namespace CsVerify
{
    /// <summary>
    /// A ghost set of objects (Dafny's <c>set&lt;object&gt;</c>), for dynamic frames: an object's representation
    /// <c>Ghost&lt;ObjSet&gt; Repr</c>, a method's <see cref="Spec.Modifies"/> and a [Pure] function's
    /// <see cref="Spec.Reads"/>. Only usable inside specifications and ghost code; every member throws at run time.
    /// </summary>
    public readonly struct ObjSet
    {
        public static ObjSet Empty => throw GhostException.Instance;
        public static ObjSet Of(object item) => throw GhostException.Instance;

        /// <summary>
        /// Every object there is now of a class or an interface, those of the types below it too. As a frame,
        /// <c>Spec.Modifies(ObjSet.Any&lt;Order&gt;())</c>: the method may change some orders, it doesn't say which, and
        /// changes nothing else. For one that finds the objects it changes itself, as rows it loads.
        /// Of <c>object</c>, everything: a method that runs code nobody sees (a callback, a logger) may change anything.
        /// </summary>
        public static ObjSet Any<T>() where T : class => throw GhostException.Instance;

        public bool Contains(object item) => throw GhostException.Instance;
        public ObjSet Add(object item) => throw GhostException.Instance;
        public ObjSet Union(ObjSet other) => throw GhostException.Instance;
        public bool IsSubsetOf(ObjSet other) => throw GhostException.Instance;
        public bool IsDisjointFrom(ObjSet other) => throw GhostException.Instance;

        public static bool operator ==(ObjSet left, ObjSet right) => throw GhostException.Instance;
        public static bool operator !=(ObjSet left, ObjSet right) => throw GhostException.Instance;
        public override bool Equals(object obj) => throw GhostException.Instance;
        public override int GetHashCode() => 0;
    }
}
