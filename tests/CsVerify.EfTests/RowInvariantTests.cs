using System.Linq;
using Xunit;
using static CsVerify.Tests.EfHarness;

namespace CsVerify.Tests
{
    /// <summary>
    /// An entity's [Invariant]: the database is trusted code, so a row a query reads holds it, and every entity a save
    /// writes is proved to (CSV1015).
    /// </summary>
    public class RowInvariantTests
    {
        private const string Model = @"using CsVerify.Ef;
public sealed class Parcel
{
    public int Id { get; set; }
    public string? SentBy { get; private set; }
    public int SentAt { get; private set; }
    public int Weight { get; set; }

    [Invariant, Pure] public bool Valid() => (SentBy == null) == (SentAt == 0);

    public void Send(string by, int at) { Spec.Requires(at != 0); Spec.Modifies(ObjSet.Of(this)); Spec.Ensures(Valid()); SentBy = by; SentAt = at; }
    public void Recall() { Spec.Requires(Valid()); Spec.Modifies(ObjSet.Of(this)); Spec.Ensures(Valid()); SentBy = null; SentAt = 0; }
    public void Tear() { Spec.Modifies(ObjSet.Of(this)); SentBy = null; SentAt = 5; }
    public void Unframed() { Spec.Requires(Valid()); Spec.Ensures(Valid()); SentBy = null; SentAt = 0; }
}
public sealed class Depot : DbContext
{
    public DbSet<Parcel> Parcels => Set<Parcel>();
}
";

        private static string[] Errors(string method, string body) => VerifyEf(Model + "public static class C { " + body + " }").Errors(method);

        [Fact]
        public void ARowAQueryReads_HoldsItsInvariant()
        {
            // read without tracking: the database's row
            Assert.Empty(Errors("M", "public static void M(Depot db, int id) { var p = db.Parcels.AsNoTracking().FirstOrDefault(x => x.Id == id); if (p == null) return; p.Recall(); }"));
            // tracked by a context that tracked nothing: the same
            Assert.Empty(Errors("M", "public static void M(int id) { using var db = new Depot(); var p = db.Parcels.FirstOrDefault(x => x.Id == id); if (p == null) return; p.Recall(); }"));
            Assert.Empty(Errors("M", "public static void M(int id) { using var db = new Depot(); var p = db.Parcels.Find(id); if (p != null) p.Recall(); }"));
            // tracked by a context that may have tracked it: the instance as the program left it
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "public static void M(Depot db, int id) { var p = db.Parcels.FirstOrDefault(x => x.Id == id); if (p == null) return; p.Recall(); }"));
        }

        [Fact]
        public void WhatAnIncludeLoads_HoldsItsInvariantToo()
        {
            const string model = @"
public sealed class Rack
{
    public int Id { get; set; }
    public List<Jar> Jars { get; set; } = new List<Jar>();
}
public sealed class Jar
{
    public int Id { get; set; }
    public int RackId { get; set; }
    public Rack? Rack { get; set; }
    public int Full { get; private set; }
    public int Of { get; private set; }
    [Invariant, Pure] public bool Valid() => 0 <= Full && Full <= Of;
    public void Empty() { Spec.Requires(Valid()); Spec.Modifies(ObjSet.Of(this)); Spec.Ensures(Valid()); Full = 0; }
}
public sealed class Pantry : DbContext
{
    public DbSet<Rack> Racks => Set<Rack>();
    public DbSet<Jar> Jars => Set<Jar>();
}
";
            string[] Of(string body) => VerifyEf(model + "public static class C { " + body + " }").Errors("M");
            // a list a query without tracking loads, and one a tracked query of a new context does
            Assert.Empty(Of("public static void M(Pantry db, int id) { var r = db.Racks.AsNoTracking().Include(x => x.Jars).FirstOrDefault(x => x.Id == id); if (r == null || r.Jars.Count == 0) return; r.Jars[0].Empty(); }"));
            Assert.Empty(Of("public static void M(int id) { using var db = new Pantry(); var r = db.Racks.Include(x => x.Jars).FirstOrDefault(x => x.Id == id); if (r == null || r.Jars.Count == 0) return; r.Jars[0].Empty(); db.SaveChanges(); }"));
            // a reference
            Assert.Empty(Of("public static void M(Pantry db, int id) { var j = db.Jars.AsNoTracking().Include(x => x.Rack).FirstOrDefault(x => x.Id == id); if (j == null) return; j.Empty(); }"));
        }

        [Fact]
        public void AnEntityOfAReferencedProject_TheSame()
        {
            // (the entity and its invariant in a domain project that has no context; the context and the saves here)
            var r = VerifyEfWithProjects(@"using Stock;
public sealed class Yard : DbContext { public DbSet<Crate> Crates => Set<Crate>(); }
public static class C
{
    public static void Emptied(int id) { using var db = new Yard(); var c = db.Crates.FirstOrDefault(x => x.Id == id); if (c == null) return; c.Empty(); db.SaveChanges(); }
    public static void Overfilled(int id) { using var db = new Yard(); var c = db.Crates.FirstOrDefault(x => x.Id == id); if (c == null) return; c.Full = 9; c.Of = 1; db.SaveChanges(); }
    public static void OfAny(Yard db, int id) { var c = db.Crates.FirstOrDefault(x => x.Id == id); if (c == null) return; c.Empty(); db.SaveChanges(); }
}",
                new Project("Stock", @"using CsVerify;
namespace Stock
{
    public sealed class Crate
    {
        public int Id { get; set; }
        public int Full { get; set; }
        public int Of { get; set; }
        [Invariant, Pure] public bool Valid() => 0 <= Full && Full <= Of;
        public void Empty() { Spec.Requires(Valid()); Spec.Modifies(ObjSet.Of(this)); Spec.Ensures(Valid()); Full = 0; }
    }
}", new string[0], Ef: false, Spec: true));
            Assert.True(r.Errors("Emptied").Length == 0, r.Explain("Emptied"));
            Assert.Equal(new[] { "CSV1015" }, r.Errors("Overfilled"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("OfAny"));
        }

        [Fact]
        public void WhatASaveWrites_IsProvedValid()
        {
            Assert.Empty(Errors("M", "public static void M(int id) { using var db = new Depot(); var p = db.Parcels.FirstOrDefault(x => x.Id == id); if (p == null) return; p.Recall(); db.SaveChanges(); }"));
            Assert.Equal(new[] { "CSV1015" }, Errors("M", "public static void M(int id) { using var db = new Depot(); var p = db.Parcels.FirstOrDefault(x => x.Id == id); if (p == null) return; p.Tear(); db.SaveChanges(); }"));
            // an added one
            Assert.Empty(Errors("M", "public static void M() { using var db = new Depot(); var p = new Parcel(); db.Parcels.Add(p); db.SaveChanges(); }"));
            Assert.Equal(new[] { "CSV1015" }, Errors("M", "public static void M() { using var db = new Depot(); var p = new Parcel(); p.Tear(); db.Parcels.Add(p); db.SaveChanges(); }"));
            // broken and mended before the save
            Assert.Empty(Errors("M", "public static void M(int id) { using var db = new Depot(); var p = db.Parcels.FirstOrDefault(x => x.Id == id); if (p == null) return; p.Tear(); p.Send(\"a\", 1); db.SaveChanges(); }"));
        }

        private static readonly string Mixed = Model.Replace("public sealed class Depot : DbContext", @"public sealed class Label
{
    public int Id { get; set; }
    public int Updated { get; set; }
    public int CrateId { get; set; }
    public Crate? Crate { get; set; }
}
public sealed class Crate
{
    public int Id { get; set; }
    public List<Label> Labels { get; set; } = new List<Label>();
}
public sealed class Depot : DbContext").Replace("public DbSet<Parcel> Parcels => Set<Parcel>();", "public DbSet<Parcel> Parcels => Set<Parcel>(); public DbSet<Label> Labels => Set<Label>(); public DbSet<Crate> Crates => Set<Crate>();");

        /// <summary>
        /// A save answers for the entities of a type that has an invariant. The method's record holds each object as
        /// an entity of a type its change could be of, so one of another type is none of them: a column written, a
        /// graph added or attached, what a loop changed, what a call that reads or adds made (#151).
        /// </summary>
        [Fact]
        public void ASaveOfAnotherType_HasNothingToProveOfThisOne()
        {
            string[] Of(string body) => VerifyEf(Mixed + "public static class C { " + body + " }").Errors("M");
            // a column of another entity
            Assert.Empty(Of("public static void M(Depot db, Label l) { l.Updated = 1; db.SaveChanges(); }"));
            Assert.Empty(Of("public static async Task M(Depot db, Label l) { l.Updated = 1; await db.SaveChangesAsync(); }"));
            // a graph: what its navigations may hold
            Assert.Empty(Of("public static void M(Crate c) { using var db = new Depot(); db.Crates.Add(c); db.SaveChanges(); }"));
            Assert.Empty(Of("public static void M(Depot db, Crate c) { Spec.Requires(!db.Tracks<Crate>(x => true)); db.Add(c); db.SaveChanges(); }"));
            Assert.Empty(Of("public static void M(Label l) { using var db = new Depot(); db.Labels.Add(l); db.SaveChanges(); }"));
            Assert.Empty(Of("public static void M(Crate c) { using var db = new Depot(); db.Crates.Attach(c); db.SaveChanges(); }"));
            Assert.Empty(Of("public static void M(List<Label> ls) { Spec.Requires(Spec.Forall(0, ls.Count, i => ls[i] != null && ls[i].Id == 0)); using var db = new Depot(); db.Labels.AddRange(ls); db.SaveChanges(); }"));
            // a loop over what an Include loaded, with no invariant of the other type
            Assert.Empty(Of("public static void M(Depot db, int id) { var c = db.Crates.Include(x => x.Labels).FirstOrDefault(x => x.Id == id); if (c == null) return; foreach (var l in c.Labels) { l.Updated = 1; } db.SaveChanges(); }"));
            // after a call that reads, one that gives a query's task, and one that adds another type
            Assert.Empty(Of("public static Label? Find(Depot db, int id) => db.Labels.FirstOrDefault(x => x.Id == id); public static void M(Depot db, int id) { var l = Find(db, id); if (l == null) return; l.Updated = 1; db.SaveChanges(); }"));
            Assert.Empty(Of("public static Task<Label?> Find(Depot db, int id) => db.Labels.FirstOrDefaultAsync(x => x.Id == id); public static async Task M(Depot db, int id) { var l = await Find(db, id); if (l == null) return; l.Updated = 1; await db.SaveChangesAsync(); }"));
            Assert.Empty(Of("public static void AddIt(Depot db, Label l) { Spec.Requires(!db.Tracks<Label>(x => true) && !db.Tracks<Crate>(x => true)); db.Labels.Add(l); } public static void M(Label l) { using var db = new Depot(); AddIt(db, l); db.SaveChanges(); }"));
            // the type with the invariant is answered for as before: written beside another, added, or made by a call
            Assert.Equal(new[] { "CSV1015" }, Of("public static void M(Depot db, Parcel p, Label l) { l.Updated = 1; p.Tear(); db.SaveChanges(); }"));
            Assert.Equal(new[] { "CSV1015" }, Of("public static void M(Label l) { using var db = new Depot(); var p = new Parcel(); p.Tear(); db.Parcels.Add(p); l.Updated = 1; db.SaveChanges(); }"));
            Assert.Equal(new[] { "CSV1015" }, Of("public static void AddIt(Depot db) { var p = new Parcel(); p.Tear(); db.Parcels.Add(p); } public static void M() { using var db = new Depot(); AddIt(db); db.SaveChanges(); }"));
            Assert.Equal(new[] { "CSV1015" }, Of("public static void M(Depot db, List<Parcel> ps) { foreach (var p in ps) { p.Tear(); } db.SaveChanges(); }"));
            // (two methods that call each other: what one hands over, the other does too, whichever is read first)
            Assert.Equal(new[] { "CSV1015" }, Of("public static void Odd(Depot db, int n) { if (n > 0) { Even(db, n - 1); } var p = new Parcel(); p.Tear(); db.Parcels.Add(p); } " +
                "public static void Even(Depot db, int n) { if (n > 0) { Odd(db, n - 1); } } " +
                "public static void M(int n) { using var db = new Depot(); if (n < 0) { Odd(db, 0); return; } Even(db, n); db.SaveChanges(); }"));
        }

        /// <summary>
        /// An entity a method hands to a context (Add, Attach, Update, an entry's state set) that the context still
        /// tracks holds its invariant where the method returns (CSV1015). Its caller's record has no entity the call
        /// left as it was, so a save after the call answers for none of them: the method that handed it does.
        /// </summary>
        [Fact]
        public void WhatAMethodHandsToAContext_IsValidWhereItReturns()
        {
            const string none = "Spec.Requires(!db.Tracks<Parcel>(x => true)); ";
            var r = VerifyEf(Model + @"public interface IShelf { void Put(Depot db, Parcel p); }
[ContractClassFor(typeof(IShelf))]
internal abstract class ShelfContract : IShelf { public void Put(Depot db, Parcel p) { Spec.Requires(p.Valid() && !db.Tracks<Parcel>(x => true)); } }
public sealed class Shelf : IShelf { public void Put(Depot db, Parcel p) { db.Parcels.Add(p); } }
public static class C
{
    public static void AddAny(Depot db, Parcel p) { " + none + @"db.Parcels.Add(p); }
    public static void SavedAfterIt(Parcel p) { using var db = new Depot(); AddAny(db, p); db.SaveChanges(); }
    public static void AddValid(Depot db, Parcel p) { Spec.Requires(p.Valid()); " + none + @"db.Parcels.Add(p); }
    public static void OfAValidOne(Parcel p) { Spec.Requires(p.Valid()); using var db = new Depot(); AddValid(db, p); db.SaveChanges(); }
    public static void OfAnyOne(Parcel p) { using var db = new Depot(); AddValid(db, p); db.SaveChanges(); }
    public static void OnAShelf(IShelf s, Depot db, Parcel p) { Spec.Requires(p.Valid()); " + none + @"s.Put(db, p); }
    public static void OnAShelfOfAny(IShelf s, Depot db, Parcel p) { " + none + @"s.Put(db, p); }

    public static void AttachAny(Depot db, Parcel p) { Spec.Requires(p.Id != 0); " + none + @"db.Parcels.Attach(p); }
    public static void UpdateAny(Depot db, Parcel p) { " + none + @"db.Parcels.Update(p); }
    public static void MarkAny(Depot db, Parcel p) { " + none + @"db.Entry(p).State = EntityState.Modified; }
    public static void MarkValid(Depot db, Parcel p) { Spec.Requires(p.Valid()); " + none + @"db.Entry(p).State = EntityState.Modified; }
    public static void AddTorn(Depot db) { " + none + @"var p = new Parcel(); p.Tear(); db.Parcels.Add(p); }
    public static void AddMade(Depot db) { " + none + @"db.Parcels.Add(new Parcel()); }
    public static void AddAll(Depot db, List<Parcel> ps) { Spec.Requires(Spec.Forall(0, ps.Count, i => ps[i] != null && ps[i].Id == 0 && ps[i].Valid())); " + none + @"db.Parcels.AddRange(ps); }
    public static void AddAllOfAny(Depot db, List<Parcel> ps) { Spec.Requires(Spec.Forall(0, ps.Count, i => ps[i] != null && ps[i].Id == 0)); " + none + @"db.Parcels.AddRange(ps); }

    public static void MendedFirst(Depot db, Parcel p) { " + none + @"db.Parcels.Add(p); p.Send(""a"", 1); }
    public static void MendedOnOneWay(Depot db, Parcel p, bool b) { " + none + @"db.Parcels.Add(p); if (b) { return; } p.Send(""a"", 1); }
    public static void Saved(Depot db, Parcel p) { Spec.Requires(p.Valid()); " + none + @"db.Parcels.Add(p); db.SaveChanges(); }
    public static async Task SavedAsync(Depot db, Parcel p) { Spec.Requires(p.Valid()); " + none + @"db.Parcels.Add(p); await db.SaveChangesAsync(); }
    public static Task AddedForATask(Depot db, Parcel p) { Spec.Requires(p.Valid()); " + none + @"db.Parcels.Add(p); return Task.CompletedTask; }
    public static async Task AddedAwaited(Depot db, Parcel p) { Spec.Requires(p.Valid()); " + none + @"await db.Parcels.AddAsync(p); }

    public static void Removed(Depot db, Parcel p) { " + none + @"db.Parcels.Add(p); db.Parcels.Remove(p); }
    public static void RemovedOnceRead(Depot db, int id) { var p = db.Parcels.FirstOrDefault(x => x.Id == id); if (p == null) return; db.Parcels.Remove(p); }
    public static void Detached(Depot db, Parcel p) { " + none + @"db.Parcels.Add(p); db.Entry(p).State = EntityState.Detached; }
    public static void OfEachContext(Depot a, Depot b, Parcel p, Parcel q) { Spec.Requires(q.Valid() && !a.Tracks<Parcel>(x => true) && !b.Tracks<Parcel>(x => true)); a.Parcels.Add(p); a.Parcels.Remove(p); b.Parcels.Add(q); }

    public static void MadeInALoop(Depot db, int n) { " + none + @"for (int i = 0; i < n; i++) { db.Parcels.Add(new Parcel()); } }
    public static void TornInALoop(Depot db, int n) { " + none + @"for (int i = 0; i < n; i++) { var p = new Parcel(); p.Tear(); db.Parcels.Add(p); } }
}");
            // the method that hands it over answers, whatever it is handed as; its caller's save has nothing to prove of it
            foreach (var handed in new[] { "AddAny", "AttachAny", "UpdateAny", "MarkAny", "AddTorn", "AddAllOfAny", "TornInALoop" })
            {
                Assert.Equal(new[] { "CSV1015" }, r.Errors(handed));
            }
            Assert.True(r.Errors("SavedAfterIt").Length == 0, r.Explain("SavedAfterIt"));
            // it requires what it can't establish: its callers prove that, an interface's from its contract
            Assert.Equal(new[] { "CSV1001" }, r.Errors("OfAnyOne"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("OnAShelfOfAny"));
            // valid on every way out; after an await other code has run, as before a save
            Assert.Equal(new[] { "CSV1015" }, r.Errors("MendedOnOneWay"));
            Assert.Equal(new[] { "CSV1015" }, r.Errors("AddedAwaited"));
            // what a save of its own wrote is answered for there; what the context no longer tracks, or is to
            // delete, isn't written; a loop keeps what it handed valid
            foreach (var ok in new[] { "AddValid", "OfAValidOne", "Put", "OnAShelf", "MarkValid", "AddMade", "AddAll", "MendedFirst", "Saved", "SavedAsync", "AddedForATask",
                         "Removed", "RemovedOnceRead", "Detached", "OfEachContext", "MadeInALoop" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
        }

        [Fact]
        public void AContextPassedIn_AnswersForWhatThisMethodChanged()
        {
            // what the caller left in it is the caller's
            Assert.Empty(Errors("M", "public static void M(Depot db) { db.SaveChanges(); }"));
            Assert.Empty(Errors("M", "public static void M(Depot db, Parcel p) { Spec.Requires(p.Valid()); p.Recall(); db.SaveChanges(); }"));
            Assert.Equal(new[] { "CSV1015" }, Errors("M", "public static void M(Depot db, Parcel p) { p.Tear(); db.SaveChanges(); }"));
            // a callee without a frame may have changed any of them
            Assert.Equal(new[] { "CSV1015" }, Errors("M", "public static void M(Depot db, Parcel p) { Spec.Requires(p.Valid()); p.Unframed(); db.SaveChanges(); }"));
        }

        /// <summary>
        /// A method that writes an entity's column makes it modified in every context that had it unchanged: its frame
        /// says so of the entities in it, where it used to say that a context outside the frame tracks what it did.
        /// </summary>
        [Fact]
        public void ACallThatWritesAColumn_LeavesTheEntityModified()
        {
            const string twice = "using var tx = db.Database.BeginTransaction(); var p = new Parcel(); db.Parcels.Add(p); db.SaveChanges(); ";
            // with a frame, and without one
            Assert.Equal(new[] { "CSV1015" }, Errors("M", "public static void M() { using var db = new Depot(); " + twice + "p.Tear(); db.SaveChanges(); tx.Commit(); }"));
            Assert.Equal(new[] { "CSV1015" }, Errors("M", "public static void M() { using var db = new Depot(); " + twice + "p.Unframed(); p.Tear(); db.SaveChanges(); tx.Commit(); }"));
            Assert.Empty(Errors("M", "public static void M() { using var db = new Depot(); " + twice + "p.Send(\"a\", 1); db.SaveChanges(); tx.Commit(); }"));
            // in a loop
            Assert.Equal(new[] { "CSV1015" }, Errors("M", "public static void M(int n) { using var db = new Depot(); " + twice + "for (int i = 0; i < n; i++) { p.Tear(); } db.SaveChanges(); tx.Commit(); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "public static void M() { using var db = new Depot(); " + twice + "p.Recall(); Spec.Assert(db.Entry(p).State == EntityState.Unchanged); db.SaveChanges(); tx.Commit(); }"));
            // (a method with a context or a query in its hands is no such method: it may have tracked what it read)
            Assert.Contains("CSV1004", Errors("M", "public static int First(Depot db) { var p = db.Parcels.FirstOrDefault(); return p == null ? 0 : p.Id; } " +
                "public static void M() { using var db = new Depot(); First(db); Spec.Assert(!db.Tracks<Parcel>(x => true)); }"));
            // and no other entity's state changes
            Assert.Empty(Errors("M", "public static void M() { using var db = new Depot(); " + twice + "var q = new Parcel(); q.Tear(); p.Recall(); Spec.Assert(db.Entry(q).State == EntityState.Detached); db.SaveChanges(); tx.Commit(); }"));
        }

        /// <summary>
        /// What is said of the tracker is said where a procedure reads it: a proof that reads none of it (a lemma of
        /// products, which the solver's nonlinear arithmetic decides only undisturbed) has none of it.
        /// </summary>
        [Fact]
        public void ALemmaOfArithmetic_InAProgramWithAContext_IsProvedAsBefore()
        {
            var r = VerifyEf(Model + @"public static class C
{
    [Lemma, Nonlinear, Conditional(Spec.Symbol)]
    public static void DivOfMultiple(long q, long b) { Spec.Requires(b != 0); Spec.Ensures((q * b) / b == q && (q * b) % b == 0); }
    public static void M(int id) { using var db = new Depot(); var p = db.Parcels.FirstOrDefault(x => x.Id == id); if (p == null) return; p.Recall(); db.SaveChanges(); }
}");
            Assert.Empty(r.Errors("DivOfMultiple"));
            Assert.Empty(r.Errors("M"));
        }

        [Fact]
        public void Awaited_TheSame()
        {
            Assert.Empty(Errors("M", "public static async Task M(int id) { using var db = new Depot(); var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id); if (p == null) return; p.Recall(); await db.SaveChangesAsync(); }"));
            Assert.Equal(new[] { "CSV1015" }, Errors("M", "public static async Task M(int id) { using var db = new Depot(); var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id); if (p == null) return; p.Tear(); await db.SaveChangesAsync(); }"));
            // a context passed in: the row may be an instance it tracked, as the program left it
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "public static async Task M(Depot db, int id) { var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id); if (p == null) return; p.Recall(); await db.SaveChangesAsync(); }"));
            // unless its caller says it tracks none: then the row is the database's
            Assert.Empty(Errors("M", "public static async Task M(Depot db, int id) { Spec.Requires(!db.Tracks<Parcel>(x => true)); var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id); if (p == null) return; p.Recall(); await db.SaveChangesAsync(); }"));
            // (that it tracks none that is broken is enough where nothing is awaited: across an await, other code may
            // have changed an instance it tracked)
            Assert.Empty(Errors("M", "public static void M(Depot db, int id) { Spec.Requires(!db.Tracks<Parcel>(x => !x.Valid())); var p = db.Parcels.FirstOrDefault(x => x.Id == id); if (p == null) return; p.Recall(); db.SaveChanges(); }"));
            Assert.Equal(new[] { "CSV1001" }, Errors("M", "public static async Task M(Depot db, int id) { Spec.Requires(!db.Tracks<Parcel>(x => !x.Valid())); var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id); if (p == null) return; p.Recall(); await db.SaveChangesAsync(); }"));
            // a helper that saves, awaited: what this method changed is proved where it is called
            const string save = "public static async Task Save(Depot db) { await db.SaveChangesAsync(); } ";
            Assert.Equal(new[] { "CSV1015" }, Errors("M", save + "public static async Task M(Depot db, Parcel p) { p.Tear(); await Save(db); }"));
            Assert.Empty(Errors("M", save + "public static async Task M(Depot db, Parcel p) { p.Tear(); p.Send(\"a\", 1); await Save(db); }"));
        }

        [Fact]
        public void RowsChangedInALoop_AreSavedUnderItsInvariant()
        {
            const string load = "public static async Task M(int id) { using var db = new Depot(); var ps = await db.Parcels.Where(x => x.Id > id).ToListAsync(); ";
            // every row valid, and nothing the context tracks broken: both kept by a call that changes one row
            Assert.Empty(Errors("M", load + "foreach (var p in ps) { Spec.Invariant(Spec.Forall(0, ps.Count, k => ps[k].Valid())); Spec.Invariant(!db.Tracks<Parcel>(x => !x.Valid())); p.Recall(); } await db.SaveChangesAsync(); }"));
            // without them, what the loop left isn't known
            Assert.Equal(new[] { "CSV1001", "CSV1015" }, Errors("M", load + "foreach (var p in ps) { p.Recall(); } await db.SaveChangesAsync(); }"));
            Assert.Equal(new[] { "CSV1015" }, Errors("M", load + "foreach (var p in ps) { Spec.Invariant(Spec.Forall(0, ps.Count, k => ps[k].Valid())); p.Recall(); } await db.SaveChangesAsync(); }"));
        }

        [Fact]
        public void ABulkUpdate_SetsNoColumnAnInvariantReads()
        {
            Assert.Equal(new[] { "CSV1015" }, Errors("M", "public static void M(Depot db) { db.Parcels.Where(x => x.Id > 3).ExecuteUpdate(s => s.SetProperty(x => x.SentAt, 0)); }"));
            Assert.Empty(Errors("M", "public static void M(Depot db) { db.Parcels.Where(x => x.Id > 3).ExecuteUpdate(s => s.SetProperty(x => x.Weight, 0)); }"));
            Assert.Empty(Errors("M", "public static void M(Depot db) { db.Parcels.Where(x => x.Id > 3).ExecuteDelete(); }"));
        }

        [Fact]
        public void AnEntitysInvariant_IsOfItsOwnColumns()
        {
            const string model = @"
public sealed class Crate
{
    public int Id { get; set; }
    public int Weight { get; set; }
    public int ShelfId { get; set; }
    public Shelf? Shelf { get; set; }
    [Invariant, Pure] public bool Light() => Shelf == null || Weight <= Shelf.Limit;
}
public sealed class Shelf
{
    public int Id { get; set; }
    public int Limit { get; set; }
    public List<Crate> Crates { get; set; } = new List<Crate>();
    [Invariant, Pure] public bool Few() => Crates.Count <= 10;
}
public sealed class Store : DbContext
{
    public DbSet<Crate> Crates => Set<Crate>();
    public DbSet<Shelf> Shelves => Set<Shelf>();
}
";
            var r = VerifyEf(model + "public static class C { public static void M() { } }");
            Assert.Equal(new[] { "CSV1015" }, r.Errors("Light"));
            Assert.Equal(new[] { "CSV1015" }, r.Errors("Few"));
        }

        [Fact]
        public void ACallOfWhatMaySave_IsASave()
        {
            const string save = "public static void Save(Depot db) { db.SaveChanges(); } ";
            Assert.Equal(new[] { "CSV1015" }, Errors("M", save + "public static void M(Depot db, Parcel p) { p.Tear(); Save(db); }"));
            Assert.Empty(Errors("M", save + "public static void M(Depot db, Parcel p) { p.Tear(); p.Send(\"a\", 1); Save(db); }"));
            Assert.Empty(Errors("Save", save));
        }
    }
}
