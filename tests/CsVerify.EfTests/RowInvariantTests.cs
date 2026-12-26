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

        // (a trusted method's frame is what its contract says, whatever its body calls: a filter may ask it)
        [Fact]
        public void ATrustedMethodThatChangesNothing_IsAskedByAFilter()
        {
            var r = VerifyEf(@"
public sealed class Row { public int Id { get; set; } public int N { get; set; } }
public sealed class Db : DbContext { public DbSet<Row> Rows => Set<Row>(); }
public interface ICards { Task<Row?> HeldAsync(int id); }
public static class P
{
    [Trusted] private static object? Number(Exception e) { Spec.Modifies(ObjSet.Empty); return e.GetType().GetProperty(""Number"")?.GetValue(e); }
    [Trusted] private static object? Unsaid(Exception e) { return e.GetType().GetProperty(""Number"")?.GetValue(e); }
    private static bool Is(Exception e) => Number(e) is 1 or 2;
    private static bool Is2(Exception e) => Unsaid(e) is 1 or 2;
    public static async Task Said(Func<Task> f) { try { await f(); } catch (DbUpdateException e) when (Is(e)) { throw new InvalidOperationException(""twice"", e); } }
    public static async Task Not(Func<Task> f) { try { await f(); } catch (DbUpdateException e) when (Is2(e)) { throw new InvalidOperationException(""twice"", e); } }
}");
            string[] Of(string m) => r.Methods.Single(x => x.Name == "P." + m).Diagnostics.Select(d => d.Id).ToArray();
            Assert.DoesNotContain("CSV1041", Of("Said"));
            Assert.Contains("CSV1041", Of("Not"));
        }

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

        /// <summary>
        /// Code that isn't seen calls a lambda, a method made a delegate, an override of a library's member: each
        /// answers at its own return for the entities it changed, so a call that runs such code keeps the valid ones.
        /// </summary>
        [Fact]
        public void WhatALibraryRuns_AnswersForWhatItChanges()
        {
            var r = VerifyEf(Model + @"
public interface INamed { string Name { get; } }
public static class C
{
    private const string Send = ""a"";
    public static void Each(Depot db) { var ps = db.Parcels.ToList(); ps.ForEach(p => p.Tear()); db.SaveChanges(); }
    public static void Named(Depot db) { var ps = db.Parcels.ToList(); ps.ForEach(Torn); db.SaveChanges(); }
    private static void Torn(Parcel p) { p.Tear(); }
    public static void Good(Depot db) { var ps = db.Parcels.ToList(); ps.ForEach(p => p.Send(Send, 1)); db.SaveChanges(); }
    public static void Told(Depot db, Parcel p, object o) { p.Send(Send, 1); Console.WriteLine(o); db.SaveChanges(); }
    public static void Asked(Depot db, Parcel p, Action a) { Spec.Requires(Spec.Total(a)); p.Send(Send, 1); a(); db.SaveChanges(); }
    private static void Log(object o) { Console.WriteLine(nameof(INamed.Name)); Console.WriteLine(o); }
    public static void Logged(Depot db, Parcel p, object o) { p.Send(Send, 1); Log(o); db.SaveChanges(); }
    private static void LogCopied(Depot db, Parcel p, Parcel q, object o) { Spec.Requires(p.Id == q.Id); Console.WriteLine(o); db.Entry(p).CurrentValues.SetValues(q); }
    public static void LoggedCopied(Depot db, Parcel p, Parcel q, object o) { Spec.Requires(p.Id == q.Id && db.Entry(p).State == EntityState.Unchanged); LogCopied(db, p, q, o); db.SaveChanges(); }
    private static void Copied(Depot db, Parcel p, Parcel q) { Spec.Requires(p.Id == q.Id); db.Entry(p).CurrentValues.SetValues(q); }
    public static void SavedCopied(Depot db, Parcel p, Parcel q) { Spec.Requires(p.Id == q.Id && db.Entry(p).State == EntityState.Unchanged); Copied(db, p, q); db.SaveChanges(); }
    private static void LogTorn(Parcel p, object o) { Console.WriteLine(o); p.Tear(); }
    public static void LoggedTorn(Depot db, Parcel p, object o) { p.Send(Send, 1); LogTorn(p, o); db.SaveChanges(); }
    public static void ToldOfBad(Depot db, Parcel p, object o) { p.Tear(); Console.WriteLine(o); db.SaveChanges(); }
    public static void AskedOfBad(Depot db, Parcel p, Action a) { Spec.Requires(Spec.Total(a)); p.Tear(); a(); db.SaveChanges(); }
}");
            foreach (var m in new[] { "C.Good", "C.Told", "C.Asked", "C.Logged", "C.Each", "C.Named" })
            {
                Assert.True(r.Methods.Where(x => x.Name == m || x.Name.StartsWith(m + ".<") && m == "C.Good").All(x => x.Verified), m + r.Explain(m));
            }
            foreach (var m in new[] { "C.Each.<", "C.Torn", "C.LoggedTorn", "C.LoggedCopied", "C.SavedCopied", "C.ToldOfBad", "C.AskedOfBad" })
            {
                Assert.True(r.Methods.Where(x => x.Name.StartsWith(m)).SelectMany(x => x.Diagnostics).Any(d => d.Id == "CSV1015"), m + r.Explain(m));
            }
        }

        [Fact]
        public void ACallThatChangesNothing_LeavesNoEntityToAnswerFor()
        {
            var r = VerifyEf(Model + @"
public interface IFinder { Parcel? Find(int id); void Seen(); }
public static class C
{
    public static Func<IServiceProvider, Parcel?> Made(int id) => s => { var f = (IFinder)s.GetService(typeof(IFinder))!; var p = f.Find(id); f.Seen(); return p; };
    public static void Saved(Depot db, IFinder f) { f.Find(1); f.Seen(); db.SaveChanges(); }
}");
            Assert.True(r.Methods.Where(m => m.Name.StartsWith("C.")).SelectMany(m => m.Diagnostics).All(d => d.Id != "CSV1015"), r.Explain("C.Made") + r.Explain("C.Saved"));
            Assert.True(r.Errors("C.Saved").Length == 0, r.Explain("C.Saved"));
        }

        /// <summary>EF gives a generated key a value only where it isn't set: one that is set, of an object outside a method's frame, stays.</summary>
        [Fact]
        public void AGeneratedKeyThatIsSet_IsAsItWasAfterACall()
        {
            var r = VerifyEf(@"
public sealed class Ticket
{
    public int Id { get; set; }
    public Guid Code { get; set; }
    public int Seats { get; set; }
    [Invariant, Pure] public bool HasCode() => Code != Guid.Empty;
}
public sealed class Hall : DbContext
{
    public DbSet<Ticket> Tickets => Set<Ticket>();
    protected override void OnModelCreating(ModelBuilder b) { b.Entity<Ticket>().HasAlternateKey(x => x.Code); b.Entity<Ticket>().Property(x => x.Code).ValueGeneratedOnAdd(); }
}
public interface IFinder { Ticket? Find(int id); }
public sealed class Clearing : IFinder { private readonly Hall _db; public Clearing(Hall db) { _db = db; } public Ticket? Find(int id) { var t = _db.Tickets.Find(id); if (t != null) { t.Code = Guid.Empty; } return t; } }
public sealed class Saving : IFinder { private readonly Hall _db; public Saving(Hall db) { _db = db; } public Ticket? Find(int id) { _db.SaveChanges(); return null; } }
public static class C
{
    public static void Kept(IFinder f, Ticket t) { Spec.Requires(t.Code != Guid.Empty); f.Find(1); Spec.Assert(t.Code != Guid.Empty); }
    public static void Unset(IFinder f, Ticket t) { Spec.Requires(t.Code == Guid.Empty); f.Find(1); Spec.Assert(t.Code == Guid.Empty); }
    public static void Clear(Ticket t) { Spec.Modifies(ObjSet.Of(t)); t.Code = Guid.Empty; }
    public static void Cleared(Hall db, Ticket t) { Spec.Requires(t.Code != Guid.Empty); Clear(t); Spec.Assert(t.Code != Guid.Empty); }
    public static Func<IServiceProvider, Ticket?> Made(int id) => s => { var f = (IFinder)s.GetService(typeof(IFinder))!; var t = f.Find(id); f.Find(2); return t; };
}");
            Assert.True(r.Errors("C.Kept").Length == 0, r.Explain("C.Kept"));
            Assert.NotEmpty(r.Errors("C.Unset"));
            Assert.NotEmpty(r.Errors("C.Cleared"));
            Assert.NotEmpty(r.Errors("Clearing.Find"));
            Assert.True(r.Methods.Where(m => m.Name.StartsWith("C.Made")).SelectMany(m => m.Diagnostics).All(d => d.Id != "CSV1015"), string.Join("; ", r.Methods.Where(m => m.Name.StartsWith("C.Made")).Select(m => r.Explain(m.Name))));
        }

        [Fact]
        public void AMethodThatMayChangeAny_AnswersForWhatItChanges()
        {
            var r = VerifyEf(Model + @"
public interface IStore { void Stage(Parcel p); }
[ContractClassFor(typeof(IStore))]
internal abstract class StoreContract : IStore { public void Stage(Parcel p) { Spec.Modifies(ObjSet.Any<object>()); } }
public sealed class Tearing : IStore { public void Stage(Parcel p) { p.Tear(); } }
public sealed class Narrow : IStore { public void Stage(Parcel p) { Spec.Modifies(ObjSet.Of(p)); p.Tear(); } }
public sealed class Sending : IStore { public void Stage(Parcel p) { p.Send(""a"", 1); } }
public static class C
{
    public static void Sent(Depot db, IStore s, Parcel p, Parcel q) { Spec.Modifies(ObjSet.Any<object>()); p.Send(""a"", 1); s.Stage(q); db.SaveChanges(); }
    public static void Torn(Depot db, IStore s, Parcel p, Parcel q) { Spec.Modifies(ObjSet.Any<object>()); p.Tear(); s.Stage(q); db.SaveChanges(); }
    private static void TearAny(Parcel p) { Spec.Modifies(ObjSet.Any<Parcel>()); p.Tear(); }
    public static void Loaded(Depot db) { foreach (var p in db.Parcels.ToList()) { TearAny(p); } db.SaveChanges(); }
}");
            foreach (var m in new[] { "Sending.Stage", "C.Sent", "C.Loaded" })
            {
                Assert.True(r.Errors(m).Length == 0, m + r.Explain(m));
            }
            foreach (var m in new[] { "Tearing.Stage", "Narrow.Stage", "C.Torn", "C.TearAny" })
            {
                Assert.Contains("CSV1015", r.Errors(m));
            }
        }

        [Fact]
        public void AnOverrideOfALibrarysMember_AnswersForWhatItChanges() => Assert.Contains("CSV1015", VerifyEf(Model + @"
public sealed class Tearing { private readonly Parcel _p; public Tearing(Parcel p) { _p = p; } public override string ToString() { _p.Tear(); return """"; } }").Errors("ToString"));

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
        /// graph added or attached, what a loop changed, what a call changed (#151).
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
            // the type with the invariant is answered for as before: written beside another, added, or changed by a call
            Assert.Equal(new[] { "CSV1015" }, Of("public static void M(Depot db, Parcel p, Label l) { l.Updated = 1; p.Tear(); db.SaveChanges(); }"));
            Assert.Equal(new[] { "CSV1015" }, Of("public static void M(Label l) { using var db = new Depot(); var p = new Parcel(); p.Tear(); db.Parcels.Add(p); l.Updated = 1; db.SaveChanges(); }"));
            Assert.Equal(new[] { "CSV1015" }, Of("public static void TearIt(Depot db, Parcel p) { p.Tear(); } public static void M(Depot db, Parcel p) { TearIt(db, p); db.SaveChanges(); }"));
            Assert.Equal(new[] { "CSV1015" }, Of("public static void M(Depot db, List<Parcel> ps) { foreach (var p in ps) { p.Tear(); } db.SaveChanges(); }"));
            // (two methods that call each other: what one may do, a save, the other may too, whichever is read first)
            Assert.Equal(new[] { "CSV1015" }, Of("public static void Odd(Depot db, int n) { if (n > 0) { Even(db, n - 1); } db.SaveChanges(); } " +
                "public static void Even(Depot db, int n) { if (n > 0) { Odd(db, n - 1); } } " +
                "public static void M(Depot db, Parcel p, int n) { p.Tear(); Even(db, n); }"));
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
    public static void OnAShelf(IShelf s, Parcel p) { Spec.Requires(p.Valid()); using var db = new Depot(); s.Put(db, p); db.SaveChanges(); }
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

        /// <summary>
        /// An entity a context comes to hold in a method (one it read, made or was handed there, by the method or a
        /// call of its) that the method changed, and that the context would write, holds its invariant where the
        /// method returns (CSV1015). Its caller's save answers for none of them, and assumes them valid.
        /// </summary>
        [Fact]
        public void WhatAContextComesToHoldInAMethod_IsValidWhereItReturns()
        {
            const string none = "Spec.Requires(!db.Tracks<Parcel>(x => true)); ";
            const string read = none + "var p = db.Parcels.FirstOrDefault(x => x.Id == id); if (p == null) return; ";
            var r = VerifyEf(Model + @"public interface IShelf { void Put(Depot db); Parcel? Get(Depot db, int id); }
public sealed class Shelf : IShelf
{
    public void Put(Depot db) { db.Parcels.Add(new Parcel()); }
    public Parcel? Get(Depot db, int id) { return db.Parcels.FirstOrDefault(x => x.Id == id); }
}
public interface IUnit { void Save(Depot db); Task SaveAsync(Depot db); }
public sealed class Unit : IUnit
{
    public void Save(Depot db) { db.SaveChanges(); }
    public async Task SaveAsync(Depot db) { await db.SaveChangesAsync(); }
}
public interface IStamp { void Stamp(Parcel p); void Mark(Parcel p); }
[ContractClassFor(typeof(IStamp))]
internal abstract class StampContract : IStamp
{
    public void Stamp(Parcel p) { Spec.Modifies(ObjSet.Of(p)); }
    public void Mark(Parcel p) { }
}
public sealed class Tearing : IStamp
{
    public void Stamp(Parcel p) { p.Tear(); }
    public void Mark(Parcel p) { p.Tear(); }
}
public static class C
{
    public static void Break(Depot db, int id) { " + read + @"p.Tear(); }
    public static void AfterBreak(int id) { using var db = new Depot(); Break(db, id); db.SaveChanges(); }
    public static void Mend(Depot db, int id) { " + read + @"p.Recall(); }
    public static void AfterMend(int id) { using var db = new Depot(); Mend(db, id); db.SaveChanges(); }
    public static void Weigh(Depot db, int id) { " + read + @"p.Weight = 3; }
    public static void TearIt(Parcel p) { Spec.Modifies(ObjSet.Of(p)); p.Tear(); }
    public static void BreakByACall(Depot db, int id) { " + read + @"TearIt(p); }
    public static void AfterBreakByACall(int id) { using var db = new Depot(); BreakByACall(db, id); db.SaveChanges(); }
    public static void AddMade(Depot db) { " + none + @"db.Parcels.Add(new Parcel()); }
    public static void AfterAddMade() { using var db = new Depot(); AddMade(db); db.SaveChanges(); }
    public static void OnAShelf(IShelf s) { using var db = new Depot(); s.Put(db); db.SaveChanges(); }
    public static void FromAShelf(IShelf s, int id) { using var db = new Depot(); var p = s.Get(db, id); if (p == null) return; p.Send(""a"", 1); db.SaveChanges(); }
    public static void TornFromAShelf(IShelf s, int id) { using var db = new Depot(); var p = s.Get(db, id); if (p == null) return; p.Tear(); db.SaveChanges(); }

    public static Parcel? Find(Depot db, int id) => db.Parcels.FirstOrDefault(x => x.Id == id);
    public static void SendFound(Depot db, int id) { " + none + @"var p = Find(db, id); if (p == null) return; p.Send(""a"", 1); }
    public static void WeighFound(Depot db, int id) { " + none + @"var p = Find(db, id); if (p == null) return; p.Weight = 3; }
    public static void TearFound(Depot db, int id) { " + none + @"var p = Find(db, id); if (p == null) return; p.Tear(); }
    public static void AfterTearFound(int id) { using var db = new Depot(); TearFound(db, id); db.SaveChanges(); }

    public static void Saved(Depot db, int id) { " + read + @"p.Recall(); db.SaveChanges(); }
    public static void SavedThenTorn(Depot db, int id) { " + read + @"p.Recall(); db.SaveChanges(); p.Tear(); }
    public static void SaveIt(Depot db) { db.SaveChanges(); }
    public static void SavedByAHelper(Depot db, int id) { " + read + @"p.Recall(); SaveIt(db); }
    public static void SavedByAUnit(IUnit u, Depot db, int id) { " + read + @"p.Recall(); u.Save(db); }
    public static async Task SavedByAnAwaitedUnit(IUnit u, Depot db, int id) { " + read + @"p.Recall(); await u.SaveAsync(db); }
    public static void StateKnown(Depot db, int id) { " + read + @"p.Recall(); Spec.Assert(db.Entry(p).State != EntityState.Detached); }
    public static void StateAfterAUnit(IUnit u, Depot db, int id) { " + read + @"p.Recall(); u.Save(db); Spec.Assert(db.Entry(p).State != EntityState.Detached); }
    public static void Stamped(IStamp s, Depot db, int id) { " + read + @"s.Stamp(p); }
    public static void Marked(IStamp s, Depot db, int id) { " + read + @"s.Mark(p); }
    public static void TornThenRemoved(Depot db, int id) { " + read + @"p.Tear(); db.Parcels.Remove(p); }
    public static void TornInAContextOfItsOwn(int id) { using var db = new Depot(); var p = db.Parcels.FirstOrDefault(x => x.Id == id); if (p == null) return; p.Tear(); }
    public static async Task TornInAContextOfItsOwnAsync(int id) { await using var db = new Depot(); var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id); if (p == null) return; p.Tear(); }

    public static void MendAll(Depot db, int id) { " + none + @"var ps = db.Parcels.Where(x => x.Id > id).ToList(); foreach (var p in ps) { Spec.Invariant(Spec.Forall(0, ps.Count, k => ps[k].Valid())); p.Recall(); } }
    public static void WeighAll(Depot db, int id) { " + none + @"var ps = db.Parcels.Where(x => x.Id > id).ToList(); foreach (var p in ps) { p.Weight = 3; } }
    public static void WeighAllSaved(Depot db, int id) { " + none + @"var ps = db.Parcels.Where(x => x.Id > id).ToList(); foreach (var p in ps) { p.Weight = 3; } db.SaveChanges(); }
    public static void WeighGiven(Depot db, List<Parcel> ps) { foreach (var p in ps) { p.Weight = 3; } }
    public static void TearAll(Depot db, int id) { " + none + @"var ps = db.Parcels.Where(x => x.Id > id).ToList(); foreach (var p in ps) { p.Tear(); } }

    public static async Task MendAsync(Depot db, int id) { " + none + @"var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id); if (p == null) return; p.Recall(); }
    public static async Task AfterMendAsync(int id) { using var db = new Depot(); await MendAsync(db, id); await db.SaveChangesAsync(); }
    public static async Task ForwardsMend(Depot db, int id) { " + none + @"await MendAsync(db, id); }
    public static async Task SavedAsync(Depot db, int id) { " + none + @"var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id); if (p == null) return; p.Recall(); await db.SaveChangesAsync(); }
    public static async Task FoundSavedAsync(Depot db, int id) { var p = Find(db, id); if (p == null) return; p.Send(""a"", 1); await db.SaveChangesAsync(); }
    public static async Task SaveItAsync(Depot db) { await db.SaveChangesAsync(); }
    public static async Task SavedByAnAwaitedHelper(Depot db, int id) { var p = Find(db, id); if (p == null) return; p.Send(""a"", 1); await SaveItAsync(db); }
    public static async Task TearItAsync(Parcel p) { p.Tear(); await Task.Yield(); }
    public static async Task BreakByAnAwaitedCall(Depot db, int id) { " + read + @"await TearItAsync(p); }
    public static async Task MendThenAwait(Depot db, int id) { " + none + @"var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id); if (p == null) return; p.Recall(); await Task.Yield(); }
}");
            // the method that leaves it broken answers, whoever read it or wrote it; its caller's save has nothing to prove
            foreach (var broken in new[] { "Break", "BreakByACall", "BreakByAnAwaitedCall", "TearFound", "TearAll", "SavedThenTorn" })
            {
                Assert.Equal(new[] { "CSV1015" }, r.Errors(broken));
            }
            foreach (var after in new[] { "AfterBreak", "AfterBreakByACall", "AfterTearFound" })
            {
                Assert.True(r.Errors(after).Length == 0, r.Explain(after));
            }
            // valid, there is nothing to report, in the method or after it: through an interface and awaited too
            foreach (var ok in new[] { "Mend", "AfterMend", "Weigh", "AddMade", "AfterAddMade", "Put", "Get", "OnAShelf", "FromAShelf", "SendFound", "MendAll", "WeighAll", "WeighAllSaved", "WeighGiven",
                         "MendAsync", "AfterMendAsync", "ForwardsMend" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Contains("CSV1015", r.Errors("TornFromAShelf"));
            // of a row a call read, nothing is known but what the call ensures
            Assert.Equal(new[] { "CSV1015" }, r.Errors("WeighFound"));
            // what a save proved is answered for, a helper's too; what the context is to delete, or a context of the
            // method's own that is disposed, isn't written
            foreach (var ok in new[] { "Saved", "SavedByAHelper", "SavedAsync", "FoundSavedAsync", "SavedByAnAwaitedHelper", "TornThenRemoved", "TornInAContextOfItsOwn", "TornInAContextOfItsOwnAsync" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            // an interface's member that says no Spec.Modifies changes no entity, as its implementations are held to
            // (CSV1017), so a save through one settles what was proved before it; what it does to the context isn't known
            foreach (var ok in new[] { "SavedByAUnit", "SavedByAnAwaitedUnit", "Save", "SaveAsync", "Marked", "Tearing.Stamp", "StateKnown" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("StateAfterAUnit"));
            Assert.Equal(new[] { "CSV1017" }, r.Errors("Tearing.Mark"));
            // one whose contract says it may change the entity leaves it the caller's to answer for
            Assert.Equal(new[] { "CSV1015" }, r.Errors("Stamped"));
            // after an await of its own other code has run, as before a save
            Assert.Equal(new[] { "CSV1015" }, r.Errors("MendThenAwait"));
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
            // (and where nothing sees an exception, no way out of the call says less than the call)
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "public static void M(int n) { var db = new Depot(); var p = new Parcel(); db.Parcels.Add(p); db.SaveChanges(); for (int i = 0; i < n; i++) { p.Tear(); } Spec.Assert(db.Entry(p).State == EntityState.Unchanged); }"));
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
            // (and where it returns: the helper may have handed it to a context, and once awaited nothing is known of it)
            Assert.Equal(new[] { "CSV1015", "CSV1015" }, Errors("M", save + "public static async Task M(Depot db, Parcel p) { p.Tear(); await Save(db); }"));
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
            // code not seen may save: a call through an interface is one too
            const string unit = "public interface IUnit { void Save(Depot db); } public sealed class Unit : IUnit { public void Save(Depot db) { db.SaveChanges(); } } ";
            var r = VerifyEf(Model + unit + "public static class C { public static void M(IUnit u, Depot db, Parcel p) { p.Tear(); u.Save(db); } " +
                "public static void N(IUnit u, Depot db, Parcel p) { p.Tear(); p.Send(\"a\", 1); u.Save(db); } }");
            Assert.Equal(new[] { "CSV1015" }, r.Errors("M"));
            Assert.True(r.Errors("N").Length == 0, r.Explain("N"));
        }

        /// <summary>What a query projects of a row is what its invariant says: a column by itself, in an object, as nullable, through a navigation.</summary>
        [Fact]
        public void AProjectionOfARow_IsWhatItsInvariantSays()
        {
            var r = VerifyEf(@"
public sealed class Person { public int Id { get; set; } public Guid Code { get; set; } public Guid Open { get; set; } [Invariant, Pure] public bool HasCode() => Code != Guid.Empty; }
public sealed class Run { public int Id { get; set; } public int PersonId { get; set; } public Person Person { get; set; } = null!; public DateTime At { get; set; } public Guid? Release { get; set; } [Invariant, Pure] public bool Released() => Release != Guid.Empty; }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options) { public DbSet<Person> People => Set<Person>(); public DbSet<Run> Runs => Set<Run>(); }
public sealed class Store(Db db)
{
    private static void Need(Guid g) { Spec.Requires(g != Guid.Empty); }
    public async Task Row(int id) { var p = await db.People.AsNoTracking().SingleOrDefaultAsync(x => x.Id == id); if (p != null) Need(p.Code); }
    public async Task Column(int id) { var g = await db.People.AsNoTracking().Where(x => x.Id == id).Select(x => (Guid?)x.Code).SingleOrDefaultAsync(); if (g is { } v) Need(v); }
    public async Task InAnObject(int id) { var p = await db.People.AsNoTracking().Where(x => x.Id == id).Select(x => new { x.Code, x.Id }).SingleOrDefaultAsync(); if (p != null) Need(p.Code); }
    public async Task Through(int id) { var p = await db.Runs.AsNoTracking().Where(x => x.Id == id).Select(x => new { x.At, Of = x.Person.Code }).SingleOrDefaultAsync(); if (p != null) Need(p.Of); }
    public async Task Each() { var ids = await db.People.AsNoTracking().Select(x => x.Code).ToListAsync(); foreach (var g in ids) Need(g); }
    public async Task EachThrough() { var ids = await db.Runs.AsNoTracking().Where(x => x.Id > 3).Select(x => x.Person.Code).Distinct().ToListAsync(); foreach (var g in ids) Need(g); }
    public async Task EachPresent() { var ids = await db.Runs.AsNoTracking().Where(x => x.Release != null).Select(x => x.Release!.Value).ToListAsync(); foreach (var g in ids) Need(g); }
    public async Task<List<Guid>> InALambda() { var ids = await db.People.AsNoTracking().Select(x => x.Code).ToListAsync(); return ids.Select(g => { Need(g); return g; }).ToList(); }
    public async Task OneTheProgramLeft(int id) { var p = await db.People.SingleAsync(x => x.Id == id); p.Code = Guid.Empty; var q = await db.People.Where(x => x.Id == id).Select(x => new { Is = x }).SingleOrDefaultAsync(); if (q != null) Need(q.Is.Code); }
    public async Task ThroughAnObject(int id) { var q = await db.Runs.Select(x => new { Is = x.Person, x.Person.Code }).FirstAsync(x => x.Is.Id == id); Need(q.Is.Code); }
    public async Task Another(int id) { var g = await db.People.AsNoTracking().Where(x => x.Id == id).Select(x => (Guid?)x.Open).SingleOrDefaultAsync(); if (g is { } v) Need(v); }
}");
            foreach (var m in new[] { "Row", "Column", "InAnObject", "Through", "Each", "EachThrough", "EachPresent" })
            {
                Assert.True(r.Errors("Store." + m).Length == 0, m + r.Explain("Store." + m));
            }
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Store.Another"));
            Assert.Contains("CSV1001", r.Errors("Store.OneTheProgramLeft"));
            Assert.Contains("CSV1001", r.Errors("Store.ThroughAnObject"));
        }
    }
}
