using System.Linq;
using CsVerify.Verifier;
using Xunit;
using static CsVerify.Tests.EfHarness;

namespace CsVerify.Tests
{
    /// <summary>
    /// What is known of values whose type or making says little: dynamic, a type parameter's entity, IDictionary, a set
    /// kept in a local, a key only a library call gives; and of lookups through SelectMany and joins. Each method is on
    /// a line of its own: those named Bad... claim what doesn't hold and are reported, the others verify.
    /// </summary>
    public class ClaimsTests
    {
        [Fact]
        public void Dynamic_MayWriteAnything_AndGivesNothingKnown() => Claims(@"public sealed class Item { public long Id { get; set; } public int N { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Item> Items => Set<Item>(); }
public sealed class Cell { public int V; public void Bump() { V = V + 1; } }
public static class C
{
    public static void Good(Cell c) { dynamic d = c; d.Bump(); }
    public static int GoodConv(object o) { dynamic d = o; return (int)d; }
    public static void BadUnchanged(Cell c) { Spec.Ensures(c.V == Spec.Old(c.V)); dynamic d = c; d.Bump(); }
    static void Hidden(Cell c) { dynamic d = c; d.Bump(); }
    public static void BadThroughCaller(Cell c) { Spec.Ensures(c.V == Spec.Old(c.V)); Hidden(c); }
    static void Sets(Cell c) { dynamic d = c; d.V = 5; }
    public static void BadSetCaller(Cell c) { Spec.Ensures(c.V == Spec.Old(c.V)); Sets(c); }
    static void SetsCell(int[] a) { dynamic d = a; d[0] = 5; }
    public static void BadArrayCaller(int[] a) { Spec.Requires(a.Length > 0); Spec.Ensures(a[0] == Spec.Old(a[0])); SetsCell(a); }
    public static int BadValue(object o) { Spec.Ensures(Spec.Result<int>() > 0); dynamic d = o; return (int)d; }
    public static void BadFrame(Cell c) { Spec.Modifies(ObjSet.Empty); dynamic d = c; d.Bump(); }
    public static int BadPlus(object o) { Spec.Ensures(Spec.Result<int>() == 2); dynamic d = o; return (int)(d + 1); }
}
");

        [Fact]
        public void AnEntityOfATypeParameter_IsTrackedAsOneOfUnknownType() => Claims(@"public sealed class Item { public long Id { get; set; } public int N { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Item> Items => Set<Item>(); }
public static class T
{
    public static void GoodAdd<E>(Db db, E e) where E : class { Spec.Requires(e != null); db.Set<E>().Add(e); }
    public static void BadKeyKept(Db db, Item e) { Spec.Ensures(e.Id == Spec.Old(e.Id)); GoodAdd(db, e); }
    public static void BadUnsaved<E>(Db db, E e) where E : class { Spec.Requires(e != null); using var tx = db.Database.BeginTransaction(); db.Set<E>().Add(e); tx.Commit(); }
    public static void GoodEntry<E>(Db db, E e) where E : class { Spec.Requires(e != null); db.Entry(e).State = EntityState.Modified; }
    public static E GoodOriginal<E>(Db db, E e) where E : class { Spec.Requires(e != null); return (E)db.Entry(e).OriginalValues.ToObject(); }
    public static void BadSame<E>(Db db, E e) where E : class { Spec.Requires(e != null); var x = (E)db.Entry(e).OriginalValues.ToObject(); Spec.Assert((object)x == (object)e); }
}
");

        [Fact]
        public void ACallOnIDictionary_MayWriteTheDictionaryBehindIt() => Claims(@"public static class D
{
    public static void Put(IDictionary<string, int> d) { d[""a""] = 1; }
    public static void Put2(IDictionary<string, int> d) { d.Add(""a"", 1); }
    public static void BadKept(Dictionary<string, int> d) { Spec.Ensures(d.Count == Spec.Old(d.Count)); IDictionary<string, int> i = d; i.Add(""a"", 1); }
    public static void BadCaller(Dictionary<string, int> d) { Spec.Ensures(d.Count == Spec.Old(d.Count)); Put(d); }
    public static void BadCaller2(Dictionary<string, int> d) { Spec.Ensures(d.Count == Spec.Old(d.Count)); Put2(d); }
    public static void BadFrame(IDictionary<string, int> d) { Spec.Modifies(ObjSet.Empty); d.Clear(); }
}
");

        [Fact]
        public void ASetKeptInALocal_IsItsContexts() => Claims(@"public sealed class Item { public long Id { get; set; } public int N { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o)
{
    public DbSet<Item> Items => Set<Item>();
    public void GoodOwn<E>(E e) where E : class { Spec.Requires(e != null); var s = Set<E>(); s.Add(e); }
}
public static class L
{
    public static void Good(Db db) { var s = db.Items; s.Add(new Item()); db.SaveChanges(); }
    public static void BadUnsaved(Db db) { using var tx = db.Database.BeginTransaction(); var s = db.Items; s.Add(new Item()); tx.Commit(); }
    public static void BadOther(DbContextOptions<Db> o) { using var a = new Db(o); using var b = new Db(o); var db = a; var s = db.Items; db = b; using var tx = a.Database.BeginTransaction(); s.Add(new Item()); tx.Commit(); }
    public static void BadTwice(Db db) { var s = db.Items; s.Add(new Item { Id = 5 }); s.Add(new Item { Id = 5 }); }
}
");

        [Fact]
        public void GroupBy_ByAKeyALibraryCallGives_HasNoMoreGroupsThanRows() => Claims(@"public sealed record Row(DateTime At, decimal Amount);
public static class G
{
    public static IReadOnlyDictionary<DateOnly, decimal> Good(List<Row> rows) => rows.GroupBy(x => DateOnly.FromDateTime(x.At)).ToDictionary(d => d.Key, d => d.Sum(x => x.Amount));
    public static int GoodCount(List<Row> rows) { Spec.Ensures(Spec.Result<int>() <= rows.Count); return rows.GroupBy(x => DateOnly.FromDateTime(x.At)).Count(); }
    public static int BadCount(List<Row> rows) { Spec.Ensures(Spec.Result<int>() == rows.Count); return rows.GroupBy(x => DateOnly.FromDateTime(x.At)).Count(); }
    public static int BadOne(List<Row> rows) { Spec.Ensures(Spec.Result<int>() <= 1); return rows.GroupBy(x => DateOnly.FromDateTime(x.At)).Count(); }
}
public static class K
{
    public static int A(List<Row> rows) => rows.Select(x => DateOnly.FromDateTime(x.At)).Count();
    public static int B(List<Row> rows) => rows.GroupBy(x => x.At).Count();
    public static int C(List<Row> rows) => rows.GroupBy(x => x.Amount).Count();
    public static int D(List<Row> rows) => rows.GroupBy(x => x.Amount.ToString(""x"")).Count();
    public static int E(List<Row> rows) => rows.GroupBy(x => x.At.AddDays(3)).Count();
}
public static class H
{
    public static int BadAll(List<Row> rows) { Spec.Ensures(Spec.Result<int>() == rows.Count); return rows.GroupBy(x => x.At.AddDays(3)).Count(); }
    public static int GoodMost(List<Row> rows) { Spec.Ensures(Spec.Result<int>() <= rows.Count); return rows.GroupBy(x => x.At.AddDays(3)).Count(); }
    public static int BadZero(List<Row> rows) { Spec.Ensures(Spec.Result<int>() == 0); return rows.GroupBy(x => x.At.AddDays(3)).Count(); }
}
");

        [Fact]
        public void ALookupThroughSelectManyOrAJoin_GivesOneRow_WhereItFixesAKey() => Claims(@"public readonly record struct OwnerId(Guid Value);
public sealed class Owner { public long Id { get; set; } public OwnerId Key { get; set; } public List<Change> Changes { get; } = new(); public Purse? Purse { get; set; } }
public sealed class Change { public long Id { get; set; } public Guid Ref { get; set; } public string? Note { get; set; } public Extra? Extra { get; set; } }
public sealed class Extra { public long Id { get; set; } }
public sealed class Purse { public long Id { get; set; } public Guid Ext { get; set; } public int Kind { get; set; } }
public sealed class Fund { public long Id { get; set; } public string Isin { get; set; } = """"; }
public sealed class Holding { public long Id { get; set; } public Purse? Purse { get; set; } public Fund Fund { get; set; } = new(); }
public sealed class Share { public long Id { get; set; } public long PurseId { get; set; } public Purse? Purse { get; set; } public long FundId { get; set; } public Fund? Fund { get; set; } }
public sealed record View(long Id, string? Note);
public sealed class Db(DbContextOptions<Db> o) : DbContext(o)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Owner>().Property(x => x.Key).HasConversion(k => k.Value, v => new OwnerId(v)); b.Entity<Owner>().HasIndex(x => x.Key).IsUnique();
        b.Entity<Owner>().HasMany(x => x.Changes).WithOne().HasForeignKey(""OwnerId"");
        b.Entity<Change>().HasIndex(x => x.Ref).IsUnique(); b.Entity<Fund>().HasIndex(x => x.Isin).IsUnique(); b.Entity<Purse>().HasIndex(x => x.Ext).IsUnique();
        b.Entity<Holding>().HasOne(x => x.Purse).WithMany().HasForeignKey(""PurseId""); b.Entity<Holding>().HasOne(x => x.Fund).WithMany().HasForeignKey(""FundId"");
        b.Entity<Holding>().HasIndex(""PurseId"", ""FundId"").IsUnique();
        b.Entity<Share>().HasIndex(x => new { x.PurseId, x.FundId }).IsUnique();
    }
}
public static class Q1
{
    static View Shown(Change c) { return new View(c.Id, c.Note?.Trim()); }
    static IQueryable<View> Views(IQueryable<Change> q) => q.Select(c => new View(c.Id, c.Note));
    static IQueryable<Change> Some(Db db) => db.Set<Change>().AsNoTracking();
    public static Task<Change?> Nested(Db db, OwnerId id, Guid r) => db.Set<Owner>().AsNoTracking().Where(o => o.Key == id).SelectMany(o => o.Changes).Where(c => c.Ref == r).Include(c => c.Extra).SingleOrDefaultAsync();
    public static Task<Change?> BadNested(Db db, OwnerId id, Guid r) => db.Set<Owner>().AsNoTracking().Where(o => o.Key == id).SelectMany(o => o.Changes).SingleOrDefaultAsync();
    public static async Task<View?> InMemory(Db db, Guid r) { var rows = await Views(db.Set<Change>().AsNoTracking().Where(c => c.Ref == r)).ToListAsync(); return rows.Select(v => new View(v.Id, v.Note?.Trim())).SingleOrDefault(); }
    public static async Task<View?> InMemory2(Db db, Guid r) => (await Some(db).Where(c => c.Ref == r).ToListAsync()).Select(c => Shown(c)).SingleOrDefault();
    public static Task<View?> Helper(Db db, Guid r) => Views(db.Set<Change>().Where(c => c.Ref == r)).SingleOrDefaultAsync();
    public static async Task<long> Joined(Db db, long fund, long purse) => await (from h in db.Set<Holding>().AsNoTracking() join p in db.Set<Purse>() on h.Purse!.Id equals p.Id where h.Fund.Id == fund && p.Id == purse select h.Id).SingleOrDefaultAsync();
    public static async Task<long> JoinedByKeys(Db db, string isin, Guid ext) => await (from h in db.Set<Holding>().AsNoTracking() join p in db.Set<Purse>() on h.Purse!.Id equals p.Id where h.Fund.Isin == isin && p.Ext == ext select h.Id).SingleOrDefaultAsync();
    public static async Task<long> BadJoined(Db db, long fund, long purse) => await (from h in db.Set<Holding>().AsNoTracking() join p in db.Set<Purse>() on h.Purse!.Id equals p.Id where p.Id == purse select h.Id).SingleOrDefaultAsync();
    public static async Task<int> AfterUpdate(Db db, Guid ext) { var q = db.Set<Purse>().Where(p => p.Ext == ext); await q.Where(p => p.Kind == 0).ExecuteUpdateAsync(s => s.SetProperty(p => p.Kind, 5)); return await q.Select(p => p.Kind).SingleOrDefaultAsync(); }
}
public static class Q2
{
    public static Task<Change?> N1(Db db, OwnerId id, Guid r) => db.Set<Owner>().AsNoTracking().Where(o => o.Key == id).SelectMany(o => o.Changes).Where(c => c.Ref == r).SingleOrDefaultAsync();
    public static Task<Change?> N2(Db db, OwnerId id, Guid r) => db.Set<Owner>().AsNoTracking().Where(o => o.Key == id).SelectMany(o => o.Changes).SingleOrDefaultAsync(c => c.Ref == r);
    public static Task<Change?> N3(Db db, OwnerId id, Guid r) => db.Set<Owner>().SelectMany(o => o.Changes).Where(c => c.Ref == r).SingleOrDefaultAsync();
    public static Task<Change?> N4(Db db, OwnerId id, Guid r) => db.Set<Owner>().SelectMany(o => o.Changes).Where(c => c.Id == 5).Include(c => c.Extra).SingleOrDefaultAsync();
    public static async Task<long> ByForeignKey(Db db, long fund, Guid ext) => await (from h in db.Set<Share>().AsNoTracking() join p in db.Set<Purse>() on h.PurseId equals p.Id where h.FundId == fund && p.Ext == ext select h.Id).SingleOrDefaultAsync();
    public static async Task<long> BadForeignKey(Db db, long fund, Guid ext) => await (from h in db.Set<Share>().AsNoTracking() join p in db.Set<Purse>() on h.FundId equals p.Id where h.FundId == fund && p.Ext == ext select h.Id).SingleOrDefaultAsync();
    public static async Task<long> BadOtherColumn(Db db, long fund, int kind) => await (from h in db.Set<Holding>().AsNoTracking() join p in db.Set<Purse>() on h.Id equals p.Id where h.Fund.Id == fund && p.Kind == kind select h.Id).SingleOrDefaultAsync();
    public static async Task<long> BadManyInner(Db db, long fund) => await (from f in db.Set<Fund>().AsNoTracking() join h in db.Set<Holding>() on f.Id equals h.Fund.Id where f.Id == fund select f.Id).SingleOrDefaultAsync();
    public static Task<Owner?> ByOneOfItsRows(Db db, Guid r) => db.Set<Owner>().FirstOrDefaultAsync(o => o.Changes.Any(c => c.Ref == r));
    public static Task<Owner?> BadByAnyOfItsRows(Db db, string note) => db.Set<Owner>().FirstOrDefaultAsync(o => o.Changes.Any(c => c.Note == note));
    public static Task<Owner?> BadByItsOwnValue(Db db) => db.Set<Owner>().FirstOrDefaultAsync(o => o.Changes.Any(c => c.Id == o.Id));
    public static Task<Owner?> BadNoneOfItsRows(Db db, Guid r) => db.Set<Owner>().FirstOrDefaultAsync(o => !o.Changes.Any(c => c.Ref == r));
    public static async Task<long> BadNullable(Db db, long fund, Guid? ext) => await db.Set<Holding>().Where(h => h.Fund.Id == fund && h.Purse!.Ext == ext).Select(h => h.Id).SingleOrDefaultAsync();
}
");

        [Fact]
        public void ASelectorWhoseFrameIsEmpty_KeepsWhatWasThere_ButStaticsAndTheTracker() => Claims(@"public sealed class Item { public long Id { get; set; } public int N { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Item> Items => Set<Item>(); }
public sealed class Made { public int V; public List<int> L = new(); }
public static class S
{
    static int Count;
    static Made Own(int v) { Spec.Modifies(ObjSet.Empty); var m = new Made(); m.V = v; m.L.Add(v); return m; }
    static Made Counts(int v) { Spec.Modifies(ObjSet.Empty); Count = 1; return new Made(); }
    static Made Deeper(int v) { Spec.Modifies(ObjSet.Empty); return Counts(v); }
    static Made Tracks(Db db, int v) { Spec.Modifies(ObjSet.Empty); db.Items.Add(new Item()); return new Made(); }
    public static Made BadWrites(int[] a) { Spec.Modifies(ObjSet.Empty); Spec.Requires(a.Length > 0); a[0] = 1; return new Made(); }
    public static Made? OneAtMost(List<int> a) { Spec.Requires(a.Count <= 1); return a.Select(x => Own(x)).SingleOrDefault(); }
    public static int AsMany(List<int> a, Made m) { Spec.Requires(m.V == 3); Spec.Ensures(Spec.Result<int>() == a.Count && m.V == 3); return a.Select(x => Own(x)).ToList().Count; }
    public static void BadStaticKept(List<int> a) { Count = 0; var l = a.Select(x => Counts(x)).FirstOrDefault(); Spec.Assert(Count == 0); }
    public static void BadStaticKeptDeeper(List<int> a) { Count = 0; var l = a.Select(x => Deeper(x)).FirstOrDefault(); Spec.Assert(Count == 0); }
    public static void BadUnsaved(Db db, List<int> a) { using var tx = db.Database.BeginTransaction(); var l = a.Select(x => Tracks(db, x)).FirstOrDefault(); tx.Commit(); }
    public static void BadValue(List<int> a) { Spec.Requires(a.Count == 1); var m = a.Select(x => Own(x)).Single(); Spec.Assert(m.V == 7); }
}
");

        [Fact]
        public void WhatALibraryRunsOrHolds_IsNotKnownToBeKept() => Claims(@"public sealed class Cell { public int V; public List<int>? L; }
public static class A
{
    static int G;
    public static void BadHash(int x) { var h = new HashCode(); h.Add(x); var a = h.ToHashCode(); h.Add(5); var b = h.ToHashCode(); Spec.Assert(a == b); }
    public static void BadEmpty(Cell c) { var l = c.L ?? []; Spec.Assert(l.Count == 0); }
    public static void BadSame(Cell c) { var l = c.L ?? []; l.Add(1); Spec.Assert(c.L == null || c.L.Count == 0); }
    public static void BadNotNew(Cell c) { Spec.Requires(c.L != null); var l = c.L ?? []; Spec.Assert(l != c.L); }
    public static void BadAny(List<Cell> l, Action<Cell> f) { Spec.Requires(Spec.Total(f)); G = 0; var b = l.Any(c => { f(c); return true; }); Spec.Assert(G == 0); }
    public static void BadCount(List<int> l) { G = 0; var n = l.Count(c => { G = 1; return c > 0; }); Spec.Assert(G == 0); }
    public static void BadAll(List<int> l, IServiceProvider s) { var n = l.All(c => s.GetService(typeof(int)) != null); Spec.Assert(n); }
    public static async Task BadRun(Cell c) { c.V = 0; await Task.Run(() => { c.V = 1; }); Spec.Assert(c.V == 0); }
    public static async Task BadEach(int[] a, Cell c) { c.V = 0; await Parallel.ForEachAsync(a, async (x, t) => { await Task.Yield(); G = 7; }); Spec.Assert(G == 0); }
    public static void BadPairs(Dictionary<int, int> d) { Spec.Requires(d.Count == 2); var s = d.Select(p => p.Value).Sum(); Spec.Assert(s == 2); }
    public static void BadFirst(Dictionary<int, int> d) { Spec.Requires(d.Count == 2); var f = d.First(); Spec.Assert(f.Key == 0); }
    public static void BadPairValue(Dictionary<int, int> d) { Spec.Requires(d.Count == 2); var f = d.First(p => p.Key == 1); Spec.Assert(d[1] != f.Value); }
}
");

        [Fact]
        public void WhatAContextTracks_ByAnyWayItIsChanged_IsUnsaved() => Claims(@"public sealed class Item { public long Id { get; set; } public int N { get; set; } public string? Tag { get; set; } public Box? Box { get; set; } public long? BoxId { get; set; } }
public sealed class Box { public long Id { get; set; } public int W { get; set; } public List<Item> Items { get; set; } = new(); }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Item> Items => Set<Item>(); public DbSet<Box> Boxes => Set<Box>(); }
public sealed class Cell { public int V; public List<int>? L; }
public static class E
{
    public static void BadSetValues(Db db, Item a, Item b) { Spec.Requires(a != b && a.Id == b.Id); a.N = 1; b.N = 2; db.Entry(a).CurrentValues.SetValues(b); Spec.Assert(a.N == 1); }
    public static void BadSetFk(Db db, Item a, Item b) { Spec.Requires(a != b && a.Id == b.Id && a.BoxId == null); db.Entry(a).CurrentValues.SetValues(b); Spec.Assert(a.BoxId == null); }
    public static void BadSetUnsaved(Db db, Item a, Item b) { Spec.Requires(a.Id == b.Id); Spec.Requires(db.Database.CurrentTransaction == null && !db.ChangeTracker.HasChanges()); using var tx = db.Database.BeginTransaction(); db.Entry(a).CurrentValues.SetValues(b); tx.Commit(); }
    public static void BadRemoveRange(Db db) { Spec.Requires(db.Database.CurrentTransaction == null && !db.ChangeTracker.HasChanges()); using var tx = db.Database.BeginTransaction(); var l = db.Items.Where(i => i.N > 1).ToList(); db.RemoveRange(l); tx.Commit(); }
    static void AddsOne(IQueryable<Item> q, Db db) { db.Items.Add(new Item()); }
    public static void BadHelper(Db db) { Spec.Requires(db.Database.CurrentTransaction == null && !db.ChangeTracker.HasChanges()); using var tx = db.Database.BeginTransaction(); AddsOne(db.Items, db); tx.Commit(); }
    public static void BadGeneric(Db db, Item a) { Spec.Requires(db.Database.CurrentTransaction == null && !db.ChangeTracker.HasChanges()); using var tx = db.Database.BeginTransaction(); Put(db, a); tx.Commit(); }
    static void Put<T>(Db db, T a) where T : class { Spec.Requires(a != null); db.Set<T>().Add(a); }
    public static void GoodSaved(Db db) { Spec.Requires(db.Database.CurrentTransaction == null && !db.ChangeTracker.HasChanges()); using var tx = db.Database.BeginTransaction(); db.Items.Add(new Item()); db.SaveChanges(); tx.Commit(); }
    static void Dyn(object o) { dynamic d = o; d.Go(); }
    public static void BadDynamic(Db db) { Spec.Requires(db.Database.CurrentTransaction == null && !db.ChangeTracker.HasChanges()); using var tx = db.Database.BeginTransaction(); Dyn(db); tx.Commit(); }
    public static void BadRemoved(Db db, long id) { var a = db.Items.FirstOrDefault(x => x.Id == id); if (a == null) return; db.Items.RemoveRange(new[] { a }); Spec.Assert(db.Entry(a).State == EntityState.Unchanged); }
    public static void BadPairValue(Dictionary<int, int> d) { Spec.Requires(d.ContainsKey(1)); var f = d.FirstOrDefault(p => p.Key == 1); Spec.Assert(d[1] != f.Value); }
}
");

        [Fact]
        public void ALibrarysDelegateType_IsMadeOfALambdaThatNeedsNothing() => Claims(@"public sealed class Cell { public int V; }
public static class C
{
    public static void Good() { System.Threading.ThreadPool.QueueUserWorkItem(_ => { }); }
    public static void BadBody(int[] a) { System.Threading.ThreadPool.QueueUserWorkItem(_ => { Spec.Assert(a.Length > 3); }); }
    public static void BadParam() { System.Threading.ThreadPool.QueueUserWorkItem(o => { Spec.Assert(o != null); }); }
    public static void BadNeeds() { System.Threading.ThreadPool.QueueUserWorkItem(o => { Spec.Requires(o != null); }); }
    public static void BadInvoked(Cell c) { c.V = 0; System.Threading.ThreadStart f = () => { c.V = 1; }; f(); Spec.Assert(c.V == 0); }
}
");

        private static void Claims(string source)
        {
            var lines = source.Split('\n');
            var result = VerifyEf(source, overflow: false);
            // (the harness's usings are a line before the source)
            var reported = result.Diagnostics.Where(d => d.Id != "CSV1900").Select(d => lines[d.Span.StartLinePosition.Line - 1]).ToHashSet();
            var wrong = lines.Where(l => reported.Contains(l) != l.Contains(" Bad")).Select(l => (reported.Contains(l) ? "reported: " : "not reported: ") + l.Trim()).ToList();
            Assert.True(wrong.Count == 0, string.Join("\n", wrong.Concat(result.Diagnostics.Select(d => $"{d.Span.StartLinePosition.Line}: {d.Id} {d.Message}"))));
        }
    }
}
