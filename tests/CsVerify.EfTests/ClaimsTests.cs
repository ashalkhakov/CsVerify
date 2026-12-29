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
    public static bool GoodAny(List<object> l) { var d = l.Cast<dynamic>().ToList(); return d.Any(x => (int)x.Id == 1); }
    public static void BadAnyWrites(List<object> l, Cell c) { c.V = 0; var d = l.Cast<dynamic>().ToList(); var b = d.Any(x => (int)x.Id == 1); Spec.Assert(c.V == 0); }
    public static void BadAnyValue(List<object> l) { var d = l.Cast<dynamic>().ToList(); Spec.Assert(!d.Any(x => (int)x.Id == 1)); }
    public static void BadAnyKnown(List<object> l) { var d = l.Cast<dynamic>().ToList(); var b = d.Any(x => (int)x.Id == 1); Spec.Assert(!b); }
    public static void BadCountWrites(List<object> l, Cell c) { c.V = 0; var n = l.Count(x => ((dynamic)x).Go(c)); Spec.Assert(c.V == 0); }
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
        public void ATrackedRow_IsWhatItsInstanceHolds_ProjectedToo() => Claims(@"public sealed class Item { public long Id { get; set; } public int N { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Item> Items => Set<Item>(); }
public static class T
{
    public static async Task<Item?> GoodUntracked(Db db, int n) { Spec.Ensures<Item?>(r => r == null || r.N == n); return await db.Items.AsNoTracking().Where(i => i.N == n).OrderBy(i => i.Id).FirstOrDefaultAsync(); }
    public static async Task<Item?> GoodInRow(Db db, int n) { Spec.Ensures<Item?>(r => r == null || r.N == n); var x = await db.Items.AsNoTracking().Where(i => i.N == n).OrderBy(i => i.Id).Select(i => new { Row = i }).FirstOrDefaultAsync(); return x is null ? null : x.Row; }
    public static async Task<Item?> BadTracked(Db db, int n) { Spec.Ensures<Item?>(r => r == null || r.N == n); return await db.Items.Where(i => i.N == n).OrderBy(i => i.Id).FirstOrDefaultAsync(); }
    public static async Task<Item?> BadInRow(Db db, int n) { Spec.Ensures<Item?>(r => r == null || r.N == n); var x = await db.Items.Where(i => i.N == n).OrderBy(i => i.Id).Select(i => new { Row = i }).FirstOrDefaultAsync(); return x is null ? null : x.Row; }
    public static async Task<Item?> BadInRowOther(Db db, int n) { Spec.Ensures<Item?>(r => r == null || r.N == n); var x = await db.Items.Where(i => i.N == n).OrderBy(i => i.Id).Select(i => new { Row = i, Twice = i.N * 2L }).FirstOrDefaultAsync(); if (x is null) return null; return x.Row; }
    public static async Task<List<Item>> BadInRows(Db db, int n) { Spec.Ensures<List<Item>>(r => Spec.Forall(0, r.Count, k => r[k].N == n)); var xs = await db.Items.Where(i => i.N == n).Select(i => new { Row = i }).ToListAsync(); return xs.Select(x => x.Row).ToList(); }
    static readonly List<Held> kept = new();
    static void Keep(Held h) { Spec.Modifies(ObjSet.Any<object>()); kept.Add(h); }
    public static async Task GoodKept(Db db) { var i = await db.Items.AsNoTracking().OrderBy(x => x.Id).FirstOrDefaultAsync(); if (i is null) return; var n = i.N; await Task.Delay(1); Spec.Assert(i.N == n); }
    public static async Task BadLetOut(Db db) { var i = await db.Items.AsNoTracking().OrderBy(x => x.Id).FirstOrDefaultAsync(); if (i is null) return; Keep(new Held(i)); var n = i.N; await Task.Delay(1); Spec.Assert(i.N == n); }
}
public sealed record Held(Item Row);
");

        [Fact]
        public void EntitiesInAQuery_AreComparedByKey() => Claims(@"public sealed class Owner { public long Id { get; set; } public int Code { get; set; } }
public sealed class Item { public long Id { get; set; } public long? OwnerId { get; set; } public Owner? Owner { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Item> Items => Set<Item>(); public DbSet<Owner> Owners => Set<Owner>(); }
public static class T
{
    public static async Task GoodFalse(Db db, long id) { var xs = await db.Items.AsNoTracking().Where(i => i.Owner == null).ToListAsync(); Spec.Assert(xs.Count >= 0); }
    public static async Task BadNone(Db db, Owner w) { var xs = await db.Items.AsNoTracking().Where(i => i.Owner == w).ToListAsync(); Spec.Assert(xs.Count == 0); }
    public static async Task BadNoneTracked(Db db, Owner w) { var xs = await db.Items.Where(i => i.Owner == w).ToListAsync(); Spec.Assert(xs.Count == 0); }
    public static async Task BadNoneOther(Db db, Owner w) { var n = await db.Items.AsNoTracking().CountAsync(i => i.Owner == w); Spec.Assert(n == 0); }
    public static async Task BadAll(Db db, Owner w) { var n = await db.Items.AsNoTracking().CountAsync(i => i.Owner != w); var m = await db.Items.AsNoTracking().CountAsync(); Spec.Assert(n == m); }
    public static async Task BadRow(Db db, Item w) { var n = await db.Items.AsNoTracking().CountAsync(i => i == w); Spec.Assert(n == 0); }
    public static async Task BadListed(Db db, List<Owner> ws) { var xs = await db.Items.AsNoTracking().Where(i => ws.Contains(i.Owner!)).ToListAsync(); Spec.Assert(xs.Count == 0); }
    public static async Task BadInside(Db db, Owner w) { var n = await db.Owners.AsNoTracking().CountAsync(o => db.Items.Any(i => i.Owner == w && i.Id == o.Id)); Spec.Assert(n == 0); }
    public static async Task BadEquals(Db db, Owner w) { var xs = await db.Items.AsNoTracking().Where(i => i.Owner!.Equals(w)).ToListAsync(); Spec.Assert(xs.Count == 0); }
    public static async Task BadNavigated(Db db) { var xs = await db.Items.AsNoTracking().Where(i => i.Owner != null).ToListAsync(); Spec.Assert(xs.Count == 0); }
    public static async Task BadNavigatedColumn(Db db, int n) { var xs = await db.Items.AsNoTracking().Where(i => i.Owner!.Code == n).ToListAsync(); var ys = await db.Items.AsNoTracking().ToListAsync(); Spec.Assert(xs.Count == 0 || xs.Count == ys.Count); }
    public static async Task BadNavigatedKey(Db db, long id) { var xs = await db.Items.AsNoTracking().Where(i => i.Owner!.Id == id).ToListAsync(); Spec.Assert(xs.Count == 0); }
    public static async Task BadLoaded(Db db, int n) { var x = await db.Items.AsNoTracking().OrderBy(i => i.Id).Where(i => i.Owner!.Code == n).FirstOrDefaultAsync(); if (x != null) Spec.Assert(x.Owner != null); }
    public static async Task GoodNotLoaded(Db db, int n) { var x = await db.Items.AsNoTracking().OrderBy(i => i.Id).Where(i => i.Owner!.Code == n).FirstOrDefaultAsync(); if (x != null) Spec.Assert(x.Owner == null); }
    public static async Task GoodLoaded(Db db, int n) { var x = await db.Items.AsNoTracking().Include(i => i.Owner).OrderBy(i => i.Id).Where(i => i.Owner != null && i.Owner.Code == n).FirstOrDefaultAsync(); if (x != null) Spec.Assert(x.Owner != null && x.Owner.Code == n); }
    public static async Task BadObjectEquals(Db db, Owner w) { var xs = await db.Items.AsNoTracking().Where(i => object.Equals(i.Owner, w)).ToListAsync(); Spec.Assert(xs.Count == 0); }
}
");

        [Fact]
        public void ATrackedRowJoined_IsOneAtMost() => Claims(@"public enum Stage { A, B, C, D }
public static class Stages { public static readonly IReadOnlyList<Stage> Open = new[] { Stage.A, Stage.B }; }
public sealed class Owner { public long Id { get; set; } public int Code { get; set; } }
public sealed class Item { public long Id { get; set; } public long OwnerId { get; set; } public int N { get; set; } public Stage Stage { get; set; } public DateTime At { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Item> Items => Set<Item>(); public DbSet<Owner> Owners => Set<Owner>(); }
public static class T
{
    public static async Task GoodJoined(Db db, long id) { var x = await db.Items.Where(i => i.Id == id).Join(db.Owners, i => i.OwnerId, w => w.Id, (i, w) => new { Row = i, w.Code }).SingleOrDefaultAsync(); }
    public static async Task BadJoined(Db db, int n) { var x = await db.Items.Where(i => i.N == n).Join(db.Owners, i => i.OwnerId, w => w.Id, (i, w) => new { Row = i, w.Code }).SingleOrDefaultAsync(); }
    public static async Task BadJoinedMany(Db db, long id) { var x = await db.Items.Where(i => i.Id == id).Join(db.Owners, i => i.N, w => w.Code, (i, w) => new { Row = i, w.Code }).SingleOrDefaultAsync(); }

    public static async Task<IReadOnlyList<Item>> BadListed(Db db, DateTime by) { Spec.Ensures<IReadOnlyList<Item>>(r => Spec.Forall(0, r.Count, i => Spec.Exists(0, Stages.Open.Count, k => Stages.Open[k] == r[i].Stage))); return await db.Items.AsNoTracking().Where(i => i.At <= by).ToListAsync(); }
    public static async Task<IReadOnlyList<Item>> BadListedOther(Db db, DateTime by) { Spec.Ensures<IReadOnlyList<Item>>(r => Spec.Forall(0, r.Count, i => r[i].Stage == Stage.A)); var open = Stages.Open; return await db.Items.AsNoTracking().Where(i => open.Contains(i.Stage) && i.At > by).ToListAsync(); }
    public static async Task<IReadOnlyList<Item>> BadListedTracked(Db db, DateTime by) { Spec.Ensures<IReadOnlyList<Item>>(r => Spec.Forall(0, r.Count, i => Spec.Exists(0, Stages.Open.Count, k => Stages.Open[k] == r[i].Stage))); var open = Stages.Open; return await db.Items.Where(i => open.Contains(i.Stage) && i.At > by).ToListAsync(); }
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
    public static void GoodCall(System.Threading.ThreadStart f) { f(); }
    public static void GoodCallWith(System.Threading.WaitCallback f, Cell c) { f(c); }
    public static void BadCallNull(System.Threading.ThreadStart? f) { f(); }
    public static void BadCallKeeps(System.Threading.WaitCallback f, Cell c) { c.V = 0; f(c); Spec.Assert(c.V == 0); }
    public static void BadCallFrame(System.Threading.ThreadStart f) { Spec.Modifies(ObjSet.Empty); f(); }
    static void Needs(object? o) { Spec.Requires(o != null); }
    public static void BadGroup() { System.Threading.WaitCallback f = Needs; f(null); }
    public static void BadGroupHanded() { GoodCallWith(Needs, new Cell()); }
    public static void BadFromAction(Action a) { System.Threading.ThreadStart f = new System.Threading.ThreadStart(a); f(); }
}
");

        [Fact]
        public void AnArrayOfUnknownElements_IsWrittenByWhatIsGivenIt() => Claims(@"public enum Color { Red, Green }
public static class A
{
    static int G;
    static int[] Kept = new int[3];
    public static int GoodCount(Type t) { var a = Enum.GetValues(t); return a.Length; }
    public static void GoodEach(Type t) { foreach (dynamic x in Enum.GetValues(t)) { Console.WriteLine((int)x); } }
    public static int GoodEach2(Array a) { var n = 0; foreach (var x in a) { Spec.Invariant(n >= 0); if (n < 100) n++; } return n; }
    public static void BadLen(Type t) { var a = Enum.GetValues(t); Spec.Assert(a.Length == 2); }
    public static void BadSet(int[] b) { Spec.Requires(b.Length > 0 && b[0] == 1); Array a = b; a.SetValue(5, 0); Spec.Assert(b[0] == 1); }
    static void Put(Array a) { a.SetValue(5, 0); }
    public static void BadPut(int[] b) { Spec.Requires(b.Length > 0 && b[0] == 1); Put(b); Spec.Assert(b[0] == 1); }
    static void Put2(Array a) { Array.Clear(a, 0, 1); }
    public static void BadPut2(int[] b) { Spec.Requires(b.Length > 0 && b[0] == 1); Put2(b); Spec.Assert(b[0] == 1); }
    static void Put3(Array a) { Array.Reverse(a); }
    public static void BadPut3(int[] b) { Spec.Requires(b.Length == 2 && b[0] == 1 && b[1] == 2); Put3(b); Spec.Assert(b[0] == 1); }
    static void BadPutFramed(Array a) { Spec.Modifies(ObjSet.Empty); a.SetValue(5, 0); }
    static void BadPutFramed2(Array a) { Spec.Modifies(ObjSet.Empty); Array.Clear(a, 0, 1); }
    static void BadPutFramed3(Array a) { Spec.Modifies(ObjSet.Empty); System.Collections.IList l = a; l[0] = 3; }
    public static void BadCopy(Array a, int[] b) { Spec.Requires(b.Length > 0 && b[0] == 1); a.CopyTo(b, 0); Spec.Assert(b[0] == 1); }
    public static void BadCopy2(Array a, int[] b) { Spec.Requires(b.Length > 0 && b[0] == 1); Array d = b; Array.Copy(a, d, 1); Spec.Assert(b[0] == 1); }
    public static void BadSort(int[] b) { Spec.Requires(b.Length == 2 && b[0] == 9); Array d = b; Array.Sort(d); Spec.Assert(b[0] == 9); }
    public static void BadEachLen(Array a) { var n = 0; foreach (var x in a) { n = 1; } Spec.Assert(n == 0); }
    public static void BadCast(Array a) { var b = (int[])a; Spec.Assert(b.Length == 3); }
    public static void BadNull(Array? a) { var n = a.Length; }
    public static void BadElem(Array a) { foreach (object x in a) { Spec.Assert(x != null); } }
    public static void BadFalse(int[] b) { Array a = b; Spec.Assert(a != b); }
    public static void GoodSame(int[] b) { Array a = b; Spec.Assert(a == b); Spec.Assert(b.Length == Spec.Old(b.Length)); }
}
");

        [Fact]
        public void WhatAMethodWritesOfItsTypeParameter_IsOfTheArgumentsType() => Claims(@"public class Cell { public int V; }
public sealed class Sub : Cell { public int W; }
public sealed class Other { public int V; }
public sealed class Item { public long Id { get; set; } public int N { get; set; } public DateTime Updated { get; set; } }
public sealed class Box { public long Id { get; set; } public int W { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Item> Items => Set<Item>(); public DbSet<Box> Boxes => Set<Box>(); }
public static class A
{
    static void Stamp<T>(DbContext c, IEnumerable<T> rows, DateTime now) where T : class
    {
        Spec.Modifies(ObjSet.Any<T>());
        foreach (var row in rows)
        {
            if (row is null) { continue; }
            var e = c.Entry(row);
            if (e.State == EntityState.Modified) { e.Property<DateTime>(""Updated"").CurrentValue = now; }
        }
    }
    static void Touch<T>(T x) where T : class { Spec.Modifies(ObjSet.Any<T>()); if (x is Cell c) c.V = 1; }
    static void BadBody<T>(T x, Other y) where T : class { Spec.Modifies(ObjSet.Any<T>()); y.V = 1; }
    static void Pass<T>(T x) where T : class { Spec.Modifies(ObjSet.Any<T>()); Touch(x); }
    static void BadPass<T, U>(T x, U y) where T : class where U : class { Spec.Modifies(ObjSet.Any<T>()); Touch(y); }
    static void BadPass2<T>(T x) where T : class { Touch(x); }
    public static void GoodStage(Db c, IEnumerable<Item> rows) { Spec.Modifies(ObjSet.Any<Item>()); Stamp(c, rows, DateTime.UtcNow); }
    public static void BadStage(Db c, IEnumerable<Item> rows) { Spec.Modifies(ObjSet.Any<Box>()); Stamp(c, rows, DateTime.UtcNow); }
    public static void BadStage2(Db c, IEnumerable<Item> rows) { Spec.Modifies(ObjSet.Empty); Stamp(c, rows, DateTime.UtcNow); }
    public static void GoodKept(Db c, List<Item> rows, Box b) { Spec.Requires(b.W == 3); Stamp(c, rows, DateTime.UtcNow); Spec.Assert(b.W == 3); }
    public static void BadKept(Cell x) { Spec.Requires(x.V == 0); Touch(x); Spec.Assert(x.V == 0); }
    public static void BadKeptSub(Cell x, Sub s) { Spec.Requires(s.V == 0); Touch(x); Spec.Assert(s.V == 0); }
    public static void BadKeptSub2(Sub s) { Spec.Requires(s.V == 0); Touch<Cell>(s); Spec.Assert(s.V == 0); }
    public static void GoodOther(Cell x, Other o) { Spec.Requires(o.V == 0); Touch(x); Spec.Assert(o.V == 0); }
    public static void BadObject(Cell x) { Spec.Requires(x.V == 0); Touch<object>(x); Spec.Assert(x.V == 0); }
    public static void BadFalse(Cell x) { Touch(x); Spec.Assert(false); }
    static void BadGrow<T>(List<T> l, IEnumerable<T> s) where T : class { foreach (var x in s) { l.Add(x); } }
    static void BadNull<T>(IEnumerable<T> s) where T : class { foreach (var x in s) { Spec.Assert(x == null); } }
    static int GoodCount<T>(IEnumerable<T> s) where T : class { var n = 0; foreach (var x in s) { Spec.Invariant(n >= 0); if (n < 9) n++; } return n; }
    static void BadNone<T>(IEnumerable<T> s) where T : class { var n = 0; foreach (var x in s) { n = 1; } Spec.Assert(n == 0); }
    static void BadRuns<T>(IEnumerable<T> s, Cell c) where T : class { Spec.Requires(c.V == 0); foreach (var x in s) { } Spec.Assert(c.V == 0); }
    static IEnumerable<Cell> Wild(Cell c) { c.V = 5; yield return c; }
    public static void BadWild(Cell c) { c.V = 0; Runs2(Wild(c)); Spec.Assert(c.V == 0); }
    static void Runs2<T>(IEnumerable<T> s) where T : class { foreach (var x in s) { } }
    static void SetN<T>(DbContext c, T row, int v) where T : class { Spec.Requires(row != null); c.Entry(row).Property<int>(""N"").CurrentValue = v; }
    public static void BadSetN(Db c, Item i) { Spec.Requires(i.N == 1); SetN(c, i, 5); Spec.Assert(i.N == 1); }
    static void BadSetN2<T>(DbContext c, T row, Item i) where T : class { Spec.Requires(row != null && i.N == 1); c.Entry(row).Property<int>(""N"").CurrentValue = 5; Spec.Assert(i.N == 1); }
    static void BadFrame<T>(DbContext c, T row) where T : class { Spec.Requires(row != null); Spec.Modifies(ObjSet.Empty); c.Entry(row).Property<int>(""N"").CurrentValue = 5; }
    static void BadKey<T>(DbContext c, T row) where T : class { Spec.Requires(row != null); c.Entry(row).Property<long>(""Id"").CurrentValue = 5; }
    static void GoodW<T>(DbContext c, T row, Item i) where T : class { Spec.Requires(row != null); Spec.Requires(i.N == 1); c.Entry(row).Property<int>(""W"").CurrentValue = 5; Spec.Assert(i.N == 1); }
    public static void BadUnsaved(Db db, Item i) { Spec.Requires(db.Database.CurrentTransaction == null && !db.ChangeTracker.HasChanges()); using var tx = db.Database.BeginTransaction(); SetN(db, i, 3); tx.Commit(); }
    static void BadUnsaved2<T>(Db db, T i) where T : class { Spec.Requires(i != null); Spec.Requires(db.Database.CurrentTransaction == null && !db.ChangeTracker.HasChanges()); using var tx = db.Database.BeginTransaction(); db.Entry(i).Property<int>(""N"").CurrentValue = 5; tx.Commit(); }
    static void BadState<T>(Db db, T i) where T : class { Spec.Requires(i != null); db.Entry(i).State = EntityState.Unchanged; db.Entry(i).Property<int>(""N"").CurrentValue = 5; Spec.Assert(db.Entry(i).State == EntityState.Unchanged); }
}
");

        [Fact]
        public void FindGivingNull_SaysTheContextTracksNoneWithTheKey() => Claims(@"public sealed class Row { public Guid Id { get; set; } public int N { get; set; } }
public sealed class Tag { public string Id { get; set; } = """"; public int N { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Row> Rows => Set<Row>(); public DbSet<Tag> Tags => Set<Tag>(); }
public static class A
{
    public static void Good(Db c, Guid id) { if (c.Rows.Find(id) is null) { c.Add(new Row { Id = id }); } }
    public static void GoodTag(Db c, string id) { if (c.Tags.Find(id) is null) { c.Add(new Tag { Id = id }); } }
    public static void BadOther(Db c, Guid id, Guid other) { if (c.Rows.Find(id) is null) { c.Add(new Row { Id = other }); } }
    public static void BadFound(Db c, Guid id) { if (c.Rows.Find(id) is not null) { c.Add(new Row { Id = id }); } }
    public static void BadTwice(Db c, Guid id) { if (c.Rows.Find(id) is null) { c.Add(new Row { Id = id }); c.Add(new Row { Id = id }); } }
    public static void BadContext(Db c, Db d, Guid id) { if (c.Rows.Find(id) is null) { d.Add(new Row { Id = id }); } }
    public static void BadLater(Db c, Guid id) { var f = c.Rows.Find(id); var l = c.Rows.ToList(); if (f is null) { c.Add(new Row { Id = id }); } }
    public static void BadFalse(Db c, Guid id) { if (c.Rows.Find(id) is null) { Spec.Assert(false); } }
    public static void BadFalse2(Db c, Row r) { c.Rows.Attach(r); if (c.Rows.Find(r.Id) is null) { } else { Spec.Assert(false); } }
    public static void BadLocal(Db c, Row r) { if (c.Rows.Find(r.Id) is null) { Spec.Assert(c.Rows.Local.Count() == 0); } }
    public static async Task BadAwait(Db c, Guid id) { var f = await c.Rows.FindAsync(id); await Task.Yield(); if (f is null) { c.Add(new Row { Id = id }); } }
}
");

        [Fact]
        public void AQueryKeptInALocal_KeepsItsKey_PastAnOperatorOfTheWholeQuery() => Claims(@"public sealed class Code { public long Id { get; set; } public int N { get; set; } public bool Gone { get; set; } public string Name { get; set; } = """"; }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Code> Codes => Set<Code>(); protected override void OnModelCreating(ModelBuilder b) { b.Entity<Code>().HasQueryFilter(x => !x.Gone); b.Entity<Code>().HasIndex(x => x.Name).IsUnique().HasFilter(""[Gone] = 0""); } }
public static class A
{
    public static async Task<int?> Good(Db own, long id) { var codes = own.Set<Code>().Where(x => x.Id == id); return await codes.IgnoreQueryFilters().Select(x => (int?)x.N).SingleOrDefaultAsync(); }
    public static async Task<int?> GoodTwice(Db own, long id) { var codes = own.Codes.Where(x => x.Id == id); var a = await codes.CountAsync(); return await codes.AsNoTracking().Select(x => (int?)x.N).SingleOrDefaultAsync(); }
    public static async Task<int?> BadIndex(Db own, string n) { var codes = own.Codes.Where(x => x.Name == n); return await codes.IgnoreQueryFilters().Select(x => (int?)x.N).SingleOrDefaultAsync(); }
    public static async Task<int?> BadOther(Db own, int n) { var codes = own.Codes.Where(x => x.N == n); return await codes.IgnoreQueryFilters().Select(x => (int?)x.N).SingleOrDefaultAsync(); }
    public static async Task<int?> BadAgain(Db own, long id, bool b) { var codes = own.Codes.Where(x => x.Id == id); if (b) codes = own.Codes; return await codes.IgnoreQueryFilters().Select(x => (int?)x.N).SingleOrDefaultAsync(); }
    public static async Task<int> BadThere(Db own, long id) { var codes = own.Codes.Where(x => x.Id == id); return await codes.IgnoreQueryFilters().Select(x => x.N).SingleAsync(); }
    public static async Task BadFalse(Db own, long id) { var codes = own.Codes.Where(x => x.Id == id); var n = await codes.IgnoreQueryFilters().Select(x => (int?)x.N).SingleOrDefaultAsync(); Spec.Assert(false); }
    public static async Task BadFiltered(Db own, long id) { var codes = own.Codes.Where(x => x.Id == id); var n = await codes.IgnoreQueryFilters().ToListAsync(); Spec.Assert(n.Count == 0 || !n[0].Gone); }
    static void Un(int[]? a) { Spec.Modifies(ObjSet.Of(a!)); if (a != null && a.Length > 0) a[0] = 1; }
    public static void GoodNull(int[]? a) { Spec.Modifies(ObjSet.Empty); if (a == null) Un(a); }
    public static void BadNull(int[]? a) { Spec.Modifies(ObjSet.Empty); Un(a); }
    public static void BadKept(int[] a) { Spec.Requires(a.Length > 0 && a[0] == 0); Un(a); Spec.Assert(a[0] == 0); }
}
");

        [Fact]
        public void ACollectionBehindAReadOnlyProperty_MayBeChangedByEf() => Claims(@"public sealed class Row { public long Id { get; set; } public int N { get; set; } private readonly List<Row> kids = new(); public IReadOnlyList<Row> Kids => kids; public long? ParentId { get; set; } }
public sealed class Row2 { public long Id { get; set; } public int N { get; set; } public List<Row2> Kids { get; set; } = new(); public long? ParentId { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Row> Rows => Set<Row>(); public DbSet<Row2> Rows2 => Set<Row2>(); protected override void OnModelCreating(ModelBuilder b) { b.Entity<Row>().HasMany(x => x.Kids).WithOne().HasForeignKey(x => x.ParentId); b.Entity<Row2>().HasMany(x => x.Kids).WithOne().HasForeignKey(x => x.ParentId); } }
public static class A
{
    public static void BadLoop(Db c, IEnumerable<Row> rows) { Spec.Modifies(ObjSet.Any<object>()); foreach (var row in rows) { if (row == null) continue; var e = c.Entry(row); if (e.State == EntityState.Modified) { } } }
    public static void BadLoop2(Db c, IEnumerable<Row2> rows) { Spec.Modifies(ObjSet.Any<object>()); foreach (var row in rows) { if (row == null) continue; var e = c.Entry(row); if (e.State == EntityState.Modified) { } } }
    public static void BadCount(Db c, Row o, Row x) { Spec.Modifies(ObjSet.Any<object>()); x.ParentId = o.Id; var n = o.Kids.Count; var s = c.Entry(x).State; Spec.Assert(o.Kids.Count == n); }
    public static void BadCount2(Db c, Row2 o, Row2 x) { Spec.Modifies(ObjSet.Any<object>()); x.ParentId = o.Id; var n = o.Kids.Count; var s = c.Entry(x).State; Spec.Assert(o.Kids.Count == n); }
    public static void Untouched(Db c, Row o, Row x) { Spec.Requires(x != o); Spec.Modifies(ObjSet.Any<object>()); x.N = 1; var l = new List<Row> { o }; var s = c.Entry(x).State; Spec.Assert(l.Count == 1); }
    public static void BadN1(Db c, IEnumerable<Row> rows) { Spec.Requires(rows is not List<Row>); Spec.Modifies(ObjSet.Any<object>()); foreach (var row in rows) { if (row == null) continue; var e = c.Entry(row); if (e.State == EntityState.Modified) { } } }
    public static void N3<T>(DbContext c, IEnumerable<T> rows) where T : class { Spec.Requires(rows is T[]); Spec.Modifies(ObjSet.Any<object>()); foreach (var row in rows) { if (row == null) continue; var e = c.Entry(row); if (e.State == EntityState.Modified) { } } }
    public static void N4<T>(DbContext c, T[] rows) where T : class { Spec.Modifies(ObjSet.Any<object>()); foreach (var row in rows) { if (row == null) continue; var e = c.Entry(row); if (e.State == EntityState.Modified) { } } }
    public static void BadN4<T>(T[] rows) where T : class { foreach (var row in rows) { Spec.Assert(row != null); } }
    public static void BadN5<T>(T[] rows) where T : class { foreach (var row in rows) { } Spec.Assert(false); }
    public static void BadCaller(Db c, List<Row> l) { Spec.Modifies(ObjSet.Any<object>()); BadN1(c, l); }
    public static void BadCaller2(Db c, Row o) { Spec.Modifies(ObjSet.Any<object>()); BadN1(c, o.Kids); }
    public static async Task BadCount3(Db c, Row o, Row x) { Spec.Modifies(ObjSet.Any<object>()); x.ParentId = o.Id; var n = o.Kids.Count; c.ChangeTracker.DetectChanges(); Spec.Assert(o.Kids.Count == n); }
    public static void BadKids(Db c, Row o, Row x) { Spec.Modifies(ObjSet.Any<object>()); x.ParentId = o.Id; foreach (var k in o.Kids) { c.ChangeTracker.DetectChanges(); } }
}
");

        [Fact]
        public void IsArrayOfATypeParameter_IsWhatTheCallerGives() => Claims(@"public sealed class Row { public long Id { get; set; } public int N { get; set; } }
public class Bse { public int A; } public sealed class Der : Bse { }
public static class A
{
    static int Take<T>(IEnumerable<T> rows) where T : class { Spec.Requires(rows is T[]); return 0; }
    static IEnumerable<T> Give<T>(IEnumerable<T> rows) where T : class { Spec.Requires(rows is T[]); Spec.Ensures<IEnumerable<T>>(r => r is T[]); return rows; }
    static IEnumerable<T> BadGive<T>(IEnumerable<T> rows) where T : class { Spec.Ensures<IEnumerable<T>>(r => r is T[]); return rows; }
    static int Pass<T>(IEnumerable<T> rows) where T : class { Spec.Requires(rows is T[]); return Take(rows); }
    static int BadPass<T, U>(IEnumerable<T> rows, IEnumerable<U> us) where T : class where U : class { Spec.Requires(rows is T[]); return Take(us); }
    public static int G1(IEnumerable<Row> r) { Spec.Requires(r is Row[]); return Take(r); }
    public static int G2(Row[] r) { Spec.Requires(Spec.Forall(0, r.Length, i => r[i] != null)); return Take(r); }
    public static int G4(List<Row> r) => Take(Give(r.ToArray()));
    public static int G5(List<Row> r) => Take(r.ToArray());
    public static int BadC1(IEnumerable<Row> r) => Take(r);
    public static int BadC2(List<Row> r) => Take(r);
    public static int BadC3(IEnumerable<object> r) { Spec.Requires(r is Row[]); return Take(r); }
    public static void BadC4(IEnumerable<object> r) { Spec.Requires(r is Der[]); Spec.Assert(r is Row[]); }
}
");

        [Fact]
        public void ADelegateThatOnlyReads_OrMakesValues_ChangesNothing() => Claims(@"public sealed record Cc { public string Value { get; } private Cc(string v) { Value = v; } public static Cc Of(string v) => new(v); }
public sealed record Nc(string A, string? B);
public sealed class Maker
{
    static Func<Cc, Nc> F2(Dictionary<string, string> names) { Spec.Ensures<Func<Cc, Nc>>(f => Spec.ChangesNothing(f)); return code => new Nc(code.Value, names.GetValueOrDefault(code.Value)); }
    static Func<Cc, Nc> F3(Dictionary<string, string> names) { Spec.Ensures<Func<Cc, Nc>>(f => Spec.ChangesNothing(f)); return code => new Nc(code.Value, null); }
    static Func<Cc, string?> F4(Dictionary<string, string> names) { Spec.Ensures<Func<Cc, string?>>(f => Spec.ChangesNothing(f)); return code => names.GetValueOrDefault(code.Value); }
    static Func<Cc, int> F6(Dictionary<string, string> names) { Spec.Ensures<Func<Cc, int>>(f => Spec.ChangesNothing(f)); return code => names.Count; }
}
public sealed class Obj { public int N; }
public sealed class More
{
    int n;
    Func<Cc, Nc> BadW(Dictionary<string, string> names) { Spec.Ensures<Func<Cc, Nc>>(f => Spec.ChangesNothing(f)); return code => { n++; return new Nc(code.Value, null); }; }
    static Func<Cc, Obj> BadO() { Spec.Ensures<Func<Cc, Obj>>(f => Spec.ChangesNothing(f)); return code => new Obj(); }
    static Func<Cc, Nc> BadA(Dictionary<string, string> names) { Spec.Ensures<Func<Cc, Nc>>(f => Spec.ChangesNothing(f)); return code => { names.Clear(); return new Nc(code.Value, null); }; }
}
");

        [Fact]
        public void TotalOfADelegateAMethodGives_IsInEveryState() => Claims(@"public sealed record Cc { public string Value { get; } private Cc(string v) { Value = v; } public static Cc Of(string v) => new(v); }
public sealed record Nc(string A, string? B);
public sealed class Cell { public int V; }
public sealed class Maker
{
    static async Task<Func<Cc, Nc>> F1(List<string> l) { Spec.Ensures<Func<Cc, Nc>>(f => Spec.Total(f) && Spec.ChangesNothing(f)); await Task.Yield(); var names = l.Distinct().ToDictionary(x => x, x => x); return code => new Nc(code.Value, names.GetValueOrDefault(code.Value)); }
    static Nc? Of(Cc? s, Func<Cc, Nc> named) { Spec.Requires(Spec.Total(named) && Spec.ChangesNothing(named)); Spec.Requires(Spec.Reads(named, _ => ObjSet.Any<object>())); return s is null ? null : named(s); }
    public static async Task<Nc?> U1(List<string> l, Cc c) { Spec.Modifies(ObjSet.Any<object>()); var f = await F1(l); return Of(c, f); }
    public static async Task<Nc?> U2(List<string> l, Cc c) { Spec.Modifies(ObjSet.Any<object>()); var f = await F1(l); await Task.Yield(); return f(c); }
    static Func<int, int> BadNow(Cell c) { Spec.Requires(c.V == 1); Spec.Ensures<Func<int, int>>(f => Spec.Total(f)); return x => { Spec.Requires(c.V == 1); return x; }; }
    static Func<int, int> BadArg() { Spec.Ensures<Func<int, int>>(f => Spec.Total(f)); return x => { Spec.Requires(x > 0); return x; }; }
    static Func<int, int> Any() { Spec.Ensures<Func<int, int>>(f => Spec.Total(f)); return x => x; }
    public static void BadUse() { var f = Any(); Spec.Assert(f(1) == 1); }
    public static void BadFalse(Cell c) { Spec.Modifies(ObjSet.Of(c)); var f = Any(); c.V = 3; Spec.Assert(false); }
}
");

        [Fact]
        public void ADelegateTotalInEveryState_MayBeCalledLater() => Claims(@"public sealed record Cc { public string Value { get; } private Cc(string v) { Value = v; } public static Cc Of(string v) => new(v); }
public sealed record Nc(string A, string? B);
public sealed class Dt { public IReadOnlyList<Cc> Ns { get; } = new List<Cc>(); }
public sealed class Cell { public int V; }
public sealed class Maker
{
    static async Task<Func<Cc, Nc>> F1(List<string> l) { Spec.Ensures<Func<Cc, Nc>>(f => Spec.Total(f) && Spec.ChangesNothing(f)); await Task.Yield(); var names = l.Distinct().ToDictionary(x => x, x => x); return code => new Nc(code.Value, names.GetValueOrDefault(code.Value)); }
    static Nc? Of(Cc? s, Func<Cc, Nc> named) { Spec.Requires(Spec.Total(named) && Spec.ChangesNothing(named)); Spec.Requires(Spec.Reads(named, _ => ObjSet.Any<object>())); return s is null ? null : named(s); }
    public static async Task<List<Nc>> U(List<string> l, Dt? d, Cc c) { Spec.Modifies(ObjSet.Any<object>()); var f = await F1(l); Of(c, f); return d?.Ns.Select(f).ToList() ?? new List<Nc>(); }
    static Func<int, int> BadSome(Cell c) { Spec.Ensures<Func<int, int>>(f => Spec.ChangesNothing(f)); return x => { Spec.Requires(c.V == 1); return x; }; }
    public static List<int> BadU(List<int> l, Cell c) { var f = BadSome(c); return l.Select(f).ToList(); }
    public static List<int> BadP(List<int> l, Func<int, int> f) { Spec.Requires(Spec.Pre(f, 1)); return l.Select(f).ToList(); }
}
");

        [Fact]
        public void WhatALoopCopies_IsWrittenByNothing() => Claims(@"public sealed class Cell { public int V; }
public static class Loops
{
    static async Task Other() { Spec.Modifies(ObjSet.Any<object>()); await Task.Yield(); }
    public static async Task GoodA(IReadOnlyList<Cell> xs) { Spec.Modifies(ObjSet.Any<object>()); foreach (var x in xs.ToArray()) { await Other(); x.V = 1; await Task.Yield(); } }
    public static async Task GoodL(IReadOnlyList<Cell> xs) { Spec.Modifies(ObjSet.Any<object>()); foreach (var x in xs.ToList()) { await Other(); x.V = 1; await Task.Yield(); } }
    public static async Task BadV(IReadOnlyList<Cell> xs) { Spec.Modifies(ObjSet.Any<object>()); foreach (var x in xs.ToArray()) { x.V = 1; await Task.Yield(); Spec.Assert(x.V == 1); } }
    public static async Task BadFalse(IReadOnlyList<Cell> xs) { Spec.Modifies(ObjSet.Any<object>()); foreach (var x in xs.ToArray()) { await Task.Yield(); } Spec.Assert(false); }
    public static async Task BadShared(Cell[] xs) { Spec.Requires(xs.Length > 0 && xs[0].V == 1); Spec.Modifies(ObjSet.Any<object>()); foreach (var x in xs) { await Task.Yield(); } Spec.Assert(xs[0].V == 1); }
    static void Stamp<T>(IEnumerable<T> rows) where T : class { Spec.Requires(rows is T[]); }
    public static void S1(IReadOnlyList<Cell> xs) { Stamp(xs.ToArray()); }
    public static void BadS2(string[] xs) { Stamp<object>(xs); }
    public static void BadS3(IReadOnlyList<Cell> xs) { Stamp(xs); }
}
");

        [Fact]
        public void WhatALoopCopies_IsNotEfs() => Claims(@"public sealed class Row { public long Id { get; set; } public int N { get; set; } private readonly List<Row> kids = new(); public IReadOnlyList<Row> Kids => kids; public long? ParentId { get; set; } public Row? Parent { get; set; } }
public sealed class Db(DbContextOptions<Db> o) : DbContext(o) { public DbSet<Row> Rows => Set<Row>(); protected override void OnModelCreating(ModelBuilder b) { b.Entity<Row>().HasMany(x => x.Kids).WithOne(x => x.Parent).HasForeignKey(x => x.ParentId); } }
public static class A
{
    public static async Task GoodA(Db c, Row o) { Spec.Modifies(ObjSet.Any<object>()); foreach (var k in o.Kids.ToArray()) { await c.Entry(k).Reference(x => x.Parent).Query().IgnoreQueryFilters().Include(p => p.Kids).LoadAsync(); } }
    public static async Task GoodL(Db c, Row o) { Spec.Modifies(ObjSet.Any<object>()); foreach (var k in o.Kids.ToList()) { await c.Entry(k).Reference(x => x.Parent).Query().IgnoreQueryFilters().Include(p => p.Kids).LoadAsync(); } }
    public static async Task Bad(Db c, Row o) { Spec.Modifies(ObjSet.Any<object>()); foreach (var k in o.Kids) { await c.Entry(k).Reference(x => x.Parent).Query().IgnoreQueryFilters().Include(p => p.Kids).LoadAsync(); } }
    public static async Task BadLocal(Db c, Row[] a) { Spec.Requires(a.Length == 1); Spec.Requires(a[0] != null); Spec.Modifies(ObjSet.Any<object>()); var was = a[0]; foreach (var k in new[] { 1, 2 }.ToArray()) { await Task.Yield(); } Spec.Assert(a[0] == was); }
    public static async Task BadFalse(Db c, Row o) { Spec.Modifies(ObjSet.Any<object>()); foreach (var k in o.Kids.ToArray()) { foreach (var q in k.Kids.ToList()) { await c.Entry(q).Reference(x => x.Parent).LoadAsync(); } } Spec.Assert(false); }
    public static void BadInner(Row o) { Spec.Modifies(ObjSet.Any<object>()); foreach (var k in o.Kids.ToArray()) { foreach (var q in k.Kids.ToList()) { Spec.Assert(false); } } }
    public static void BadArr(int[] a) { Spec.Requires(a.Length == 2); foreach (var x in a.ToArray()) { a[0] = x; } Spec.Assert(a[0] == Spec.Old(a[0])); }
}
");

        [Fact]
        public void WhatAConditionalPartNeeds_AndAReadonlyField_AcrossCalls() => Claims(@"public class Leaf { public int N; }
public class Tree { private readonly List<Leaf> leaves = new(); public IReadOnlyList<Leaf> Leaves => leaves; }
public class Root { public Tree? T { get; set; } }
public static class P
{
    public static int F1(Root r) { Spec.Requires(r != null); var n = 0; foreach (var l in r.T?.Leaves ?? []) { n = l.N; } return n; }
    public static int F2(Root r) { Spec.Requires(r != null); var xs = r.T?.Leaves ?? []; var n = 0; foreach (var l in xs) { n = l.N; } return n; }
    public static int Bad(Root r) { Spec.Requires(r != null); var n = 0; foreach (var l in r.T.Leaves) { n = l.N; } return n; }
}
public sealed class Ctx { public int V; }
public sealed class Keeps
{
    private readonly Ctx a; private Ctx b; public Ctx C { get; init; }
    public Keeps(Ctx x) { a = x; b = x; C = x; }
    public /* Bad */ Keeps(Ctx x, Ctx y) : this(x) { Spec.Ensures(a == x); a = y; }
    static void Any(System.Action f) { Spec.Requires(Spec.Pre(f)); Spec.Modifies(ObjSet.Any<object>()); f(); }
    public void Good(System.Action f) { Spec.Requires(Spec.Pre(f)); Spec.Modifies(ObjSet.Any<object>()); var was = a; var c = C; Any(f); Spec.Assert(a == was); Spec.Assert(C == c); }
    public void BadB(System.Action f) { Spec.Requires(Spec.Pre(f)); Spec.Modifies(ObjSet.Any<object>()); var was = b; Any(f); Spec.Assert(b == was); }
    public void BadV(System.Action f) { Spec.Requires(Spec.Pre(f)); Spec.Modifies(ObjSet.Any<object>()); var was = a.V; Any(f); Spec.Assert(a.V == was); }
}
");

        [Fact]
        public void ACollectionNothingMakes_IsNullWhereItIsNotIncluded() => Claims(@"public class Tag { public int Id { get; set; } public int BoxId { get; set; } }
public class Lid { public int Id { get; set; } }
public class Box
{
    public int Id { get; set; }
    public string Code { get; set; } = """";
    public ICollection<Tag> Tags { get; set; } = null!; // Bad
    public Lid Lid { get; set; } = null!; // Bad
}
public class Db : DbContext { public DbSet<Box> Boxes => Set<Box>(); }
public static class P
{
    public static async Task<Box?> BadOne(Db c, string code) => await c.Boxes.AsNoTracking().SingleOrDefaultAsync(b => b.Code == code);
    public static async Task BadFalse(Db c) { var l = await c.Boxes.AsNoTracking().ToListAsync(); if (l.Count > 0) { Spec.Assert(false); } }
    public static async Task BadLid(Db c) { var l = await c.Boxes.AsNoTracking().ToListAsync(); foreach (var b in l) { var n = b.Lid.Id; } }
    public static async Task BadTags(Db c) { var l = await c.Boxes.AsNoTracking().ToListAsync(); if (l.Count > 0) { var n = l[0].Tags.Count; } }
    public static async Task Included(Db c) { var l = await c.Boxes.AsNoTracking().Include(b => b.Tags).ToListAsync(); if (l.Count > 0) { var n = l[0].Tags.Count; } }
    public static async Task Tracked(Db c) { var l = await c.Boxes.Include(b => b.Tags).ToListAsync(); if (l.Count > 0) { var n = l[0].Tags.Count; } }
    public static async Task Filtered(Db c) { var l = await c.Boxes.Include(b => b.Tags.Where(t => t.Id > 3)).ToListAsync(); if (l.Count > 0) { var n = l[0].Tags.Count; } }
}
");

        [Fact]
        public void AListAQueryMade_ReadByLinqAndReturned_IsNoEntitys() => Claims(@"public class Row { public int Id { get; set; } public int GroupId { get; set; } public Group? Group { get; set; } }
public class Group { public int Id { get; set; } private readonly List<Row> rows = new(); public IReadOnlyList<Row> Rows => rows; }
public class Hold { public int Id { get; set; } public List<Row> Rows { get; set; } = new(); public int N { get; set; } }
public class Db : DbContext { public DbSet<Row> Rows => Set<Row>(); public DbSet<Group> Groups => Set<Group>(); public DbSet<Hold> Holds => Set<Hold>(); }
public class R
{
    private readonly Db c; public R(Db c) { this.c = c; }
    private async Task<IReadOnlyList<Row>> Load(IQueryable<Row> q)
    {
        var rows = await q.OrderBy(r => r.Id).ToListAsync();
        if (rows.Count == 0) { return rows; }
        var ids = rows.Select(r => r.GroupId).Distinct().ToList();
        await c.Groups.Where(g => ids.Contains(g.Id)).LoadAsync();
        return rows;
    }
    public async Task<Row?> Good(int id) => (await Load(c.Rows.Where(r => r.Id == id))).SingleOrDefault();
    public async Task Count() { var rows = await c.Rows.ToListAsync(); var n = rows.Count; var m = rows.Where(r => r.Id > 3).Count(); await c.Groups.LoadAsync(); Spec.Assert(rows.Count == n); }
    public async Task BadHeld(Hold h) { c.Attach(h); var rows = await c.Rows.ToListAsync(); var n = rows.Count; h.Rows = rows; await c.Holds.LoadAsync(); await c.Rows.LoadAsync(); Spec.Assert(rows.Count == n); }
    public async Task BadFalse() { var rows = await c.Rows.ToListAsync(); var n = rows.Select(r => r.Id).Count(); await c.Groups.LoadAsync(); Spec.Assert(false); }
}
");

        [Fact]
        public void AStructsProperty_IsPartOfItsValue_WhereASelectorReadsIt() => Claims(@"public enum K1 { A, B }
public readonly record struct Cid { public Cid(Guid value) { if (value == Guid.Empty) { throw new ArgumentException(""no""); } Value = value; } public Guid Value { get; } }
public class Row { public Cid Code { get; set; } public K1 Kind { get; set; } public Guid G { get; set; } public int N { get; set; } }
public static class R
{
    public static Dictionary<Guid, K1> A(List<Row> rows) { Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null)); Spec.Requires(Spec.Forall(0, rows.Count, i => Spec.Forall(0, i, j => rows[j].Code.Value != rows[i].Code.Value))); return rows.ToDictionary(x => x.Code.Value, x => x.Kind); }
    public static Dictionary<Guid, K1> B(List<Row> rows) { Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null)); Spec.Requires(Spec.Forall(0, rows.Count, i => Spec.Forall(0, i, j => rows[j].G != rows[i].G))); return rows.ToDictionary(x => x.G, x => x.Kind); }
    public static Dictionary<Guid, K1> Bad(List<Row> rows) { Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null)); return rows.ToDictionary(x => x.Code.Value, x => x.Kind); }
}
");

        [Fact]
        public void AnOrderAHelperGives_CanBeRefined() => Claims(@"public class Row { public int Id { get; set; } public int Owner { get; set; } public string Name { get; set; } = """"; public DateTime Created { get; set; } }
public class Db : DbContext { public DbSet<Row> Rows => Set<Row>(); }
internal static class Order
{
    public static IOrderedQueryable<T> InOrderOf<T>(this IQueryable<T> rows, System.Linq.Expressions.Expression<Func<T, object>> key, bool descending) => descending ? rows.OrderByDescending(key) : rows.OrderBy(key);
}
public sealed class R
{
    private readonly Db c; public R(Db c) { this.c = c; }
    private static System.Linq.Expressions.Expression<Func<Row, object>> Key(string? by)
    {
        if (string.IsNullOrWhiteSpace(by)) { return x => x.Created; }
        var row = System.Linq.Expressions.Expression.Parameter(typeof(Row));
        var key = System.Linq.Expressions.Expression.Property(row, by);
        return System.Linq.Expressions.Expression.Lambda<Func<Row, object>>(System.Linq.Expressions.Expression.Convert(key, typeof(object)), row);
    }
    public async Task<(IReadOnlyList<Row> Page, int Count)> Page(int owner, string? by, bool down)
    {
        var m = c.Rows.Where(r => r.Owner == owner);
        var page = await m.InOrderOf(Key(by), down).ThenBy(r => r.Id).Skip(3).Take(5).ToListAsync();
        return (page, await m.CountAsync());
    }
    public async Task Few(int owner, string? by) { var page = await c.Rows.InOrderOf(Key(by), true).ThenBy(r => r.Id).Take(5).ToListAsync(); Spec.Assert(page.Count <= 5); }
    public async Task BadFalse(int owner, string? by) { var page = await c.Rows.InOrderOf(Key(by), true).ThenBy(r => r.Id).Take(5).ToListAsync(); Spec.Assert(false); }
    public async Task BadOrder(string? by) { var page = await c.Rows.InOrderOf(Key(by), true).ThenBy(r => r.Id).ToListAsync(); if (page.Count > 1) { Spec.Assert(page[0].Id < page[1].Id); } }
    public static void Local(List<Row> rows) { Spec.Requires(rows != null); var a = rows.OrderBy(r => r.Name).ThenBy(r => r.Id).ToList(); Spec.Assert(a.Count == rows.Count); }
}
");

        [Fact]
        public void ExpressionTreesAndIterators_WriteNothing_UnlessTheirCodeDoes() => Claims(@"public abstract record Ev; public sealed record Back(string Credit, DateTime At) : Ev; public sealed record Hand(string? Credit, DateTime At) : Ev;
public class C1 { public int N; }
public static class R
{
    private static System.Linq.Expressions.Expression K2(string[] path, System.Linq.Expressions.Expression r) { Spec.Requires(path != null); Spec.Requires(Spec.Forall(0, path.Length, i => path[i] != null)); Spec.Modifies(ObjSet.Empty); return path.Skip(1).Aggregate(r, System.Linq.Expressions.Expression.Property); }
    private static System.Linq.Expressions.Expression K3(string[] path, System.Linq.Expressions.Expression r) { Spec.Requires(path != null); Spec.Requires(Spec.Forall(0, path.Length, i => path[i] != null)); Spec.Modifies(ObjSet.Empty); return path.Skip(1).Aggregate(r, (a, b) => System.Linq.Expressions.Expression.Property(a, b)); }
    private static IEnumerable<int> I1(Ev[] es) { Spec.Modifies(ObjSet.Empty); foreach (var e in es) { yield return 1; } }
    private static IEnumerable<int> I2(IEnumerable<Ev> es) { foreach (var e in es) { yield return 1; } }
    private static IEnumerable<int> I3(Ev[] es) { foreach (var e in es) { yield return 1; } }
    private static IEnumerable<int> I4() { yield return 1; }
    private static IEnumerable<int> Writes(C1 c) { c.N = 3; yield return 1; }
    public static void B1(Ev[] es) { Spec.Requires(es != null); Spec.Modifies(ObjSet.Empty); foreach (var x in I1(es)) { } }
    public static void B2(Ev[] es) { Spec.Requires(es != null); Spec.Requires(Spec.Forall(0, es.Length, i => es[i] != null)); Spec.Modifies(ObjSet.Empty); foreach (var x in I2(es)) { } }
    public static void B3(Ev[] es) { Spec.Requires(es != null); Spec.Modifies(ObjSet.Empty); foreach (var x in I3(es)) { } }
    public static void B4(Ev[] es) { Spec.Requires(es != null); Spec.Modifies(ObjSet.Empty); foreach (var x in I4()) { } }
    public static void BadB5(C1 c) { Spec.Requires(c != null); Spec.Modifies(ObjSet.Empty); foreach (var x in Writes(c)) { } }
}
public class Cnt { public int N; public override string ToString() { N++; return """"; } }
public static class Q2
{
    private static System.Linq.Expressions.Expression BadF(string[] path, System.Linq.Expressions.Expression r, Cnt c) { Spec.Requires(path != null); Spec.Requires(c != null); Spec.Requires(Spec.Forall(0, path.Length, i => path[i] != null)); Spec.Modifies(ObjSet.Empty); return path.Aggregate(r, (a, b) => { c.N++; return System.Linq.Expressions.Expression.Property(a, b); }); }
    private static System.Linq.Expressions.Expression BadG(System.Linq.Expressions.Expression[] path, System.Linq.Expressions.Expression r) { Spec.Requires(path != null); Spec.Modifies(ObjSet.Empty); var x = path.Aggregate(r, System.Linq.Expressions.Expression.Add); Spec.Assert(false); return x; }
}
");

        [Fact]
        public void AnEntityMadeWhereItIsAdded_ChangesOnlyItsOwnNavigations() => Claims(@"public class Owner {  public int Id { get; set; } public string Name { get; set; } = """"; public List<Note> Notes { get; set; } = new(); public Pal? Pal { get; set; } }
public class Pal { public int Id { get; set; } public int OwnerId { get; set; } public Owner? Owner { get; set; } }
public class Note { public int Id { get; set; } public int OwnerId { get; set; } public string? Text { get; set; } public Owner? Owner { get; set; } }

public class Db : DbContext { public DbSet<Owner> Owners => Set<Owner>(); public DbSet<Note> Notes => Set<Note>(); public DbSet<Pal> Pals => Set<Pal>(); }
public static class R
{
    public static async Task Good(Db c, int id) { var o = await c.Owners.Include(x => x.Pal).FirstOrDefaultAsync(x => x.Id == id); if (o == null) { return; } var p = o.Pal; c.Notes.Add(new Note { OwnerId = id, Text = ""a"" }); Spec.Assert(o.Pal == p); }
    public static async Task BadList(Db c, int id) { var o = await c.Owners.Include(x => x.Notes).FirstOrDefaultAsync(x => x.Id == id); if (o == null) { return; } var n = o.Notes.Count; c.Notes.Add(new Note { OwnerId = id, Text = ""a"" }); Spec.Assert(o.Notes.Count == n); }
    public static async Task BadGraph(Db c, int id, Pal q) { var o = await c.Owners.FirstOrDefaultAsync(x => x.Id == id); if (o == null) { return; } var n = o.Pal; c.Notes.Add(new Note { Owner = new Owner { Pal = q } }); Spec.Assert(o.Pal == n); }
    public static async Task BadGraph2(Db c, int id, Note q) { var o = await c.Owners.FirstOrDefaultAsync(x => x.Id == id); if (o == null) { return; } var n = o.Pal; c.Notes.Add(q); Spec.Assert(o.Pal == n); }
}
");

        [Fact]
        public void AJoinInQuerySyntax_KeptInALocal_IsRead() => Claims(@"public class A { public int Id { get; set; } public int BId { get; set; } public int CId { get; set; } public int Who { get; set; } public int State { get; set; } }
public class B { public int Id { get; set; } public int Ext { get; set; } public bool Gone { get; set; } }
public class C { public int Id { get; set; } public string Sort { get; set; } = """"; }
public class Db : DbContext { public DbSet<A> As => Set<A>(); public DbSet<B> Bs => Set<B>(); public DbSet<C> Cs => Set<C>(); protected override void OnModelCreating(ModelBuilder m) { m.Entity<B>().HasQueryFilter(b => !b.Gone); } }
public static class R
{
    public static async Task<List<A>> J1(Db c, int who) { var q = from a in c.As join b in c.Bs on a.BId equals b.Id where a.Who == who select a; return await q.ToListAsync(); }
    public static async Task<List<A>> J2(Db c, int who) { var q = from a in c.As join b in c.Bs.IgnoreQueryFilters() on a.BId equals b.Id where a.Who == who select a; return await q.ToListAsync(); }
    public static async Task<List<A>> J3(Db c, int who) { var q = from a in c.As join b in c.Bs on a.BId equals b.Id join d in c.Cs on a.CId equals d.Id where a.Who == who && b.Ext == who && d.Sort == ""x"" select a; return await q.ToListAsync(); }
    public static async Task BadJ(Db c, int who) { var q = from a in c.As join b in c.Bs on a.BId equals b.Id join d in c.Cs on a.CId equals d.Id where a.Who == who && b.Ext == who && d.Sort == ""x"" select a; var l = await q.ToListAsync(); Spec.Assert(false); }
    private static Task<List<A>> Load(IQueryable<A> q) => q.OrderBy(a => a.Id).ToListAsync();
    private static Task<List<A>> Load0(IQueryable<A> q) => q.ToListAsync();
    public static async Task<List<A>> J5(Db c, int who) { var q = from a in c.As join b in c.Bs on a.BId equals b.Id where a.Who == who select a; return await Load0(q); }
    public static async Task<List<A>> J6(Db c, int who) { var q = c.As.Where(a => a.Who == who); return await Load(q); }
    public static async Task<List<A>> J7(Db c, int who) { var q = c.As.Join(c.Bs, a => a.BId, b => b.Id, (a, b) => a); return await Load(q); }
}
");

        [Fact]
        public void TheFirstOfRowsAllAlike_NeedsNoOrder() => Claims(@"public class Pot { public int Id { get; set; } public string? Ref { get; set; } public string Nick { get; set; } = """"; public int Size { get; set; } }
public class Hold { public int Id { get; set; } public int PotId { get; set; } public Pot? Pot { get; set; } public int FundId { get; set; } }
public class Ord { public int Id { get; set; } public int HoldId { get; set; } public Hold? Hold { get; set; } public int Units { get; set; } }
public class Db : DbContext { public DbSet<Pot> Pots => Set<Pot>(); public DbSet<Hold> Holds => Set<Hold>(); public DbSet<Ord> Ords => Set<Ord>(); }
public static class R
{
    public static async Task<string?> Joined(Db c, int f, int p) { var o = await (from r in c.Ords.AsNoTracking() join q in c.Pots on r.Hold!.Pot!.Id equals q.Id where r.Hold.FundId == f && q.Id == p select new { q.Ref }).FirstOrDefaultAsync(); return o is null ? null : o.Ref; }
    public static async Task<string?> Nav(Db c, int p) => await c.Ords.AsNoTracking().Where(r => r.Hold!.Pot!.Id == p).Select(r => r.Hold!.Pot!.Ref).FirstOrDefaultAsync();
    public static async Task<string?> BadNav(Db c, int f) => await c.Ords.AsNoTracking().Where(r => r.Hold!.FundId == f).Select(r => r.Hold!.Pot!.Ref).FirstOrDefaultAsync();
    public static async Task<int> BadUnits(Db c, int p) => await c.Ords.AsNoTracking().Where(r => r.Hold!.Pot!.Id == p).Select(r => r.Units).FirstOrDefaultAsync();
    public static async Task<int> BadJoined(Db c, int f, int p) { var o = await (from r in c.Ords.AsNoTracking() join q in c.Pots on r.Hold!.Pot!.Id equals q.Id where r.Hold.FundId == f && q.Id == p select new { q.Ref, r.Units }).FirstOrDefaultAsync(); return o is null ? 0 : o.Units; }
    public static async Task<int> BadPart(Db c, int p) { var o = await c.Ords.AsNoTracking().Where(r => r.Hold!.Pot!.Id == p).Select(r => new { r.Hold!.Pot!.Ref, N = r.Units + 1 }).FirstOrDefaultAsync(); return o is null ? 0 : o.N; }
    public static async Task<string?> BadNick(Db c, string n) => await c.Pots.AsNoTracking().Where(r => r.Nick == n).Select(r => r.Nick).FirstOrDefaultAsync();
}
");

        [Fact]
        public void AnEntrysValuesSet_ByWhatBranchesOrIsMadeThere_AreSet() => Claims(@"public class Doc { public int Id { get; set; } public int N { get; set; } }
public sealed class Dto { public int N { get; set; } }
public class Db : DbContext { public DbSet<Doc> Docs => Set<Doc>(); }
public static class R
{
    public static async Task Good(Db c, int id) { var d = await c.Docs.FirstOrDefaultAsync(x => x.Id == id); if (d == null) { return; } c.Entry(d).CurrentValues.SetValues(new Dto { N = 7 }); Spec.Assert(d.N == 7); }
    public static async Task GoodEntryFirst(Db c, int id, Doc o) { var d = await c.Docs.FirstOrDefaultAsync(x => x.Id == id); if (d == null) { return; } var k = d; c.Entry(k).CurrentValues.SetValues(new Dto { N = (k = o).Id }); Spec.Assert(d.N == o.Id); }
    public static async Task BadMade(Db c, int id) { var d = await c.Docs.FirstOrDefaultAsync(x => x.Id == id); if (d == null) { return; } d.N = 1; c.Entry(d).CurrentValues.SetValues(new Dto { N = 7 }); Spec.Assert(d.N == 1); }
    public static async Task BadBranch(Db c, int id, bool b, Dto p, Dto q) { var d = await c.Docs.FirstOrDefaultAsync(x => x.Id == id); if (d == null) { return; } d.N = 1; c.Entry(d).CurrentValues.SetValues(b ? p : q); Spec.Assert(d.N == 1); }
    public static async Task BadEntry(Db c, int id, bool b) { var d = await c.Docs.FirstOrDefaultAsync(x => x.Id == id); if (d == null) { return; } d.N = 1; c.Entry(b ? d : d).CurrentValues.SetValues(new Dto { N = 3 }); Spec.Assert(d.N == 1); }
    public static async Task BadEither(Db c, int id, bool b, Dto s) { var d = await c.Docs.FirstOrDefaultAsync(x => x.Id == id); if (d == null) { return; } d.N = 1; (b ? c.Entry(d).CurrentValues : c.Entry(d).OriginalValues).SetValues(s); Spec.Assert(d.N == 1); }
}
");

        [Fact]
        public void AListOnlyTheMethodHas_IsKept_OverCodeThatIsntKnown() => Claims(@"public class Tag { public int Id { get; set; } public int DocId { get; set; } public Doc? Doc { get; set; } }
public class Doc { public int Id { get; set; } public int N { get; set; } public List<Tag> Tags { get; set; } = new(); }
public class Db : DbContext { public DbSet<Doc> Docs => Set<Doc>(); public DbSet<Tag> Tags => Set<Tag>(); }
public static class R
{
    static List<int>? Shared;
    public static void Good(List<int> xs, Action f) { Spec.Requires(xs != null && f != null && xs.Count == 2 && Spec.Pre(f)); var l = xs.ToList(); f(); Spec.Assert(l.Count == 2); }
    public static void GoodSelect(Db c, List<Doc> xs, List<int> n) { Spec.Requires(c != null && n.Count == 2 && Spec.Forall(0, xs.Count, i => xs[i] != null)); var l = n.ToList(); var m = xs.Select(d => c.Entry(d).State).ToList(); Spec.Assert(l.Count == 2); }
    public static void BadGiven(List<int> xs, Action f) { Spec.Requires(xs != null && f != null && xs.Count == 2 && Spec.Pre(f)); f(); Spec.Assert(xs.Count == 2); }
    public static void BadShared(List<int> xs, Action f) { Spec.Requires(xs != null && f != null && xs.Count == 2 && Spec.Pre(f)); var l = xs.ToList(); Shared = l; f(); Spec.Assert(l.Count == 2); }
    public static void BadCaptured(List<int> xs) { Spec.Requires(xs != null && xs.Count == 2); var l = xs.ToList(); Action f = () => l.Add(1); f(); Spec.Assert(l.Count == 2); }
    public static void BadAlias(List<int> xs, Action<List<int>> f) { Spec.Requires(xs != null && f != null && xs.Count == 2 && Spec.Pre(f, xs)); var l = xs.ToList(); Spec.Assume(Spec.Pre(f, l)); f(l); Spec.Assert(l.Count == 2); }
    public static void BadHeld(List<int> xs, Action f, List<List<int>> all) { Spec.Requires(xs != null && f != null && all != null && xs.Count == 2 && Spec.Pre(f)); var l = xs.ToList(); all.Add(l); f(); Spec.Assert(l.Count == 2); }
    public static void BadElement(List<Doc> xs, Action f) { Spec.Requires(xs != null && f != null && xs.Count == 2 && xs[0] != null && xs[0].N == 1 && Spec.Pre(f)); var l = xs.ToList(); f(); Spec.Assert(l[0].N == 1); }
    public static void BadThen(Doc d, Action f) { Spec.Requires(d != null && f != null && Spec.Pre(f)); var l = d.Tags; var n = l.Count; f(); Spec.Assert(l.Count == n); }
    public static void BadCond(List<int> xs, bool b, Action f) { Spec.Requires(xs != null && f != null && xs.Count == 2 && Spec.Pre(f)); var l = b ? xs : xs.ToList(); f(); Spec.Assert(l.Count == 2); }
    public static void BadFalse(List<int> xs, Action f) { Spec.Requires(xs != null && f != null && Spec.Pre(f)); var l = xs.ToList(); var k = new List<int>(); f(); k.Add(1); f(); Spec.Assert(false); }
}
");

        [Fact]
        public void ANavigationLeftToDetect_IsForgotten_AfterACallThatDetectsIt() => Claims(@"public class Tag { public int Id { get; set; } public int DocId { get; set; } public Doc? Doc { get; set; } }
public class Doc { public int Id { get; set; } public int N { get; set; } public List<Tag> Tags { get; set; } = new(); }
public class Db : DbContext { public DbSet<Doc> Docs => Set<Doc>(); public DbSet<Tag> Tags => Set<Tag>(); }
public static class R
{
    static void Look(Db c, Doc d, Doc e) { Spec.Ensures(e.Tags.Count == Spec.Old(e.Tags.Count)); var s = c.Entry(d).State; }
    static void LookAll(Db c, List<Doc> xs, Doc e) { Spec.Requires(Spec.Forall(0, xs.Count, i => xs[i] != null)); Spec.Ensures(e.Tags.Count == Spec.Old(e.Tags.Count)); var m = xs.Select(d => c.Entry(d).State).ToList(); }
    static void LookPlain(Db c, Doc d) { var s = c.Entry(d).State; }
    public static async Task BadMoved(Db c, int a, int b, Tag t) { var d = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == a); var e = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == b); if (d == null || e == null || e.Tags.Count == 0) { return; } d.Tags.Add(e.Tags[0]); var n = e.Tags.Count; Look(c, d, e); Spec.Assert(e.Tags.Count == n); }
    public static async Task BadMovedAll(Db c, int a, int b, Tag t) { var d = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == a); var e = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == b); if (d == null || e == null || e.Tags.Count == 0) { return; } d.Tags.Add(e.Tags[0]); var n = e.Tags.Count; LookAll(c, new List<Doc> { d }, e); Spec.Assert(e.Tags.Count == n); }
    static int LookRes(Db c, Doc d, Doc e) { Spec.Ensures(Spec.Result<int>() == Spec.Old(e.Tags.Count)); var s = c.Entry(d).State; return e.Tags.Count; }
    static void Move(Doc d, Doc e) { Spec.Requires(e.Tags.Count > 0); d.Tags.Add(e.Tags[0]); }
    public static async Task BadMovedBy(Db c, int a, int b) { var d = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == a); var e = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == b); if (d == null || e == null || e.Tags.Count == 0) { return; } Move(d, e); var n = e.Tags.Count; Look(c, d, e); Spec.Assert(e.Tags.Count == n); }
    public static async Task BadTwice(Db c, int a, int b) { var d = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == a); var e = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == b); if (d == null || e == null || e.Tags.Count == 0) { return; } var n = e.Tags.Count; for (int i = 0; i < 2; i++) { Spec.Invariant(e.Tags.Count == n && n > 0); Look(c, d, e); Move(d, e); } }
    public static async Task BadRes(Db c, int a, int b) { var d = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == a); var e = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == b); if (d == null || e == null || e.Tags.Count == 0) { return; } d.Tags.Add(e.Tags[0]); var n = LookRes(c, d, e); Spec.Assert(e.Tags.Count == n); }
    public static async Task GoodUnmoved(Db c, int a, int b) { var d = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == a); var e = await c.Docs.Include(x => x.Tags).FirstOrDefaultAsync(x => x.Id == b); if (d == null || e == null || e.Tags.Count == 0) { return; } var n = e.Tags.Count; Look(c, d, e); Spec.Assert(e.Tags.Count == n); }
    public static void GoodEntry(Db c, Doc d, Tag t, List<int> xs) { var l = xs.ToList(); var k = l.Count; d.Tags.Add(t); var s = c.Entry(d).State; Spec.Assert(l.Count == k); }
}
");

        [Fact]
        public void AStaticField_IsntKept_WithALocalThatIsNullStill() => Claims(@"public class Tag { public int Id { get; set; } public int DocId { get; set; } public Doc? Doc { get; set; } }
public class Doc { public int Id { get; set; } public int N { get; set; } public List<Tag> Tags { get; set; } = new(); }
public class Db : DbContext { public DbSet<Doc> Docs => Set<Doc>(); public DbSet<Tag> Tags => Set<Tag>(); }
public static class St { public static int N; public static List<int> L = new(); public static Doc? D; }
public static class R
{
    static async Task BadBump() { await Task.Yield(); St.N++; }
    public static async Task BadAwait(List<int> xs) { int n = St.N; await Task.Yield(); var l = xs.ToList(); Spec.Assert(St.N == n); }
    public static async Task BadAwaitNew(List<int> xs) { int n = St.N; await Task.Yield(); var l = new List<int>(); l.Add(1); Spec.Assert(St.N == n); }
    public static async Task BadAwaitCall(List<int> xs) { int n = St.N; await BadBump(); var l = new List<int>(); l.Add(1); Spec.Assert(St.N == n); }
    public static async Task BadLater() { int n = St.N; var t = BadBump(); var l = new List<int>(); await t; l.Add(1); Spec.Assert(St.N == n); }
    public static void BadCode(List<int> xs, Action f) { Spec.Requires(Spec.Pre(f)); int n = St.N; f(); var l = xs.ToList(); Spec.Assert(St.N == n); }
    public static void BadCodeL(List<int> xs, Action f) { Spec.Requires(Spec.Pre(f)); var n = St.L; f(); var l = xs.ToList(); Spec.Assert(St.L == n); }
    public static async Task GoodAwait(List<int> xs) { var l = new List<int>(); l.Add(1); await Task.Yield(); Spec.Assert(l.Count == 1); }
    static void Raise() { St.N++; }
    public static async Task BadLoopAwait(List<int> xs) { int n = St.N; for (int i = 0; i < 3; i++) { await Task.Yield(); } var l = new List<int>(); l.Add(1); Spec.Assert(St.N == n); }
    public static void BadLoopCall(int k) { int n = St.N; for (int i = 0; i < k; i++) { Raise(); } var l = new List<int>(); l.Add(1); Spec.Assert(St.N == n); }
    public static void BadLoopCode(int k, Action f) { Spec.Requires(Spec.Pre(f)); int n = St.N; for (int i = 0; i < k; i++) { Spec.Assume(Spec.Pre(f)); f(); } var l = new List<int>(); l.Add(1); Spec.Assert(St.N == n); }
    public static void BadInLoop(int k, int[] ys) { Spec.Requires(ys != null); int n = St.N; foreach (var y in ys) { Raise(); var l = new List<int>(); l.Add(1); } Spec.Assert(St.N == n); }
    public static void BadCopy(List<int> xs, Action f) { int n = St.N; foreach (var x in xs.ToList()) { Spec.Assume(Spec.Pre(f)); f(); } Spec.Assert(St.N == n); }
    public static async Task BadCopyAwait(List<int> xs) { int n = St.N; foreach (var x in xs.ToList()) { await Task.Yield(); } Spec.Assert(St.N == n); }
    public static async Task BadBeforeCopy(List<int> xs) { int n = St.N; await Task.Yield(); foreach (var x in xs.ToList()) { } Spec.Assert(St.N == n); }
    public static async Task BadRefAwait() { var d = St.D; await Task.Yield(); var l = new Doc { N = 1 }; Spec.Assert(St.D == d && l.N == 1); }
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
