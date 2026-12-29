using System.Linq;
using CsVerify.Verifier;
using Xunit;
using static CsVerify.Tests.EfHarness;

namespace CsVerify.Tests
{
    /// <summary>
    /// Queries kept as values: in a local written on some paths only, one of two, returned by a helper that branches,
    /// or passed in. What the paths agree on is known of the rows; what only one of them does is not.
    /// </summary>
    public class QueryValueTests
    {
        private const string Shelves = @"public sealed class Owner { public int Id { get; set; } public string? Name { get; set; } public List<Item> Items { get; set; } = new(); }
public sealed class Item
{
    public int Id { get; set; }
    public int OwnerId { get; set; }
    public Owner? Owner { get; set; }
    public string? Kind { get; set; }
    public int Size { get; set; }
    public bool IsDeleted { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    public DbSet<Item> Items => Set<Item>();
    public DbSet<Owner> Owners => Set<Owner>();
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Item>().HasQueryFilter(i => !i.IsDeleted);
}
";

        private const string Right = @"public sealed class Store(Db db)
{
    public async Task<List<Item>> Extended(int owner, string? kind)
    {
        Spec.Ensures<List<Item>>(r => r.Count <= 10 && Spec.Forall(0, r.Count, i => !r[i].IsDeleted));
        var q = db.Items.AsNoTracking().Where(i => i.OwnerId == owner);
        if (kind != null)
        {
            q = q.Where(i => i.Kind == kind);
        }
        return await q.OrderBy(i => i.Id).Take(10).ToListAsync();
    }
    public async Task<List<Item>> FilteredAfter(string? kind, int size)
    {
        Spec.Ensures<List<Item>>(r => Spec.Forall(0, r.Count, i => r[i].Size > size));
        var q = db.Items.AsNoTracking();
        if (kind != null) q = q.Where(i => i.Kind == kind);
        return await q.Where(i => i.Size > size).ToListAsync();
    }
    public async Task<int> OfNavigation(string? kind)
    {
        var q = db.Items.AsNoTracking().Where(i => i.Owner!.Name!.ToLower() == ""x"");
        if (kind != null) q = q.Where(i => i.Owner!.Name!.StartsWith(kind));
        return await q.CountAsync();
    }
    public async Task<List<Item>> OneOfTwo(bool all, int size)
    {
        Spec.Ensures<List<Item>>(r => Spec.Forall(0, r.Count, i => r[i].Size == size));
        var q = all ? db.Items.IgnoreQueryFilters() : db.Items;
        return await q.AsNoTracking().Where(i => i.Size == size).ToListAsync();
    }
    private IQueryable<Item> Shown(int owner, bool small)
    {
        var items = db.Items.AsNoTracking().Where(i => i.Owner!.Id == owner);
        return small ? items.Where(i => i.Size < 5) : items;
    }
    public async Task<List<Item>> FromHelper(int owner, bool small, string? kind)
    {
        Spec.Ensures<List<Item>>(r => r.Count <= 2 && Spec.Forall(0, r.Count, i => !r[i].IsDeleted));
        var q = Shown(owner, small);
        if (kind is not null) q = q.Where(i => i.Kind == kind);
        var count = await q.CountAsync();
        Spec.Assert(count >= 0);
        return await q.OrderBy(i => i.Id).Skip(1).Take(2).ToListAsync();
    }
    public async Task<Item?> KeptAndExtended(int owner, bool big)
    {
        Spec.Ensures<Item?>(r => r == null || r.OwnerId == owner);
        var own = db.Items.AsNoTracking().Where(i => i.OwnerId == owner);
        if (big) return await own.Where(i => i.Size > 9).OrderBy(i => i.Id).FirstOrDefaultAsync();
        return await own.OrderByDescending(i => i.Id).FirstOrDefaultAsync();
    }
    private IQueryable<Item> OfNamed(string name) =>
        db.Items.AsNoTracking().Join(db.Owners.Where(o => o.Name == name), i => i.OwnerId, o => o.Id, (i, o) => i);
    public async Task<List<int>> OfJoined(string name) => await OfNamed(name).Select(i => i.Size).ToListAsync();
    public async Task<List<Item>> ThroughNavigation(int owner, bool big)
    {
        var q = db.Owners.AsNoTracking().Where(o => o.Id == owner).SelectMany(o => o.Items).Where(i => i.Size > 0);
        if (big) q = q.Where(i => i.Size > 9);
        return await q.OrderBy(i => i.Id).ToListAsync();
    }
    public async Task<List<Item>> PageOfOneOfTwo(bool all)
    {
        var q = all ? db.Items.IgnoreQueryFilters() : db.Items;
        return await q.AsNoTracking().OrderBy(i => i.Size).ThenBy(i => i.Id).Skip(10).Take(5).ToListAsync();
    }
    private IQueryable<Item> Tracked(int owner, bool big) { if (big) return db.Items.Where(i => i.Size > 9); return db.Items.Where(i => i.OwnerId == owner); }
    public async Task OwnContext(int id)
    {
        var row = await Tracked(1, true).SingleOrDefaultAsync(i => i.Id == id);
        if (row != null) Spec.Assert(db.Entry(row).State != EntityState.Detached);
    }
    public async Task<Item?> ById(int id, bool big)
    {
        var q = db.Items.AsQueryable();
        if (big) q = q.Where(i => i.Size > 9);
        return await q.SingleOrDefaultAsync(i => i.Id == id);
    }
}";

        [Fact]
        public void WhatEveryPathDoes_IsKnown()
        {
            var r = VerifyEf(Shelves + Right);
            Assert.DoesNotContain(r.Diagnostics, d => d.Id != "CSV1900");
        }

        [Theory]
        [InlineData("AConditionTheDatabaseCannotRun", "CSV1032", @"public async Task<List<Item>> M(bool big)
    {
        var q = db.Items.AsNoTracking().Where(i => Odd(i.Size));
        if (big) q = q.Where(i => i.Size > 9);
        return await q.ToListAsync();
    }
    private static bool Odd(int n) => n % 2 == 1;")]
        [InlineData("RowsByAnOrderNotFixed", "CSV1031", @"public async Task<List<Item>> M(bool big)
    {
        var q = db.Items.AsNoTracking().OrderBy(i => i.Size).Take(3);
        if (big) q = q.Where(i => i.Size > 9);
        return await q.ToListAsync();
    }")]
        [InlineData("MaybeNull", "CSV1013", @"public async Task<List<Item>> M(bool big)
    {
        IQueryable<Item>? q = null;
        if (big) q = db.Items.AsNoTracking();
        return await q!.ToListAsync();
    }")]
        [InlineData("AnotherObjectsContext", "CSV1004", @"private IQueryable<Item> Of(int owner, bool big) { if (big) return db.Items.Where(i => i.Size > 9); return db.Items.Where(i => i.OwnerId == owner); }
    public async Task M(Store other, int id)
    {
        var row = await other.Of(1, true).SingleOrDefaultAsync(i => i.Id == id);
        if (row != null) Spec.Assert(db.Entry(row).State != EntityState.Detached);
    }")]
        [InlineData("TheCountChanged", "CSV1002", @"public async Task<List<Item>> M(int n)
    {
        Spec.Ensures<List<Item>>(r => r.Count <= 1);
        var q = db.Items.AsNoTracking().OrderBy(i => i.Id).Take(n);
        n = 1;
        return await q.ToListAsync();
    }")]
        [InlineData("OnlyWhereAsked", "CSV1002", @"public async Task<List<Item>> M(string? kind)
    {
        Spec.Ensures<List<Item>>(r => Spec.Forall(0, r.Count, i => r[i].Size > 5));
        var q = db.Items.AsNoTracking();
        if (kind != null) q = q.Where(i => i.Size > 5);
        return await q.ToListAsync();
    }")]
        [InlineData("FiltersIgnoredOnOnePath", "CSV1002", @"public async Task<List<Item>> M(bool all)
    {
        Spec.Ensures<List<Item>>(r => Spec.Forall(0, r.Count, i => !r[i].IsDeleted));
        var q = db.Items.AsNoTracking();
        if (all) q = q.IgnoreQueryFilters();
        return await q.ToListAsync();
    }")]
        [InlineData("FiltersIgnoredInOneOfTwo", "CSV1002", @"public async Task<List<Item>> M(bool all)
    {
        Spec.Ensures<List<Item>>(r => Spec.Forall(0, r.Count, i => !r[i].IsDeleted));
        var q = all ? db.Items.IgnoreQueryFilters() : db.Items;
        return await q.AsNoTracking().ToListAsync();
    }")]
        [InlineData("TrackedOnOnePath", "CSV1902", @"public async Task M(bool tracked, int id)
    {
        IQueryable<Item> q = db.Items.AsNoTracking();
        if (tracked) q = q.AsTracking();
        var row = await q.SingleOrDefaultAsync(i => i.Id == id);
        if (row != null) Spec.Assert(db.Entry(row).State == EntityState.Detached);
    }")]
        [InlineData("RowsLinkedToTracked", "CSV1004", @"public async Task M(int id, bool named)
    {
        var item = await db.Items.SingleOrDefaultAsync(i => i.Id == id);
        if (item == null) return;
        item.Owner = null;
        var before = item.Owner;
        IQueryable<Owner> q = db.Owners;
        if (named) q = q.Where(o => o.Name != null);
        var owners = await q.ToListAsync();
        Spec.Assert(item.Owner == before);
    }")]
        [InlineData("RowsOfAPassedQueryLinked", "CSV1004", @"public async Task M(int id, IQueryable<Owner> q)
    {
        var item = await db.Items.SingleOrDefaultAsync(i => i.Id == id);
        if (item == null) return;
        item.Owner = null;
        var before = item.Owner;
        var owners = await q.ToListAsync();
        Spec.Assert(item.Owner == before);
    }")]
        [InlineData("EmptyThoughFiltered", "CSV1004", @"public async Task M(bool big)
    {
        var q = db.Items.AsNoTracking();
        if (big) q = q.Where(i => i.Size > 9);
        var all = await db.Items.AsNoTracking().CountAsync();
        var some = await q.CountAsync();
        Spec.Assert(some == all);
    }")]
        [InlineData("WrittenInALoop", "CSV1002", @"public async Task<List<Item>> M(List<int> sizes)
    {
        Spec.Ensures<List<Item>>(r => Spec.Forall(0, r.Count, i => r[i].Size > 0));
        var q = db.Items.AsNoTracking();
        foreach (var s in sizes) q = q.Where(i => i.Size != s);
        return await q.ToListAsync();
    }")]
        [InlineData("WrittenByRef", "CSV1002", @"private static void Set(ref IQueryable<Item> q, Db db) { q = db.Items.IgnoreQueryFilters().AsNoTracking(); }
    public async Task<List<Item>> M()
    {
        Spec.Ensures<List<Item>>(r => Spec.Forall(0, r.Count, i => !r[i].IsDeleted));
        IQueryable<Item> q = db.Items.AsNoTracking();
        Set(ref q, db);
        return await q.ToListAsync();
    }")]
        [InlineData("WrittenInALambda", "CSV1002", @"public async Task<List<Item>> M()
    {
        Spec.Ensures<List<Item>>(r => Spec.Forall(0, r.Count, i => !r[i].IsDeleted));
        IQueryable<Item> q = db.Items.AsNoTracking();
        Action a = () => q = db.Items.IgnoreQueryFilters().AsNoTracking();
        a();
        return await q.ToListAsync();
    }")]
        [InlineData("TheCapturedVariableChanged", "CSV1002", @"public async Task<List<Item>> M(int size)
    {
        Spec.Ensures<List<Item>>(r => Spec.Forall(0, r.Count, i => r[i].Size == Spec.Old(size)));
        var q = db.Items.AsNoTracking().Where(i => i.Size == size);
        size = 7;
        return await q.ToListAsync();
    }")]
        [InlineData("OneByAKeyOfTheOther", "CSV1001", @"public async Task<Item?> M(bool all, int size)
    {
        var q = db.Items.AsNoTracking();
        if (all) q = q.Where(i => i.Id == 3);
        return await q.SingleOrDefaultAsync(i => i.Size == size);
    }")]
        [InlineData("OtherTables", "CSV1002", @"public async Task<int> M(bool other)
    {
        Spec.Ensures<int>(r => r == 0);
        IQueryable<Item> q = db.Items.AsNoTracking();
        if (other) q = db.Owners.SelectMany(o => o.Items);
        return await q.CountAsync();
    }")]
        public void WhatOnePathDoes_IsNot(string name, string id, string method)
        {
            var r = VerifyEf(Shelves + "public sealed class Store(Db db)\n{\n    " + method + "\n}");
            Assert.True(r.Errors("Store.M").Contains(id), name + ": " + r.Explain("Store.M"));
        }

        [Fact]
        public void ALoopOverRows_LeavesThemToTheReader_AndLinqAfterThemRunsAsItGoes()
        {
            // (what the body does to a row isn't seen by the database's query. What LINQ to Objects does to a list of the
            // rows runs between the rounds, of what the body has left)
            var r = VerifyEf(Shelves + @"public sealed class Store(Db db)
{
    public async Task Rows(int size)
    {
        await foreach (var i in db.Items.AsNoTracking().Where(i => i.Size == size).AsAsyncEnumerable()) { i.Size = 0; }
    }
    public void Changed()
    {
        var all = db.Items.AsNoTracking().Where(i => i.Size > 0).ToList();
        foreach (var n in all.Select(i => 10 / i.Size)) { foreach (var i in all) { i.Size = 0; } }
    }
}");
            Assert.Contains(r.Methods, m => m.Name.StartsWith("Store.Changed") && r.Errors(m.Name).Contains("CSV1009"));
            Assert.True(!r.Errors("Store.Rows").Any(), r.Explain("Store.Rows"));
        }
    }
}
