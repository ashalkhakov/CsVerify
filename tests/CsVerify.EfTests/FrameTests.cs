using System.Linq;
using Xunit;
using static CsVerify.Tests.EfHarness;

namespace CsVerify.Tests
{
    /// <summary>A frame (Spec.Modifies) says nothing of what the database gives a row saved: no operation of EF's is held to it.</summary>
    public class FrameTests
    {
        [Fact]
        public void AWrittenFrame_DoesNotKeepAGeneratedKey()
        {
            var r = VerifyEf(@"public sealed class Item { public int Id { get; set; } public int Size { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options) { public DbSet<Item> Items => Set<Item>(); }
public sealed class Store(Db db)
{
    public void Save(Item i) { Spec.Modifies(ObjSet.Empty); Spec.Requires(i.Id == 0); db.Items.Add(i); db.SaveChanges(); }
    private void Helper(Item i) { Spec.Requires(i.Id == 0); db.Items.Add(i); db.SaveChanges(); }
    public void ByHelper(Item i) { Spec.Modifies(ObjSet.Empty); Spec.Requires(i.Id == 0); Helper(i); }
    public void Plain(Item i) { Spec.Modifies(ObjSet.Empty); }
    public void KeyKept(Item i) { Spec.Requires(i.Id == 0); Save(i); Spec.Assert(i.Id == 0); }
    public void KeyKeptByHelper(Item i) { Spec.Requires(i.Id == 0); ByHelper(i); Spec.Assert(i.Id == 0); }
    public void SizeKept(Item i) { Spec.Requires(i.Id == 0 && i.Size == 3); Save(i); Spec.Assert(i.Size == 3); }
    public void AllKept(Item i) { Spec.Requires(i.Id == 0); Plain(i); Spec.Assert(i.Id == 0); }
}");
            foreach (var m in new[] { "Save", "Helper", "ByHelper", "Plain", "SizeKept", "AllKept" })
            {
                Assert.True(r.Errors("Store." + m).Length == 0, r.Explain("Store." + m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Store.KeyKept"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Store.KeyKeptByHelper"));
        }

        /// <summary>A delegate's frame says no more: what it saves is given its key.</summary>
        [Fact]
        public void ADelegatesFrame_DoesNotKeepAGeneratedKey()
        {
            var r = VerifyEf(@"public sealed class Item { public int Id { get; set; } public int Size { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options) { public DbSet<Item> Items => Set<Item>(); }
public sealed class Store(Db db)
{
    public static void KeyKept(Action<Item> a, Item i)
    {
        Spec.Requires(Spec.Pre(a, i) && Spec.Changes(a, x => ObjSet.Empty) && i.Id == 0);
        a(i);
        Spec.Assert(i.Id == 0);
    }
    public static void SizeKept(Action<Item> a, Item i)
    {
        Spec.Requires(Spec.Pre(a, i) && Spec.Changes(a, x => ObjSet.Empty) && i.Size == 0);
        a(i);
        Spec.Assert(i.Size == 0);
    }
}");
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Store.KeyKept"));
            Assert.True(r.Errors("Store.SizeKept").Length == 0, r.Explain("Store.SizeKept"));
        }

        /// <summary>The list an entity keeps its events in, named by the property that shows it, is in the frame after an Add too.</summary>
        [Fact]
        public void AFrame_NamesTheListAnEntityShows()
        {
            var r = VerifyEf(@"public sealed class Parcel
{
    private readonly List<int> unsaved = new();
    public long RowId { get; private set; }
    public IReadOnlyList<int> Unsaved => unsaved;
    public IReadOnlyList<int> TakeUnsaved() { Spec.Modifies(ObjSet.Of(Unsaved)); var taken = unsaved.ToList(); unsaved.Clear(); return taken; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) { b.Entity<Parcel>().HasKey(p => p.RowId); b.Entity<Parcel>().Ignore(p => p.Unsaved); }
}
public interface IOwed { Task PublishAsync(IReadOnlyList<int> events); }
public sealed class Store(Db db, IOwed owed)
{
    public async Task Add(Parcel p) { Spec.Requires(p.RowId == 0); Spec.Modifies(ObjSet.Of(p.Unsaved)); db.Set<Parcel>().Add(p); await owed.PublishAsync(p.TakeUnsaved()); }
    public async Task Stage(Parcel p) { Spec.Modifies(ObjSet.Of(p.Unsaved)); await owed.PublishAsync(p.TakeUnsaved()); }
    public async Task Other(Parcel p, Parcel q) { Spec.Requires(p.RowId == 0); Spec.Modifies(ObjSet.Of(q.Unsaved)); db.Set<Parcel>().Add(p); await owed.PublishAsync(p.TakeUnsaved()); }
}");
            foreach (var m in new[] { "Store.Stage", "Store.Add", "Parcel.TakeUnsaved" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m) + m);
            }
            Assert.Equal(new[] { "CSV1017" }, r.Errors("Store.Other"));
        }

        /// <summary>
        /// The keys an Add may change change in one step of the heap where none is read from another, and one after the
        /// other where one is: a note's key follows its line's, which follows its order's.
        /// </summary>
        [Fact]
        public void AKeyThatFollowsAKey_FollowsWhatThatFollows()
        {
            var r = VerifyEf(@"public sealed class Order { public int Id { get; set; } public int Size { get; set; } }
public sealed class Line { public int OrderId { get; set; } public int No { get; set; } public Order? Order { get; set; } public int Size { get; set; } }
public sealed class Note { public int Id { get; set; } public int LineOrderId { get; set; } public int LineNo { get; set; } public Line? Line { get; set; } public int Size { get; set; } }
public sealed class Tag { public int Id { get; set; } public int OrderId { get; set; } public Order? Order { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Order>().HasKey(o => o.Id);
        b.Entity<Tag>().HasOne(t => t.Order).WithMany().HasForeignKey(t => t.OrderId);
        b.Entity<Line>().HasKey(l => new { l.OrderId, l.No });
        b.Entity<Line>().HasOne(l => l.Order).WithMany().HasForeignKey(l => l.OrderId);
        b.Entity<Note>().HasOne(n => n.Line).WithMany().HasForeignKey(n => new { n.LineOrderId, n.LineNo });
    }
}
public sealed class Store(Db db)
{
    public void Sizes(Note n)
    {
        Spec.Requires(n.Id == 0 && n.Size == 3 && n.Line != null && n.Line.Size == 4 && n.Line.Order != null && n.Line.Order.Size == 5);
        var (line, order) = (n.Line, n.Line.Order);
        db.Add(n);
        Spec.Assert(n.Size == 3 && line.Size == 4 && order.Size == 5);
    }
    public void NoteKey(Note n, Line l)
    {
        Spec.Requires(n.Id == 0 && n.LineOrderId == 0 && l.OrderId == 7);
        n.Line = l;
        db.Add(n);
        Spec.Assert(n.LineOrderId == 0);
    }
    public void LineKey(Line l, Order o)
    {
        Spec.Requires(l.OrderId == 0 && o.Id == 7);
        l.Order = o;
        db.Add(l);
        Spec.Assert(l.OrderId == 0);
    }
    public void Chain(Note n, Line l, Order o)
    {
        Spec.Requires(n.Id == 0 && n.LineOrderId == 0 && l.OrderId == 0 && o.Id == 7);
        l.Order = o;
        n.Line = l;
        db.Add(n);
        Spec.Assert(n.LineOrderId == 0 || l.OrderId == 0);
    }
    public void TagKept(Note n, Line l, Tag t)
    {
        Spec.Requires(n.Id == 0 && t.Order == null && t.OrderId == 5);
        n.Line = l;
        db.Add(n);
        Spec.Assert(t.OrderId == 5);
    }
}");
            foreach (var m in new[] { "Store.Sizes", "Store.TagKept" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m) + m);
            }
            foreach (var m in new[] { "Store.NoteKey", "Store.LineKey", "Store.Chain" })
            {
                Assert.Contains("CSV1004", r.Errors(m));
            }
        }

        /// <summary>Rows a method loads and changes, which it can't name to its callers: any object of their type.</summary>
        [Fact]
        public void AFrameOfAType_IsOfTheRowsAMethodLoads()
        {
            var r = VerifyEf(@"public sealed class Parcel { public int Id { get; set; } public int DepotId { get; set; } public int Weight { get; set; } public Depot? Depot { get; set; } }
public sealed class Depot { public int Id { get; set; } public int Load { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options) { public DbSet<Parcel> Parcels => Set<Parcel>(); public DbSet<Depot> Depots => Set<Depot>(); }
public interface IParcels { Task<Parcel?> GetAsync(int id); Task EmptyAsync(int depot); }
[ContractClassFor(typeof(IParcels))]
internal abstract class ParcelsContract : IParcels
{
    public Task<Parcel?> GetAsync(int id) { Spec.Modifies(ObjSet.Any<Parcel>()); return default!; }
    public Task EmptyAsync(int depot) { Spec.Modifies(ObjSet.Any<Parcel>()); return default!; }
}
public sealed class Parcels(Db db) : IParcels
{
    public async Task<Parcel?> GetAsync(int id)
    {
        var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id);
        if (p != null) p.Weight = 1;
        return p;
    }
    public async Task EmptyAsync(int depot)
    {
        var all = await db.Parcels.Where(x => x.DepotId == depot).ToListAsync();
        foreach (var p in all) p.Weight = 0;
        await db.SaveChangesAsync();
    }
    public async Task Filled(int id)
    {
        Spec.Modifies(ObjSet.Any<Parcel>());
        var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id);
        if (p != null) p.Depot = await db.Depots.FirstOrDefaultAsync(d => d.Id == id);
    }
    public async Task<Parcel?> Projected(int id)
    {
        Spec.Modifies(ObjSet.Any<Parcel>());
        var found = await db.Parcels.Where(x => x.Id == id).Select(x => new { Parcel = x, Load = db.Depots.Where(d => d.Id == x.DepotId).Select(d => d.Load).SingleOrDefault() }).SingleOrDefaultAsync();
        if (found is null) return null;
        found.Parcel.Weight = found.Load;
        return found.Parcel;
    }
    public async Task EachProjected(int id)
    {
        Spec.Modifies(ObjSet.Any<Parcel>());
        var rows = await db.Parcels.Select(x => new { Parcel = x, Load = db.Depots.Where(d => d.Id == x.DepotId).Select(d => d.Load).SingleOrDefault() }).ToListAsync();
        foreach (var row in rows) row.Parcel.Weight = row.Load;
    }
    public async Task Found(int id) { Spec.Modifies(ObjSet.Any<Parcel>()); var p = await db.Set<Parcel>().FindAsync(id) ?? throw new InvalidOperationException(); p.Weight = 1; }
    public async Task Copied(Parcel from)
    {
        Spec.Modifies(ObjSet.Any<Parcel>());
        var p = await db.Set<Parcel>().FindAsync(from.Id) ?? throw new InvalidOperationException();
        db.Entry(p).CurrentValues.SetValues(from);
    }
    public async Task OtherRows(int id) { Spec.Modifies(ObjSet.Any<Parcel>()); var d = await db.Depots.FirstOrDefaultAsync(x => x.Id == id); if (d != null) d.Load = 1; }
}
public static class Uses
{
    public static async Task DepotKept(IParcels ps) { var d = new Depot { Load = 3 }; await ps.GetAsync(1); await ps.EmptyAsync(1); Spec.Assert(d.Load == 3); }
    public static async Task ParcelForgotten(IParcels ps, Parcel p) { Spec.Requires(p.Weight == 3); await ps.GetAsync(1); Spec.Assert(p.Weight == 3); }
}");
            foreach (var m in new[] { "Parcels.GetAsync", "Parcels.EmptyAsync", "Parcels.Filled", "Parcels.Projected", "Parcels.EachProjected", "Parcels.Found", "Parcels.Copied", "Uses.DepotKept" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m) + m);
            }
            Assert.Equal(new[] { "CSV1017" }, r.Errors("Parcels.OtherRows"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Uses.ParcelForgotten"));
        }
    }
}
