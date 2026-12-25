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
    }
}
