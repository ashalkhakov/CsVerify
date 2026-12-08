// Written for this repository: an entity's invariant broken, one planted bug in each method.
using System.Linq;
using System.Threading.Tasks;
using CsVerify;
using Microsoft.EntityFrameworkCore;

namespace EfCouponBugs
{
    /// <summary>A coupon is used by someone at some time, or by no one at none.</summary>
    public sealed class Coupon
    {
        public int Id { get; set; }
        public string? UsedBy { get; set; }
        /// <summary>In ticks; 0 while it isn't used.</summary>
        public long UsedAt { get; set; }

        [Invariant, Pure]
        public bool Valid() => (UsedBy == null) == (UsedAt == 0);

        public void Use(string by, long at)
        {
            Spec.Requires(Valid() && at != 0);
            Spec.Modifies(ObjSet.Of(this));
            Spec.Ensures(Valid());
            UsedBy = by;
            UsedAt = at;
        }
    }

    public sealed class CouponContext : DbContext
    {
        public DbSet<Coupon> Coupons => Set<Coupon>();
    }

    public static class CouponBugs
    {
        /// <summary>Half an update: the user set, the time left at none. The save would write a row that breaks the invariant.</summary>
        public static async Task HalfUsed(int id, string by)
        {
            using var db = new CouponContext();
            var c = await db.Coupons.FirstOrDefaultAsync(x => x.Id == id);
            if (c == null)
            {
                return;
            }
            c.UsedBy = by;
            await db.SaveChangesAsync();
        }

        /// <summary>A new one built wrong, and added.</summary>
        public static void AddedWrong(CouponContext db, string by)
        {
            db.Coupons.Add(new Coupon { UsedBy = by });
            db.SaveChanges();
        }

        /// <summary>A context handed in may hold the coupon as other code left it: nothing says it is valid.</summary>
        public static async Task UsedOfAny(CouponContext db, int id, string by, long at)
        {
            Spec.Requires(at != 0);
            var c = await db.Coupons.FirstOrDefaultAsync(x => x.Id == id);
            if (c == null)
            {
                return;
            }
            c.Use(by, at);
            await db.SaveChangesAsync();
        }

        /// <summary>A bulk update of a column the invariant reads: no save proves its rows valid.</summary>
        public static async Task<int> Expire(long before) =>
            await new CouponContext().Coupons.Where(x => x.UsedAt < before).ExecuteUpdateAsync(s => s.SetProperty(x => x.UsedAt, 0L));
    }
}
