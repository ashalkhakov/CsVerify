// Written for this repository: an entity's invariant. The database is trusted code, so a row a query reads holds the
// invariant and every entity a save writes is proved to; the code between says Valid() where it needs it.
using System.Collections.Generic;
using System.Linq;
using System.Threading.Tasks;
using CsVerify;
using CsVerify.Ef;
using Microsoft.EntityFrameworkCore;

namespace EfVouchers
{
    /// <summary>A voucher is redeemed by someone at some time, or by no one at none.</summary>
    public sealed class Voucher
    {
        public int Id { get; set; }
        public int Amount { get; private set; }
        public string? RedeemedBy { get; private set; }
        /// <summary>In ticks; 0 while it isn't redeemed.</summary>
        public long RedeemedAt { get; private set; }
        public string Note { get; set; } = "";

        [Invariant, Pure]
        public bool Valid() => Amount >= 0 && (RedeemedBy == null) == (RedeemedAt == 0);

        public Voucher(int amount)
        {
            Spec.Requires(amount >= 0);
            Spec.Ensures(Valid() && Amount == amount && RedeemedBy == null);
            Amount = amount;
        }

        public void Redeem(string by, long at)
        {
            Spec.Requires(Valid() && at != 0);
            Spec.Modifies(ObjSet.Of(this));
            Spec.Ensures(Valid() && RedeemedBy == by);
            RedeemedBy = by;
            RedeemedAt = at;
        }

        public void Reopen()
        {
            Spec.Requires(Valid());
            Spec.Modifies(ObjSet.Of(this));
            Spec.Ensures(Valid() && RedeemedBy == null);
            RedeemedBy = null;
            RedeemedAt = 0;
        }
    }

    public sealed class VoucherContext : DbContext
    {
        public DbSet<Voucher> Vouchers => Set<Voucher>();
    }

    public static class Vouchers
    {
        /// <summary>A new one, added and saved: its constructor made it valid.</summary>
        public static async Task Issue(int amount)
        {
            Spec.Requires(amount >= 0);
            using var db = new VoucherContext();
            db.Vouchers.Add(new Voucher(amount));
            await db.SaveChangesAsync();
        }

        /// <summary>
        /// The row the query reads is valid, which is Redeem's precondition; what the save writes is valid, which is
        /// its postcondition.
        /// </summary>
        public static async Task<bool> Redeem(int id, string by, long at)
        {
            Spec.Requires(at != 0);
            using var db = new VoucherContext();
            var v = await db.Vouchers.FirstOrDefaultAsync(x => x.Id == id);
            if (v == null || v.RedeemedBy != null)
            {
                return false;
            }
            v.Redeem(by, at);
            await db.SaveChangesAsync();
            return true;
        }

        /// <summary>
        /// A context handed in may track anything, as the program left it: its caller says it tracks no voucher, so
        /// the row read is the database's.
        /// </summary>
        public static async Task Reopen(VoucherContext db, int id)
        {
            Spec.Requires(!db.Tracks<Voucher>(x => true));
            var v = await db.Vouchers.FirstOrDefaultAsync(x => x.Id == id);
            if (v == null)
            {
                return;
            }
            v.Reopen();
            await db.SaveChangesAsync();
        }

        /// <summary>
        /// Many rows changed in a loop, then saved: the loop keeps every row valid (what each Reopen needs) and
        /// nothing the context tracks broken (what the save needs).
        /// </summary>
        public static async Task<int> ReopenAll(int amount)
        {
            using var db = new VoucherContext();
            List<Voucher> vs = await db.Vouchers.Where(x => x.Amount == amount).ToListAsync();
            foreach (var v in vs)
            {
                Spec.Invariant(Spec.Forall(0, vs.Count, k => vs[k].Valid()));
                Spec.Invariant(!db.Tracks<Voucher>(x => !x.Valid()));
                v.Reopen();
            }
            await db.SaveChangesAsync();
            return vs.Count;
        }

        /// <summary>A bulk update of a column no invariant reads: the rows stay valid, whichever they are.</summary>
        public static async Task<int> Annotate(int amount, string note)
        {
            using var db = new VoucherContext();
            return await db.Vouchers.Where(x => x.Amount == amount).ExecuteUpdateAsync(s => s.SetProperty(x => x.Note, note));
        }
    }
}
