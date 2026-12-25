// Written for this repository: queries built in steps, one planted bug in each method.
using System.Collections.Generic;
using System.Linq;
using System.Threading.Tasks;
using CsVerify;
using Microsoft.EntityFrameworkCore;

namespace EfSearchBugs
{
    public sealed class Title
    {
        public int Id { get; set; }
        public int Price { get; set; }
        public int Stock { get; set; }
        public bool IsWithdrawn { get; set; }
    }

    public sealed class TitleContext : DbContext
    {
        public DbSet<Title> Titles => Set<Title>();
        protected override void OnModelCreating(ModelBuilder b) => b.Entity<Title>().HasQueryFilter(t => !t.IsWithdrawn);
    }

    public sealed class SearchBugs(TitleContext db)
    {
        /// <summary>Promises every row is in stock, but filters by it only where asked.</summary>
        public async Task<List<Title>> InStock(bool available)
        {
            Spec.Ensures<List<Title>>(r => Spec.Forall(0, r.Count, i => r[i].Stock > 0));
            var q = db.Titles.AsNoTracking();
            if (available) q = q.Where(t => t.Stock > 0);
            return await q.ToListAsync();
        }

        /// <summary>Promises no withdrawn title, but one of the two queries ignores the filter that drops them.</summary>
        public async Task<List<Title>> Listed(bool staff)
        {
            Spec.Ensures<List<Title>>(r => Spec.Forall(0, r.Count, i => !r[i].IsWithdrawn));
            var q = staff ? db.Titles.IgnoreQueryFilters() : db.Titles;
            return await q.AsNoTracking().ToListAsync();
        }

        /// <summary>The twenty cheapest, by price alone: of the titles at the last price, which are among them is up to the database.</summary>
        public async Task<List<Title>> Cheapest(int? from)
        {
            var q = db.Titles.AsNoTracking();
            if (from != null) q = q.Where(t => t.Price >= from);
            return await q.OrderBy(t => t.Price).Take(20).ToListAsync();
        }

        [Pure] private static bool Cheap(Title t) => t.Price < 5;

        /// <summary>A method of the program in one step's condition: EF throws, but only when that filter is asked for.</summary>
        public async Task<int> Bargains(bool cheap)
        {
            var q = db.Titles.AsNoTracking();
            if (cheap) q = q.Where(t => Cheap(t));
            return await q.CountAsync();
        }

        /// <summary>No query at all where neither kind was chosen.</summary>
        public async Task<int> Chosen(bool available, bool soldOut)
        {
            IQueryable<Title>? q = null;
            if (available) q = db.Titles.Where(t => t.Stock > 0);
            if (soldOut) q = db.Titles.Where(t => t.Stock == 0);
            return await q!.CountAsync();
        }
    }
}
