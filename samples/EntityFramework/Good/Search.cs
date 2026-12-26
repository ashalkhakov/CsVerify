// Written for this repository, to show queries built in steps: extended only where a filter was asked for, one of two,
// kept and run twice, and returned by a method that branches. What every path does is known of the rows; what a
// contract says beyond that is asked for in the last step, which every path goes through.
using System.Collections.Generic;
using System.Linq;
using System.Threading;
using System.Threading.Tasks;
using CsVerify;
using Microsoft.EntityFrameworkCore;

namespace EfSearchSample
{
    public sealed class Book
    {
        public int Id { get; set; }
        public string Title { get; set; } = "";
        public int Price { get; set; }
        public int Stock { get; set; }
        public bool IsWithdrawn { get; set; }
        public int AuthorId { get; set; }
        public Author? Author { get; set; }
    }

    public sealed class Author
    {
        public int Id { get; set; }
        public string Name { get; set; } = "";
        public List<Book> Books { get; set; } = new List<Book>();
    }

    public sealed class CatalogueContext : DbContext
    {
        public CatalogueContext(DbContextOptions<CatalogueContext> options) : base(options) { }
        public DbSet<Book> Books => Set<Book>();
        public DbSet<Author> Authors => Set<Author>();
        protected override void OnModelCreating(ModelBuilder b) => b.Entity<Book>().HasQueryFilter(x => !x.IsWithdrawn);
    }

    public sealed class Catalogue(CatalogueContext db)
    {
        /// <summary>
        /// A search: each filter is applied only where it was asked for. Withdrawn books are never among the results,
        /// whichever were, as every path keeps the entity's filter; and a page is the same each time, ordered by a key last.
        /// </summary>
        public async Task<List<Book>> Search(string? title, int? author, int page, CancellationToken ct)
        {
            Spec.Requires(0 <= page && page < 100000);
            Spec.Ensures<List<Book>>(r => r.Count <= 20 && Spec.Forall(0, r.Count, i => !r[i].IsWithdrawn));
            var q = db.Books.AsNoTracking();
            if (title != null) q = q.Where(b => b.Title == title);
            if (author != null) q = q.Where(b => b.AuthorId == author);
            return await q.OrderBy(b => b.Price).ThenBy(b => b.Id).Skip(page * 20).Take(20).ToListAsync(ct);
        }

        /// <summary>Books in stock: what the contract says of every row is asked for last, on every path.</summary>
        public async Task<List<Book>> InStock(int? below, CancellationToken ct)
        {
            Spec.Ensures<List<Book>>(r => Spec.Forall(0, r.Count, i => r[i].Stock > 0 && !r[i].IsWithdrawn));
            var q = db.Books.AsNoTracking();
            if (below != null) q = q.Where(b => b.Price < below);
            return await q.Where(b => b.Stock > 0).ToListAsync(ct);
        }

        /// <summary>One of two queries: withdrawn books too, for the staff. By its key, at most one row matches in either.</summary>
        public async Task<Book?> Find(int id, bool staff, CancellationToken ct)
        {
            Spec.Ensures<Book?>(r => r == null || r.Id == id);
            var books = staff ? db.Books.IgnoreQueryFilters() : db.Books;
            return await books.AsNoTracking().SingleOrDefaultAsync(b => b.Id == id, ct);
        }

        /// <summary>A query nothing reassigns is known in full, and may run more than once: here to count, then for a page.</summary>
        public async Task<(List<Book> Page, int Total)> ByAuthor(int author, CancellationToken ct)
        {
            Spec.Ensures<(List<Book> Page, int Total)>(r => r.Total >= 0 && Spec.Forall(0, r.Page.Count, i => r.Page[i].AuthorId == author));
            var q = db.Books.AsNoTracking().Where(b => b.AuthorId == author);
            var total = await q.CountAsync(ct);
            var page = await q.OrderBy(b => b.Id).Take(20).ToListAsync(ct);
            return (page, total);
        }

        /// <summary>The books a reader may see: a method that branches gives one query or another of the same table.</summary>
        private IQueryable<Book> Visible(int? author)
        {
            if (author == null) return db.Books;
            return db.Authors.Where(a => a.Id == author).SelectMany(a => a.Books);
        }

        /// <summary>Takes a copy of a book from the shelf: the row is tracked, as it is on each path, so changing it and saving writes it.</summary>
        public async Task<bool> Take(int id, int? author, CancellationToken ct)
        {
            var book = await Visible(author).SingleOrDefaultAsync(b => b.Id == id, ct);
            if (book == null || book.Stock <= 0) return false;
            book.Stock--;
            await db.SaveChangesAsync(ct);
            return true;
        }
    }
}
