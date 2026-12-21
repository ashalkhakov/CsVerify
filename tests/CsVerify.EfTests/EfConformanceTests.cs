using System;
using System.Collections.Generic;
using System.ComponentModel.DataAnnotations;
using System.Linq;
using System.Threading.Tasks;
using Microsoft.Data.Sqlite;
using Microsoft.EntityFrameworkCore;
using Testcontainers.MsSql;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// What the verifier's model of Entity Framework Core says (StaticChecks.EntityFramework, .EfTracker), checked
    /// against EF itself: each rule the model reports or relies on, shown to be EF's behaviour, on SQLite and on SQL
    /// Server. Where the two differ (collation, arithmetic, asynchronous commands), each test says what each does; the
    /// model claims only what holds of both.
    /// </summary>
    public abstract class EfConformanceTests : IDisposable
    {
        public sealed class Customer
        {
            public int Id { get; set; }
            public string Email { get; set; } = "";
            public string Name { get; set; } = "";
            public List<Order> Orders { get; set; } = new List<Order>();
            public Address Address { get; set; } = new Address();
            public HashSet<Note> Notes { get; set; } = new HashSet<Note>();
            public string Display => Name + " <" + Email + ">";
        }

        public sealed class Note
        {
            public int Id { get; set; }
            public int CustomerId { get; set; }
            public string Text { get; set; } = "";
            public bool Pinned { get; set; }
        }

        public sealed class Address
        {
            public string City { get; set; } = "";
        }

        public sealed class Order
        {
            public int Id { get; set; }
            public int CustomerId { get; set; }
            public Customer? Customer { get; set; }
            public int Total { get; set; }
            public bool IsDeleted { get; set; }
            public int? Rating { get; set; }
            public List<Line> Lines { get; set; } = new List<Line>();
            [ConcurrencyCheck] public int Updated { get; set; }
        }

        public abstract class Animal
        {
            public int Id { get; set; }
            public string Name { get; set; } = "";
            public bool Gone { get; set; }
        }

        public sealed class Dog : Animal { public int Barks { get; set; } }

        public sealed class Cat : Animal { public int Lives { get; set; } }

        public sealed class Line
        {
            public int OrderId { get; set; }
            public int No { get; set; }
            public int Qty { get; set; }
        }

        public sealed class Badge
        {
            public int Id { get; set; }
            public int Serial { get; set; }
        }

        public sealed class Ticket
        {
            public int Id { get; set; }
            public Guid Code { get; set; }
        }

        public sealed class Stamp
        {
            public int Id { get; set; }
            public int No { get; set; }
        }

        public sealed class Parcel
        {
            public Guid Id { get; set; }
            public int Weight { get; set; }
        }

        public sealed class Shop : DbContext
        {
            private readonly Action<DbContextOptionsBuilder> _configure;
            public Shop(Action<DbContextOptionsBuilder> configure) { _configure = configure; }
            public DbSet<Customer> Customers => Set<Customer>();
            public DbSet<Order> Orders => Set<Order>();
            public DbSet<Line> Lines => Set<Line>();
            public DbSet<Animal> Animals => Set<Animal>();
            public DbSet<Note> Notes => Set<Note>();
            protected override void OnConfiguring(DbContextOptionsBuilder o) => _configure(o);
            protected override void OnModelCreating(ModelBuilder b)
            {
                b.Entity<Customer>().HasIndex(c => c.Email).IsUnique();
                b.Entity<Customer>().OwnsOne(c => c.Address);
                b.Entity<Order>().HasQueryFilter(o => !o.IsDeleted);
                b.Entity<Note>().HasIndex(n => n.CustomerId).IsUnique().HasFilter("[Pinned] = 1");
                b.Entity<Line>().HasKey(l => new { l.OrderId, l.No });
                b.Entity<Dog>();
                b.Entity<Cat>();
                b.Entity<Animal>().HasQueryFilter(a => !a.Gone).HasIndex(a => a.Name).IsUnique();
                b.Entity<Badge>().HasAlternateKey(x => x.Serial);
                b.Entity<Ticket>().HasAlternateKey(x => x.Code);
                b.Entity<Ticket>().Property(x => x.Code).ValueGeneratedOnAdd();
                b.Entity<Stamp>().Property(x => x.Id).ValueGeneratedNever();
                b.Entity<Parcel>();
            }
        }

        /// <summary>How a context of this provider connects (to a database of this test's own).</summary>
        protected abstract void Configure(DbContextOptionsBuilder o);

        /// <summary>The same, with SQL's null semantics (UseRelationalNulls).</summary>
        protected abstract void ConfigureRelationalNulls(DbContextOptionsBuilder o);

        /// <summary>Does the provider's default collation ignore case and trailing spaces (SQL Server's does)?</summary>
        protected abstract bool CaseInsensitive { get; }

        /// <summary>Does it run commands asynchronously (so two can overlap)? SQLite's run synchronously.</summary>
        protected abstract bool TrulyAsync { get; }

        protected EfConformanceTests() { }

        /// <summary>The database made and filled (called by each provider's constructor).</summary>
        protected void Seed()
        {
            using var db = New();
            db.Database.EnsureDeleted();
            db.Database.EnsureCreated();
            var ann = new Customer { Email = "ann@example.com", Name = "Ann", Address = new Address { City = "Oslo" } };
            var bob = new Customer { Email = "bob@example.com", Name = "Bob" };
            db.Customers.AddRange(ann, bob, new Customer { Email = "ann2@example.com", Name = "Ann" });
            db.Orders.AddRange(new Order { Customer = ann, Total = 10, Rating = 3 }, new Order { Customer = ann, Total = 50, Rating = 5 },
                               new Order { Customer = bob, Total = 70 }, new Order { Customer = bob, Total = 90, IsDeleted = true });
            db.SaveChanges();
            db.Lines.AddRange(new Line { OrderId = 1, No = 2, Qty = 5 }, new Line { OrderId = 2, No = 1, Qty = 7 });
            db.Notes.AddRange(new Note { CustomerId = 1, Text = "a", Pinned = true }, new Note { CustomerId = 1, Text = "b" }, new Note { CustomerId = 2, Text = "c" });
            db.Animals.AddRange(new Dog { Name = "Rex", Barks = 3 }, new Cat { Name = "Tom", Lives = 9 }, new Dog { Name = "Old", Gone = true });
            db.SaveChanges();
        }

        public virtual void Dispose() { }

        protected Shop New() => new Shop(Configure);

        // ---- queries ----

        [Fact]
        public void Rows_PassTheirPredicateAndTheQueryFilter()
        {
            using var db = New();
            var rows = db.Orders.AsNoTracking().Where(o => o.Total > 20).ToList();
            Assert.All(rows, o => Assert.True(o.Total > 20 && !o.IsDeleted));
            Assert.Contains(db.Orders.AsNoTracking().IgnoreQueryFilters().ToList(), o => o.IsDeleted);
        }

        [Fact]
        public void Navigations_AreNullUnlessIncluded()
        {
            using var db = New();
            Assert.All(db.Orders.AsNoTracking().ToList(), o => Assert.Null(o.Customer));
            Assert.All(db.Orders.AsNoTracking().Include(o => o.Customer).ToList(), o => Assert.NotNull(o.Customer));
        }

        [Fact]
        public void Include_LoadsTheRowTheForeignKeyNames()
        {
            using var db = New();
            Assert.All(db.Orders.AsNoTracking().Include(o => o.Customer).ToList(), o => Assert.True(o.Customer != null && o.Customer.Id == o.CustomerId));
            Assert.All(db.Orders.Include(o => o.Customer).ToList(), o => Assert.True(o.Customer != null && o.Customer.Id == o.CustomerId));
        }

        [Fact]
        public void Include_ACollection_LoadsTheRowsWithThisKey_ThroughTheQueryFilter()
        {
            using var db = New();
            var customers = db.Customers.AsNoTracking().Include(c => c.Orders).ToList();
            Assert.All(customers, c => Assert.All(c.Orders, o => Assert.True(o.CustomerId == c.Id && !o.IsDeleted)));
            Assert.Contains(customers, c => c.Orders.Count == 2);
        }

        [Fact]
        public void Collections_NotIncluded_AreAsTheInitializerMadeThem()
        {
            using var db = New();
            Assert.All(db.Customers.AsNoTracking().ToList(), c => Assert.Empty(c.Orders));
        }

        [Fact]
        public void ThenInclude_LoadsTheNextLevel()
        {
            using var db = New();
            Assert.All(db.Orders.Include(o => o.Customer).ThenInclude(c => c!.Orders).ToList(),
                o => Assert.All(o.Customer!.Orders, p => Assert.True(p.CustomerId == o.CustomerId && !p.IsDeleted)));
        }

        [Fact]
        public void Include_ACycleWithoutTracking_Throws()
        {
            using var db = New();
            Assert.Throws<InvalidOperationException>(() => db.Orders.AsNoTracking().Include(o => o.Customer).ThenInclude(c => c!.Orders).ToList());
            db.Orders.AsNoTrackingWithIdentityResolution().Include(o => o.Customer).ThenInclude(c => c!.Orders).ToList();
        }

        [Fact]
        public void Owned_IsLoadedWithoutInclude()
        {
            using var db = New();
            Assert.All(db.Customers.AsNoTracking().ToList(), c => Assert.NotNull(c.Address));
            Assert.Contains(db.Customers.AsNoTracking().ToList(), c => c.Address.City == "Oslo");
        }

        [Fact]
        public void Contains_OfStrings_ComparesByCollation()
        {
            using var db = New();
            var names = new List<string> { "ANN" };
            Assert.Equal(CaseInsensitive ? 2 : 0, db.Customers.Count(c => names.Contains(c.Name)));
        }

        // ---- operators that compare: on keys compared alike, LINQ to Objects' result, in some order ----

        [Fact]
        public void GroupBy_WithAnAggregate_IsLinqs()
        {
            using var db = New();
            var orders = db.Orders.AsNoTracking().ToList();
            Assert.Equal(Sorted(orders.GroupBy(o => o.CustomerId).Select(g => (g.Key, g.Count(), g.Sum(o => o.Total)))),
                         Sorted(db.Orders.GroupBy(o => o.CustomerId).Select(g => new { g.Key, N = g.Count(), T = g.Sum(o => o.Total) }).ToList().Select(x => (x.Key, x.N, x.T))));
        }

        [Fact]
        public void GroupBy_AsTheLastOperator_IsLinqs()
        {
            using var db = New();
            var orders = db.Orders.AsNoTracking().ToList();
            Assert.Equal(Sorted(orders.GroupBy(o => o.CustomerId).Select(g => (g.Key, string.Join(",", g.Select(o => o.Id).OrderBy(i => i))))),
                         Sorted(db.Orders.AsNoTracking().GroupBy(o => o.CustomerId).ToList().Select(g => (g.Key, string.Join(",", g.Select(o => o.Id).OrderBy(i => i))))));
        }

        [Fact]
        public void DistinctAndSetOperators_OnKeys_AreLinqs()
        {
            using var db = New();
            var ids = db.Orders.AsNoTracking().Select(o => o.CustomerId).ToList();
            var cs = db.Customers.AsNoTracking().Select(c => c.Id).ToList();
            Assert.Equal(Sorted(ids.Distinct()), Sorted(db.Orders.Select(o => o.CustomerId).Distinct().ToList()));
            Assert.Equal(Sorted(ids.Union(cs)), Sorted(db.Orders.Select(o => o.CustomerId).Union(db.Customers.Select(c => c.Id)).ToList()));
            Assert.Equal(Sorted(cs.Intersect(ids)), Sorted(db.Customers.Select(c => c.Id).Intersect(db.Orders.Select(o => o.CustomerId)).ToList()));
            Assert.Equal(Sorted(cs.Except(ids)), Sorted(db.Customers.Select(c => c.Id).Except(db.Orders.Select(o => o.CustomerId)).ToList()));
            Assert.Equal(cs.Contains(2), db.Customers.Select(c => c.Id).Contains(2));
        }

        [Fact]
        public void GroupJoin_IsLinqs_AndAsALeftJoin_Too()
        {
            using var db = New();
            var orders = db.Orders.AsNoTracking().ToList();
            var customers = db.Customers.AsNoTracking().ToList();
            Assert.Equal(Sorted(customers.GroupJoin(orders, c => c.Id, o => o.CustomerId, (c, os) => (c.Id, os.Count()))),
                         Sorted(db.Customers.GroupJoin(db.Orders, c => c.Id, o => o.CustomerId, (c, os) => new { c.Id, N = os.Count() }).ToList().Select(x => (x.Id, x.N))));
            var left = (from c in db.Customers join o in db.Orders on c.Id equals o.CustomerId into os from o in os.DefaultIfEmpty() select new { c.Id, O = o == null ? -1 : o.Id }).ToList();
            Assert.Contains(left, x => x.O == -1);
        }

        [Fact]
        public void ThenInclude_WithoutTracking_LoadsEachLevel_AndFixesUpTheInverse()
        {
            using var db = New();
            var cs = db.Customers.AsNoTracking().Include(c => c.Orders).ToList();
            // (the inverse of an included collection is set: the row it hangs from)
            Assert.All(cs, c => Assert.All(c.Orders, o => Assert.Same(c, o.Customer)));
            var lines = db.Orders.AsNoTracking().Include(o => o.Customer).ThenInclude(c => c!.Address).ToList();
            Assert.All(lines, o => Assert.True(o.Customer != null && o.Customer.Id == o.CustomerId));
        }

        [Fact]
        public void Include_AHashSet_HoldsTheRowsWithThisKey_AndNotIncludedIsEmpty()
        {
            using var db = New();
            var cs = db.Customers.AsNoTracking().Include(c => c.Notes).ToList();
            Assert.All(cs, c => Assert.All(c.Notes, n => Assert.Equal(c.Id, n.CustomerId)));
            Assert.Contains(cs, c => c.Notes.Count == 2);
            Assert.All(db.Customers.AsNoTracking().ToList(), c => Assert.Empty(c.Notes));
        }

        [Fact]
        public void Include_ACollection_HoldsNoTwoRowsAlikeByAKey_NorByAFilteredUniqueIndex()
        {
            // (the index, a key among the rows its filter keeps: a second pinned note of a customer is refused, another
            // that isn't pinned is not)
            using (var first = New())
            {
                first.Notes.Add(new Note { CustomerId = 1, Text = "d", Pinned = true });
                Assert.Throws<DbUpdateException>(() => first.SaveChanges());
            }
            using var db = New();
            db.Notes.Add(new Note { CustomerId = 1, Text = "e" });
            db.SaveChanges();
            var cs = db.Customers.AsNoTracking().Include(c => c.Notes).ToList();
            Assert.Contains(cs, c => c.Notes.Count == 3);
            Assert.All(cs, c => Assert.True(c.Notes.Count(n => n.Pinned) <= 1 && c.Notes.Select(n => n.Id).Distinct().Count() == c.Notes.Count));
            var split = db.Customers.AsNoTracking().Include(c => c.Notes).AsSplitQuery().ToList();
            Assert.All(split, c => Assert.True(c.Notes.Count(n => n.Pinned) <= 1 && c.Notes.Select(n => n.Id).Distinct().Count() == c.Notes.Count));
        }

        [Fact]
        public void Include_ACollectionWithoutAnInverse_ByTheConventionsKey()
        {
            using var db = New();
            var orders = db.Orders.AsNoTracking().Include(o => o.Lines).ToList();
            Assert.All(orders, o => Assert.All(o.Lines, l => Assert.Equal(o.Id, l.OrderId)));
            Assert.Contains(orders, o => o.Lines.Count == 1);
        }

        [Fact]
        public void Tracked_Include_IsTheRowTheForeignKeyNames()
        {
            using var db = New();
            Assert.All(db.Orders.Include(o => o.Customer).ToList(), o => Assert.True(o.Customer != null && o.Customer.Id == o.CustomerId));
            var cs = db.Customers.Include(c => c.Orders).ToList();
            Assert.All(cs, c => Assert.All(c.Orders, o => Assert.Equal(c.Id, o.CustomerId)));
        }

        [Fact]
        public void Tracked_OnANewContext_ThenInclude_IsEachLevelsRows_ThroughTheFilters()
        {
            using var db = New();
            var orders = db.Orders.Include(o => o.Customer).ThenInclude(c => c!.Orders).ToList();
            Assert.All(orders, o => Assert.All(o.Customer!.Orders, p => Assert.True(p.CustomerId == o.CustomerId && !p.IsDeleted)));
            Assert.Contains(orders, o => o.Customer!.Orders.Count == 2);
        }

        [Fact]
        public void Tracked_NavigationsAreFixedUp_FromWhatTheContextTracks()
        {
            using var db = New();
            db.Customers.ToList();
            Assert.All(db.Orders.ToList(), o => Assert.True(o.Customer != null && o.Customer.Id == o.CustomerId));
        }

        [Fact]
        public void Single_OnTwoMatchingRows_Throws()
        {
            using var db = New();
            Assert.Throws<InvalidOperationException>(() => db.Customers.AsNoTracking().SingleOrDefault(c => c.Name == "Ann"));
            Assert.NotNull(db.Customers.AsNoTracking().SingleOrDefault(c => c.Email == "ann@example.com"));
        }

        [Fact]
        public void UniqueIndex_RefusesASecondRow()
        {
            using var db = New();
            db.Customers.Add(new Customer { Email = "ann@example.com", Name = "Another" });
            Assert.Throws<DbUpdateException>(() => db.SaveChanges());
        }

        [Fact]
        public void Translation_AProgramMethodOfARow_Throws()
        {
            using var db = New();
            Assert.Throws<InvalidOperationException>(() => db.Orders.Count(o => Big(o)));
            Assert.Throws<InvalidOperationException>(() => db.Customers.Count(c => c.Display.Length > 3));
        }

        private static bool Big(Order o) => o.Total > 40;

        [Fact]
        public void Translation_WhatTheModelAccepts_Translates()
        {
            using var db = New();
            var ids = new List<int> { 1, 2 };
            int limit = Limit(10);
            Assert.True(db.Customers.Count(c => c.Name.StartsWith("A") && ids.Contains(c.Id)) >= 0);
            Assert.True(db.Customers.Count(c => c.Name.ToUpper() == "ANN" || c.Email.Contains("@") || c.Name.Length > 2) >= 0);
            Assert.True(db.Orders.Count(o => Math.Abs(o.Total - limit) > 3 && o.Total > Limit(1)) >= 0);
        }

        private static int Limit(int x) => x * 2;

        // ---- the change tracker ----

        [Fact]
        public void TrackingQuery_GivesTheTrackedInstance_WithItsValues()
        {
            using var db = New();
            var first = db.Orders.Single(o => o.Total == 10);
            first.Total = 11; // (in memory only)
            var again = db.Orders.Single(o => o.Id == first.Id);
            Assert.Same(first, again);
            Assert.Equal(11, again.Total);
            // so a tracking query's rows needn't pass its predicate: a tracked one keeps its own values
            Assert.Contains(db.Orders.Where(o => o.Total == 10).ToList(), o => o.Total == 11);
        }

        [Fact]
        public void Local_IsWhatTheContextTracks_ButWhatItDeletes()
        {
            using var db = New();
            Assert.Empty(db.Orders.Local);
            db.Orders.AsNoTracking().ToList();
            Assert.Empty(db.Orders.Local); // (rows read without tracking aren't tracked)
            var read = db.Orders.OrderBy(o => o.Id).ToList();
            var added = new Order { CustomerId = read[0].CustomerId, Total = 1 };
            db.Orders.Add(added);
            read[1].Total = 7;
            db.Orders.Remove(read[2]);
            Assert.Equal(new[] { read[0], read[1], added }.OrderBy(o => o.Total), db.Orders.Local.OrderBy(o => o.Total));
            Assert.Equal(EntityState.Modified, db.Entry(read[1]).State);
        }

        [Fact]
        public void TheTracker_HoldsOneInstanceOfAKey_AndOfAnAlternateKey()
        {
            // (a second instance with an alternate key's value isn't tracked: EF throws, as for the key's)
            using (var db = New())
            {
                db.Add(new Badge { Serial = 7 });
                Assert.Throws<InvalidOperationException>(() => db.Add(new Badge { Serial = 7 }));
            }
            using (var db = New())
            {
                db.Attach(new Badge { Id = 5, Serial = 7 });
                Assert.Throws<InvalidOperationException>(() => db.Attach(new Badge { Id = 6, Serial = 7 }));
            }
            using (var db = New())
            {
                db.Attach(new Badge { Id = 5, Serial = 7 });
                Assert.Throws<InvalidOperationException>(() => db.Attach(new Badge { Id = 5, Serial = 8 }));
            }
            // (an added entity's alternate key changed to a tracked one's: EF throws where it detects the change, which
            // reading Local does)
            using (var db = New())
            {
                db.Add(new Badge { Serial = 7 });
                var other = new Badge { Serial = 8 };
                db.Add(other);
                other.Serial = 7;
                Assert.Throws<InvalidOperationException>(() => db.Set<Badge>().Local.Count);
            }
            using (var db = New())
            {
                // (keys the database is to generate are all unset in what is added)
                db.AddRange(new Badge { Serial = 1 }, new Badge { Serial = 2 });
                Assert.Equal(new[] { 0, 0 }, db.Set<Badge>().Local.Select(x => x.Id));
                // (a unique index is the database's to check, when the context saves: two tracked share its value)
                db.AddRange(new Customer { Email = "twice@example.com" }, new Customer { Email = "twice@example.com" });
                Assert.Equal(2, db.Customers.Local.Count(c => c.Email == "twice@example.com"));
            }
        }

        [Fact]
        public void TheTracker_GivesAGeneratedKeyLeftUnsetItsValue()
        {
            // (an alternate key EF generates, left at its default: each entity EF starts tracking gets a value of its
            // own, so none is a second instance of another's; the database's values are there after the save)
            using (var db = New())
            {
                db.AddRange(new Ticket(), new Ticket());
                db.Add(new Ticket());
                Assert.Equal(3, db.Set<Ticket>().Local.Count);
                db.SaveChanges();
                Assert.DoesNotContain(0, db.Set<Ticket>().Local.Select(t => t.Id));
                Assert.DoesNotContain(Guid.Empty, db.Set<Ticket>().Local.Select(t => t.Code));
                Assert.Equal(3, db.Set<Ticket>().Local.Select(t => t.Code).Distinct().Count());
            }
            // (attached with its key set, it isn't added, and its alternate key is generated all the same)
            using (var db = New())
            {
                db.Attach(new Ticket { Id = 50 });
                db.Attach(new Ticket { Id = 51 });
                db.Update(new Ticket { Id = 52 });
                Assert.Equal(3, db.Set<Ticket>().Local.Count);
            }
            // (the key itself is generated only where the entity is added: two set unchanged with it unset are two of 0)
            using (var db = New())
            {
                db.Entry(new Badge { Serial = 1 }).State = EntityState.Unchanged;
                Assert.Throws<InvalidOperationException>(() => db.Entry(new Badge { Serial = 2 }).State = EntityState.Unchanged);
            }
            // (a key configured as never generated is the program's: a second at 0 is a second instance)
            using (var db = New())
            {
                db.Add(new Stamp { No = 1 });
                Assert.Throws<InvalidOperationException>(() => db.Add(new Stamp { No = 2 }));
            }
        }

        [Fact]
        public void Find_ByACompositeKey_TakesItInTheKeysOrder()
        {
            using var db = New();
            Assert.Equal(5, db.Lines.Find(1, 2)!.Qty);
            Assert.Equal(7, db.Lines.Find(2, 1)!.Qty);
            Assert.Null(db.Lines.Find(1, 1));
        }

        [Fact]
        public void Inheritance_ADerivedSet_GivesItsType_ThroughTheRootsFilterAndIndex()
        {
            using var db = New();
            Assert.Equal(new[] { "Rex" }, db.Set<Dog>().Select(d => d.Name).ToList());
            Assert.Equal(2, db.Animals.Count());
            var rex = db.Set<Dog>().AsNoTracking().Single();
            Assert.Equal(rex.Id, db.Set<Dog>().Find(rex.Id)!.Id);
            Assert.Null(db.Set<Cat>().Find(rex.Id));
            db.Animals.Add(new Cat { Name = "Rex" });
            Assert.Throws<DbUpdateException>(() => db.SaveChanges());
        }

        [Fact]
        public void Attach_ASecondInstanceOfARow_Throws()
        {
            using var db = New();
            db.Attach(new Order { Id = 1 });
            Assert.Throws<InvalidOperationException>(() => db.Attach(new Order { Id = 1 }));
        }

        [Fact]
        public void Attach_WithAKeyNotSet_Adds()
        {
            using var db = New();
            Assert.Equal(EntityState.Added, db.Attach(new Order { Total = 1 }).State);
        }

        [Fact]
        public void Remove_OfOneNotTracked_NeedsItsKey()
        {
            // (Remove attaches what isn't tracked, as unchanged, then deletes it: with its generated key not set
            // there is no row it names, and EF throws; one added is no longer tracked, having no row to delete)
            using (var db = New())
            {
                Assert.Throws<InvalidOperationException>(() => db.Remove(new Order { Total = 1 }));
            }
            using (var db = New())
            {
                Assert.Equal(EntityState.Deleted, db.Remove(new Order { Id = 1 }).State);
                var added = db.Add(new Order { Total = 2 });
                db.Remove(added.Entity);
                Assert.Equal(EntityState.Detached, added.State);
            }
            // (the state set to Deleted attaches nothing first; a Guid key is generated where the entity is attached,
            // a value of its own, and so is an alternate key's)
            using (var db = New())
            {
                var entry = db.Entry(new Order { Total = 1 });
                entry.State = EntityState.Deleted;
                Assert.Equal(EntityState.Deleted, entry.State);
                var parcel = db.Remove(new Parcel { Weight = 1 });
                Assert.Equal(EntityState.Deleted, parcel.State);
                Assert.NotEqual(Guid.Empty, parcel.Entity.Id);
                Assert.NotEqual(Guid.Empty, db.Remove(new Ticket { Id = 60 }).Entity.Code);
            }
        }

        [Fact]
        public void Update_TakesTheGraph()
        {
            using var db = New();
            var order = db.Orders.AsNoTracking().Include(o => o.Customer).First(o => o.Total == 10);
            db.Update(order);
            Assert.Equal(EntityState.Modified, db.Entry(order.Customer!).State);
        }

        [Fact]
        public void Token_ChangedBeforeUpdate_FailsTheSave()
        {
            using (var db = New())
            {
                var order = db.Orders.AsNoTracking().First(o => o.Total == 50);
                order.Updated = 7;
                db.Update(order);
                Assert.Throws<DbUpdateConcurrencyException>(() => db.SaveChanges());
            }
            using (var db = New())
            {
                var order = db.Orders.AsNoTracking().First(o => o.Total == 50);
                db.Update(order);
                order.Updated = 7;
                db.SaveChanges();
            }
        }

        [Fact]
        public void ExecuteUpdate_LeavesTrackedCopiesAsTheyWere()
        {
            using var db = New();
            var order = db.Orders.Single(o => o.Total == 70);
            db.Orders.Where(o => o.Id == order.Id).ExecuteUpdate(s => s.SetProperty(o => o.Total, 0));
            Assert.Equal(70, order.Total);
            db.Entry(order).Reload();
            Assert.Equal(0, order.Total);
        }

        private sealed class OrderDto { public int Total { get; set; } public int? Rating { get; set; } public string Extra { get; set; } = "x"; }
        private class KeyDto { public int Id { get; set; } }

        [Fact]
        public void SetValues_SetsTheColumnsNamedAlike_AndRefusesAnotherKey()
        {
            using var db = New();
            var order = db.Orders.Single(o => o.Total == 70);
            var (customer, id) = (order.CustomerId, order.Id);
            db.Entry(order).CurrentValues.SetValues(new OrderDto { Total = 71, Rating = null });
            Assert.Equal((71, null, customer, id), (order.Total, order.Rating, order.CustomerId, order.Id));
            Assert.Equal(EntityState.Modified, db.Entry(order).State);
            Assert.Equal(70, (int)db.Entry(order).OriginalValues[nameof(Order.Total)]!);
            Assert.Equal(71, db.Entry(order).CurrentValues.GetValue<int>("Total"));
            db.Entry(order).CurrentValues["Total"] = 72;
            Assert.Equal(72, order.Total);
            db.Entry(order).CurrentValues.SetValues(new KeyDto { Id = id });
            Assert.Throws<InvalidOperationException>(() => db.Entry(order).CurrentValues.SetValues(new KeyDto { Id = id + 1000 }));
        }

        [Fact]
        public void ReferenceLoad_GivesTheRowTheKeyNames_Tracked_AndLinksTheOthers()
        {
            using var db = New();
            // (of one not tracked: a row not tracked either, since EF Core 8; before, it throws)
            var untracked = db.Orders.AsNoTracking().First();
            db.Entry(untracked).Reference(o => o.Customer).Load();
            Assert.Equal(untracked.CustomerId, untracked.Customer!.Id);
            Assert.Empty(db.ChangeTracker.Entries());
            var orders = db.Orders.ToList();
            Assert.All(orders, o => Assert.Null(o.Customer));
            var first = orders.First(o => orders.Count(p => p.CustomerId == o.CustomerId) == 2);
            db.Entry(first).Reference(o => o.Customer).Load();
            Assert.Equal(first.CustomerId, first.Customer!.Id);
            Assert.Equal(EntityState.Unchanged, db.Entry(first.Customer).State);
            Assert.Equal(2, first.Customer.Orders.Count);
            Assert.All(orders.Where(o => o.CustomerId == first.CustomerId), o => Assert.Same(first.Customer, o.Customer));
            Assert.All(orders.Where(o => o.CustomerId != first.CustomerId), o => Assert.Null(o.Customer));
        }

        /// <summary>What links a tracked entity's navigations, and what doesn't (NavigationsMayLink, Relinked).</summary>
        [Fact]
        public void WhatEfTracks_IsLinkedToWhatItTracked()
        {
            void Linked(bool links, Action<Shop, int> read)
            {
                using var db = New();
                var order = db.Orders.OrderBy(o => o.Id).First();
                Assert.Null(order.Customer);
                read(db, order.CustomerId);
                Assert.Equal(links, order.Customer != null);
                Assert.True(order.Customer == null || order.Customer.Id == order.CustomerId);
            }
            Linked(true, (db, id) => db.Customers.Single(c => c.Id == id));
            Linked(true, (db, id) => db.Customers.Find(id));
            Linked(true, (db, id) => db.Attach(new Customer { Id = id }));
            Linked(true, (db, id) => db.Entry(new Customer { Id = id }).State = EntityState.Unchanged);
            Linked(false, (db, id) => db.Customers.AsNoTracking().Single(c => c.Id == id));
            Linked(false, (db, id) => db.Customers.Select(c => c.Name).ToList());

            using var d = New();
            var customers = d.Customers.ToList();
            var moved = d.Orders.OrderBy(o => o.Id).First();
            var from = moved.Customer!;
            var to = customers.First(c => c.Id != moved.CustomerId);
            // (a key written links when EF detects it: Entry, or a save)
            moved.CustomerId = to.Id;
            Assert.Same(from, moved.Customer);
            _ = d.Entry(moved).State;
            Assert.Same(to, moved.Customer);
            Assert.Contains(moved, to.Orders);
            // (through the entry, at once)
            d.Entry(moved).Property(o => o.CustomerId).CurrentValue = from.Id;
            Assert.Same(from, moved.Customer);
            Assert.DoesNotContain(moved, to.Orders);
        }

        /// <summary>When EF sets a foreign key from the navigations (KeysMayFollow), and when it leaves it.</summary>
        [Fact]
        public void ForeignKeys_FollowTheNavigations_WhereEfDetectsThem()
        {
            using var db = New();
            var order = db.Orders.OrderBy(o => o.Id).First();
            int first = order.CustomerId;
            // (no navigation changed: a save leaves it, though the reference is null)
            order.Total++;
            order.Updated++;
            db.SaveChanges();
            Assert.Equal(first, order.CustomerId);
            var to = db.Customers.First(c => c.Id != first);
            order.Customer = to;
            Assert.Equal(first, order.CustomerId);
            _ = db.Entry(order).State;
            Assert.Equal(to.Id, order.CustomerId);
            // (into another's collection: its owner's entry, or a save, detects it; a query doesn't)
            var from = db.Customers.Single(c => c.Id == first);
            from.Orders.Add(order);
            db.Customers.ToList();
            Assert.Equal(to.Id, order.CustomerId);
            _ = db.Entry(from).State;
            Assert.Equal(first, order.CustomerId);
            Assert.Same(from, order.Customer);
            // (a local view detects changes as it is read)
            order.Customer = to;
            _ = db.Orders.Local.Count;
            Assert.Equal(to.Id, order.CustomerId);

            // (a graph: the new principal's key, once a save gives it)
            using var other = New();
            var added = new Order { Total = 1 };
            var customer = new Customer { Email = "graph@x", Name = "Graph" };
            customer.Orders.Add(added);
            other.Add(customer);
            other.SaveChanges();
            Assert.NotEqual(0, added.CustomerId);
            Assert.Equal(customer.Id, added.CustomerId);
            // (one attached with a reference of another key: the reference's)
            using var third = New();
            var attached = new Order { Id = added.Id, CustomerId = 1, Customer = new Customer { Id = customer.Id } };
            third.Attach(attached);
            Assert.Equal(customer.Id, attached.CustomerId);
        }

        [Fact]
        public void ExecuteUpdate_ThatOverflows_FailsOnSqlServerOnly()
        {
            using var db = New();
            Func<int> up = () => db.Orders.Where(o => o.Total == 70).ExecuteUpdate(s => s.SetProperty(o => o.Total, o => o.Total + 2147483647));
            if (CaseInsensitive)
            {
                Assert.ThrowsAny<Exception>(() => up());
                Assert.Equal(1, db.Orders.Count(o => o.Total == 70));
            }
            else
            {
                Assert.Equal(1, up());
                Assert.Equal(0, db.Orders.Count(o => o.Total == 70));
            }
        }

        // ---- transactions ----

        [Fact]
        public void BeginTransaction_WithOneOpen_Throws()
        {
            using var db = New();
            using var tx = db.Database.BeginTransaction();
            Assert.Throws<InvalidOperationException>(() => db.Database.BeginTransaction());
            Assert.NotNull(db.Database.CurrentTransaction);
        }

        [Fact]
        public void Rollback_LeavesTheTrackerAsIfSaved()
        {
            using var db = New();
            var tx = db.Database.BeginTransaction();
            var added = new Customer { Email = "new@example.com", Name = "New" };
            db.Customers.Add(added);
            db.SaveChanges();
            tx.Rollback();
            Assert.Equal(EntityState.Unchanged, db.Entry(added).State); // (the tracker says saved)
            using var other = New();
            Assert.False(other.Customers.Any(c => c.Email == "new@example.com")); // (the database says not)
        }

        [Fact]
        public void Commit_BeforeSaving_LeavesTheChangesOut()
        {
            using (var db = New())
            {
                using var tx = db.Database.BeginTransaction();
                db.Customers.Add(new Customer { Email = "late@example.com", Name = "Late" });
                tx.Commit();
            }
            using var other = New();
            Assert.False(other.Customers.Any(c => c.Email == "late@example.com"));
        }
        // ---- where SQLite and SQL Server differ ----

        // ---- joins: on a key the database and .NET compare alike, the pairs LINQ to Objects gives, in some order ----

        private static List<string> Sorted<T>(IEnumerable<T> rows) => rows.Select(r => r?.ToString() ?? "null").OrderBy(s => s, StringComparer.Ordinal).ToList();

        [Fact]
        public void Join_GivesThePairsWithEqualKeys()
        {
            using var db = New();
            var orders = db.Orders.AsNoTracking().ToList();
            var customers = db.Customers.AsNoTracking().ToList();
            Assert.Equal(Sorted(orders.Join(customers, o => o.CustomerId, c => c.Id, (o, c) => (o.Id, c.Id))),
                         Sorted(db.Orders.Join(db.Customers, o => o.CustomerId, c => c.Id, (o, c) => new { O = o.Id, C = c.Id }).ToList().Select(x => (x.O, x.C))));
        }

        [Fact]
        public void LeftJoin_AddsTheRowsThatMatchNone()
        {
            using var db = New();
            var orders = db.Orders.AsNoTracking().ToList();
            var customers = db.Customers.AsNoTracking().ToList();
            var left = db.Customers.LeftJoin(db.Orders, c => c.Id, o => o.CustomerId, (c, o) => new { C = c.Id, O = o == null ? -1 : o.Id }).ToList();
            Assert.Equal(Sorted(customers.LeftJoin(orders, c => c.Id, o => o.CustomerId, (c, o) => (c.Id, o == null ? -1 : o.Id))), Sorted(left.Select(x => (x.C, x.O))));
            Assert.Contains(left, x => x.O == -1); // (Ann's second account has no orders)
        }

        [Fact]
        public void RightJoin_FiltersTheLeftSideAfterTheJoin()
        {
            // EF Core applies the left side's query filter to the joined rows (WHERE NOT o.IsDeleted), which drops the
            // right side's rows that match none: the model doesn't read a RightJoin on a database
            using var db = New();
            var right = db.Orders.RightJoin(db.Customers, o => o.CustomerId, c => c.Id, (o, c) => new { O = o == null ? -1 : o.Id, C = c.Id }).ToList();
            Assert.DoesNotContain(right, x => x.O == -1);
            var unfiltered = db.Orders.IgnoreQueryFilters().RightJoin(db.Customers, o => o.CustomerId, c => c.Id, (o, c) => new { O = o == null ? -1 : o.Id, C = c.Id }).ToList();
            Assert.Contains(unfiltered, x => x.O == -1);
        }

        [Fact]
        public void Join_OnANullKey_MatchesNothing()
        {
            // as in LINQ to Objects, whose definition says so; the model reads only joins on keys that can't be null
            using var db = New();
            var orders = db.Orders.AsNoTracking().ToList();
            Assert.Equal(0, orders.Join(orders, a => (int?)null, b => (int?)null, (a, b) => a.Id).Count());
            Assert.Equal(0, db.Orders.Join(db.Orders, a => a.Total > 1000 ? a.Id : (int?)null, b => b.Total > 1000 ? b.Id : (int?)null, (a, b) => a.Id).Count());
        }

        // ---- nulls: by default, comparisons of nullable columns mean what they do in C#; with UseRelationalNulls, SQL's ----

        private static readonly System.Linq.Expressions.Expression<Func<Order, bool>>[] NullablePredicates =
        {
            o => o.Rating != 3, o => o.Rating == 3, o => !(o.Rating == 3), o => o.Rating > 3, o => !(o.Rating > 3), o => o.Rating <= 3,
            o => !(o.Rating > 3) && o.Total > 0, o => o.Rating == null || o.Rating < 4, o => !(o.Rating < 4 || o.Total > 60),
        };

        [Fact]
        public void Nulls_ByDefault_CompareAsInCSharp()
        {
            using var db = New();
            var orders = db.Orders.AsNoTracking().ToList();
            foreach (var p in NullablePredicates)
                Assert.True(orders.Count(p.Compile()) == db.Orders.Count(p), p.ToString());
        }

        [Fact]
        public void Nulls_Relational_DropRowsWhereAComparisonIsUnknown()
        {
            using var db = new Shop(ConfigureRelationalNulls);
            var orders = db.Orders.AsNoTracking().ToList();
            Assert.Equal(3, orders.Count(o => o.Rating != 3 || o.Rating == 3));
            Assert.Equal(2, db.Orders.Count(o => o.Rating != 3 || o.Rating == 3)); // (the order without a rating in neither)
            Assert.Equal(1, db.Orders.Count(o => !(o.Rating == 3))); // (EF takes the NOT into the comparison: Rating <> 3)
            // (other comparisons, and against null, stay C#'s: EF compensates for them)
            Assert.Equal(orders.Count(o => !(o.Rating > 3)), db.Orders.Count(o => !(o.Rating > 3)));
            Assert.Equal(orders.Count(o => o.Rating == null), db.Orders.Count(o => o.Rating == null));
        }

        [Fact]
        public void Collation_EqualStringsMatch_AndCaseMayNot()
        {
            using var db = New();
            Assert.Equal(1, db.Customers.Count(c => c.Email == "ann@example.com"));
            // the model: only that the database's equality is an equivalence equal strings satisfy
            Assert.Equal(CaseInsensitive ? 1 : 0, db.Customers.Count(c => c.Email == "ANN@EXAMPLE.COM"));
            Assert.Equal(CaseInsensitive ? 1 : 0, db.Customers.Count(c => c.Email == "ann@example.com  "));
        }

        [Fact]
        public void Collation_AUniqueIndexComparesAsTheDatabaseDoes()
        {
            using var db = New();
            db.Customers.Add(new Customer { Email = "ANN@example.com", Name = "Loud" });
            if (CaseInsensitive) Assert.Throws<DbUpdateException>(() => db.SaveChanges());
            else db.SaveChanges();
        }

        [Fact]
        public void Arithmetic_OverflowInAQuery()
        {
            using var db = New();
            // SQL Server fails the query; SQLite goes on in floating point: the model says nothing of either
            // (a query may throw; what it gives passes its predicate)
            Func<int> big = () => db.Orders.Count(o => o.Total * 100000000 > 0);
            if (CaseInsensitive) Assert.ThrowsAny<Exception>(() => big());
            else Assert.Equal(3, big());
        }

        [Fact]
        public async Task TwoOperationsAtOnce_Throw()
        {
            using var db = New();
            if (!TrulyAsync) { await db.Orders.ToListAsync(); return; } // (SQLite's has finished before the next starts)
            // (one that is still running when the next starts: it waits on the server)
            var first = db.Database.ExecuteSqlRawAsync("WAITFOR DELAY '00:00:02'");
            await Assert.ThrowsAsync<InvalidOperationException>(() => db.Customers.ToListAsync());
            await first;
        }
    }

    /// <summary>On SQLite, in memory.</summary>
    public sealed class SqliteConformanceTests : EfConformanceTests
    {
        private readonly SqliteConnection _connection = new SqliteConnection("DataSource=:memory:");
        public SqliteConformanceTests() { _connection.Open(); Seed(); }
        protected override void Configure(DbContextOptionsBuilder o) => o.UseSqlite(_connection);
        protected override void ConfigureRelationalNulls(DbContextOptionsBuilder o) => o.UseSqlite(_connection, x => x.UseRelationalNulls());
        protected override bool CaseInsensitive => false;
        protected override bool TrulyAsync => false;
        public override void Dispose() => _connection.Dispose();
    }

    /// <summary>
    /// SQL Server in a container, started once for these tests (Testcontainers: Docker must be running); or the server
    /// CSVERIFY_SQLSERVER names, a connection string without a database (LocalDB: "Server=(localdb)\MSSQLLocalDB").
    /// </summary>
    public sealed class SqlServerFixture : IAsyncLifetime
    {
        private MsSqlContainer? _container;
        public string Server { get; private set; } = "";

        public async Task InitializeAsync()
        {
            var given = Environment.GetEnvironmentVariable("CSVERIFY_SQLSERVER");
            if (!string.IsNullOrEmpty(given)) { Server = given; return; }
            _container = new MsSqlBuilder().WithImage("mcr.microsoft.com/mssql/server:2022-latest").Build();
            await _container.StartAsync();
            Server = _container.GetConnectionString();
        }

        public async Task DisposeAsync()
        {
            if (_container != null) await _container.DisposeAsync();
        }
    }

    /// <summary>On SQL Server: a database for each test, dropped after it.</summary>
    public sealed class SqlServerConformanceTests : EfConformanceTests, IClassFixture<SqlServerFixture>
    {
        private readonly string _connection;

        public SqlServerConformanceTests(SqlServerFixture server)
        {
            var b = new Microsoft.Data.SqlClient.SqlConnectionStringBuilder(server.Server) { InitialCatalog = "csverify_" + Guid.NewGuid().ToString("N"), TrustServerCertificate = true };
            _connection = b.ConnectionString;
            Seed();
        }

        protected override void Configure(DbContextOptionsBuilder o) => o.UseSqlServer(_connection);
        protected override void ConfigureRelationalNulls(DbContextOptionsBuilder o) => o.UseSqlServer(_connection, x => x.UseRelationalNulls());
        protected override bool CaseInsensitive => true;
        protected override bool TrulyAsync => true;

        public override void Dispose()
        {
            using var db = New();
            db.Database.EnsureDeleted();
        }
    }
}
