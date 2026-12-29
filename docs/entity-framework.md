# Entity Framework Core

For a program that references EF Core, the verifier reads queries on a `DbContext` as what the database runs, and
checks that the context is used as EF requires: its change tracker, transactions and concurrency tokens, and one
operation at a time. Nothing needs to be written for this: the model comes from the program's own EF configuration.
`samples/EntityFramework` has a program that verifies and one with a bug in each method.

## The model

The model is EF's own. The verifier emits the program and loads it apart from itself, with the EF Core and the
provider the program references, makes each context as EF's design-time tools do (the program's
`IDesignTimeDbContextFactory<T>`, else its constructor with the provider's options; a context that takes none and has
no `OnConfiguring` is given the provider in the copy loaded), and reads the model EF builds: keys and alternate keys,
unique indexes with their filters, columns' names and nullability, value conversions, shadow columns, concurrency
tokens, relationships and which are one-to-one, query filters' soft-delete flags. So it is the model the program runs
with, however it configures it: conventions, attributes, configuration classes and their bases, constants, loops over
the entity types, a provider's conventions. The configuration's own code is verified like any other; `typeof(T)` and a
lambda quoted as an expression tree are objects of the library's there, never null. This runs the program's contexts' constructors and model configuration,
never a query; the provider is never connected to. A reference assembly among the program's references (a shared
framework's targeting pack, ASP.NET Core's, where the project has a `FrameworkReference`; a package's `ref` folder)
has no code: the assembly that runs in its place is loaded, the shared framework's of the pack's version. A provider's
native library (SQLite's `e_sqlite3`) is loaded from
the program's packages: the MSBuild targets name them (`--native`), and without those the packages beside the
references' are searched. A library's own class that EF's model has as an entity (ASP.NET Core Identity's
`IdentityUser<long>` through `db.Users`, used as it is) is an entity here too, its auto-properties its columns, read
from its assembly. `CSVERIFY_EF_MODEL_TRACE=1` prints what was read, and each reference that couldn't be loaded with why; the warning
of a model that couldn't be built names the first of those. An entity type only EF's model has (the
other side of a `HasOne<T>()` that nothing else declares) is one here too. And where EF's model was read of every
context, the entity types are its and no others: a class the sources' reading would take for one, a value object a
column converts to by a convention (`ConfigureConventions`), is a column's value, and a type EF's model owns is an
owned one.

A project needn't reference a provider: a library's host picks the database, and the provider is among the host's
references only. Where the program's references have none, EF's model is built with a provider of the verifier's own,
a relational one of no database, compiled against the EF Core the program references (EF Core 6 to 10): EF's own
conventions and its relational ones, no database's (a model is what the configuration says of any database; what a
provider's conventions add isn't in it, SQL Server's filter on a unique index over a nullable column, which counts
here as the index without it). It has a column for each type every database has one for; a property of another type
is a column where the configuration converts it (`HasConversion`) or names its column's type (`HasColumnType`). A
project that references EF Core alone, without `Microsoft.EntityFrameworkCore.Relational`, gets that package of the
same version from the packages folder EF Core came from, where it is there. The same provider is the second try
where the program's own can't build the model, and a design-time factory that fails here (one that reads a connection
string there is none of) is passed over for the context's constructor. `CSVERIFY_EF_MODEL_TRACE=1` says how each
context's model was built.

A model's configuration may ask the context's host for a service (`this.GetService<T>()` in `OnModelCreating`: the
application's service provider, where the host registers what its database needs). The host isn't there where a
library is verified. Such a service is an implementation among the program's own assemblies, made by a constructor
whose arguments are services in turn (as it is where the host's project is the one verified, which references it).
Where nothing among the references implements it and it is an interface, a stand-in answers, each member with its
type's default (false, 0, null), and a warning names the service: the model is EF's own, of a host that answers so.
Where the model depends on the answers, a design-time factory gives them, as for EF's tools
(`IDesignTimeDbContextFactory<T>`, its options naming the services, `UseApplicationServiceProvider`; it needn't name
a provider, the context it makes is given one). EF's own services and those of what it builds on (its logging, its
cache) are never stood in for.

Where a context can't be made (a constructor that needs what the verifier can't give, a context that configures a
provider itself and fails), a warning says why, and the configuration is read from the sources instead, as below; `--ef-static-model`
reads only the sources. A unique index with a filter counts where the filter is that its columns are not null, and,
among the rows the entity's query filter keeps, where it is that a flag the query filter requires false is false
(`HasFilter("[IsDeleted] = 0")` with `HasQueryFilter(x => !x.IsDeleted)`): not for a query with `IgnoreQueryFilters`.
A filter that a column isn't a value (`[State] <> 'Done'`, `[Code] <> ''`, `[Made] <> '00000000-0000-0000-0000-000000000000'`)
leaves the index a key among the rows that don't hold that value there. It counts for a query whose rows are all of
those: one that says `x.State != JobState.Done`, or that fixes the column to a value that isn't it, which is proved
where the query is (`x.State == state` under `state != JobState.Done`; `x.Made == made` after `made.Value` was checked
not empty). A filter that a column is a value (`[IsCurrent] = 1`, `[Phase] = 'Signed'`) leaves it a key among the
rows that hold that value there: it counts for a query that fixes the column to it (`x.IsCurrent`, `x.IsCurrent ==
true`, `x.Phase == Phase.Signed`, `x.Phase == phase` under `phase == Phase.Signed`), not for one that only says what
the column isn't. The value is read from EF's model as a value of the property's type: what the property's converter reads
the filter's literal as (an enum's member, a number, a `bool`, the empty string, a value type's default, null), and no value
where the converter throws on it, as one that validates does on `''`. A converter's two directions are taken to be
each other's inverse, as EF takes them where it compares a column to a value. A literal the converter reads as some
other value leaves the index out.

Read from the sources, as EF reads them (entity types, their classes' columns, query filters' bodies, and all of it
where EF's own model isn't read):
- **Entity types:** a context's `DbSet<T>` properties, the types its configuration names (`modelBuilder.Entity<T>()`,
  an `IEntityTypeConfiguration<T>`), and what their navigations lead to, in the program or in an assembly it references
  (a domain project's). A referenced entity's auto-properties (the compiler's backing field beside them, read from the
  assembly; in a reference assembly, a targeting pack's that has no private fields, accessors the compiler made) are its fields, as a source class's are, and those with a setter, of any accessibility, its columns; its
  internal members are seen where `InternalsVisibleTo` grants them. A property with code of its own is neither. A derived type has its base classes' properties, and its root's key, query
  filters, unique indexes and concurrency tokens, as EF reads them from the root of the hierarchy. An entity of the
  program's may derive from a library's class (ASP.NET Core Identity's `IdentityUser<TKey>`): that class's
  auto-properties are its columns, read from the assembly, of the instantiation it derives from (`Id`, a `long` of
  `IdentityUser<long>`, the key by EF's convention), and a library context's `DbSet<T>` (`IdentityDbContext`'s
  `Users`) is a table as the program's are.
- **A library context's own configuration:** its `OnModelCreating` is the library's compiled code, which the verifier
  doesn't read. The Spec library has it written out for ASP.NET Core Identity (`CsVerify.Ef.Identity`, a `[ModelOf]`
  class for each of Identity's contexts that configures a model, read as the program's configuration is, with the
  program's context's type arguments): the users' and roles' keys, their unique `NormalizedUserName` and
  `NormalizedName`, their `ConcurrencyStamp` tokens, and the claims', logins', tokens' and user roles' keys. It is
  trusted, as stubs are, and `IdentityModelTests` compares it with the model EF builds. An entity a library context
  configures that no such model describes (a passkey's, which Identity maps by a schema version the program sets at
  run time; any of another library's context) is read no further: no key is taken by convention, and `Attach`,
  `Update` and a write of a column its library base declares aren't translated (CSV1902), as its concurrency tokens
  and row versions aren't known.
- **Owned and complex types** (`OwnsOne`, `OwnsMany`, `[Owned]`, `ComplexProperty`, `[ComplexType]`): columns of their
  owner, which EF always loads with it. They are neither entities nor navigations here, and nothing is said of them.
- **Keys:** `[Key]`, `HasKey(x => x.P)`, `HasKey(x => new { x.A, x.B })`, `HasKey("P")` or `HasKey(nameof(T.P))`, or EF's
  convention (`Id`, or the type's name and `Id`).
- **Unique values:** `[Index(..., IsUnique = true)]`, `HasIndex(...).IsUnique()`, `HasAlternateKey(...)`.
- **Concurrency tokens:** `[ConcurrencyCheck]`, `IsConcurrencyToken()`; row versions: `[Timestamp]`, `IsRowVersion()`.
- **Query filters:** `HasQueryFilter(x => ...)`.
- **Navigations:** properties of an entity type, or of a collection of one, and their foreign keys
  ([Tracking](#queries)).

A context in a referenced project (the context and its configuration in one project or two, the queries in another)
is read as one of the program's: the MSBuild target describes each referenced project that uses CsVerify too
(`--project-reference`), and the verifier compiles it as a project the program's compilation references
([Running](running.md)).

Fluent configuration is read in `OnModelCreating` and in `IEntityTypeConfiguration<T>.Configure`, whether `ApplyConfiguration`
or `ApplyConfigurationsFromAssembly` applies it. A `Configure` that a configuration class inherits from a generic base
(`KeyedConfiguration<T>`) is read for the class's entity, with the base's abstract members as the class overrides them,
where each override is an expression-bodied lambda (`protected override Expression<Func<Transfer, long>> Key => x =>
x.RowId;`); a key named by the member that lambda selects (`HasKey(((MemberExpression)Key.Body).Member.Name)`) is read
too, and so is one an interface's member names in a base over `T : IHasId` (`HasKey(c => c.Id)`): the entity's property
that implements it. `OnModelCreating` itself is not verified where it calls `ApplyConfiguration`, which runs the program's code.

## Queries

A query on `ctx.Orders` (or `ctx.Set<Order>()`) is LINQ over the table as it is when the query runs. `Queryable`'s
operators, and EF's `...Async` forms awaited where they are called, are read from LINQ to Objects' definitions
([Contracts for code without sources](library-contracts.md)). Each run reads the table afresh:
- its rows are in no order the database promises, unless the query orders them;
- no two have the same key, or the same value of a unique index;
- each passes the entity's query filters, unless the query says `IgnoreQueryFilters()`;
- strings are compared as the database compares them: an equivalence that equal strings satisfy, of which nothing
  else is known. SQL Server's default collation ignores case and trailing spaces, SQLite's does not: where the only
  providers the program names are SQLite and the in-memory one, and nothing sets a collation (`UseCollation`, a column
  type with `COLLATE`, `EF.Functions.Collate`), strings compare as `==` does, and a join on strings is read like one
  on integers. (This is of a database made from the model: one whose columns were given a collation elsewhere isn't
  seen);
- other code may have changed the table since the last run, so two runs needn't agree;
- comparisons of what may be null mean what they do in C#, as EF makes them by default. With SQL's null semantics
  (`UseRelationalNulls()`, anywhere in the program), `==` and `!=` where either side is null are unknown: SQL's
  unknown, which EF carries through a `!`, so nothing is known of whether such a row is kept. Other comparisons, and
  those against `null`, stay C#'s, which EF keeps.

So `Where`, `Count`, `Any` and `All` are exact, `SingleOrDefault(c => c.Email == email)` is proved to find at most one
row when `Email` has a unique index, and a row a query gives passes its predicate.

Entities compared in a query's lambda (`t.Owner == owner`, or `Contains` of a list of them) are compared by key, as the database
compares them, whatever instances they are. A navigation a lambda goes by is where the foreign key leads in the database, also
where the row's object, read without an `Include`, holds null.

A query's lambdas are SQL, not C#: a null navigation or column there is a null, not a `NullReferenceException`. So
`m.Card!.Provider`, `m.StartedAt!.Value` and `m.Email!.Equals(email)` in them aren't checked for null: they aren't
verified as C#, and CSV1032 checks what EF translates. That holds in query syntax (`from m in ctx.Members join c in
ctx.Cards on ...`), and for a query started from a local that only its declaration sets, to a table's query or a
`?:` of two of the same table (`var members = all ? ctx.Members.IgnoreQueryFilters() : ctx.Members`), or kept as below. A query from a
parameter isn't: an `IQueryable<T>` passed in may be a list's `AsQueryable()`, where a null member throws. (In a final `Select` that EF runs on the client, a member of a
null navigation's entity is a materialized null: a non-nullable column of it makes EF throw.) A value converter's
lambdas (`HasConversion`) aren't given null, which EF doesn't convert. The rows a query gives aren't null, tracked or
not, so `await ctx.Members.SingleAsync(m => m.RowId == row)` gives one; that there is one is `Single`'s
precondition, which no code shows: the database decides. A query by key, `SingleOrDefaultAsync(m => m.RowId == row) ??
throw ...`, says it fails where there is none, and verifies, tracked or not. (A tracked query gives the instances the
context tracks, as the program left them; what the database matched is known of them only where the context tracked
none of the type before, or where the predicate reads only key or alternate key columns, which a tracked entity's are
its row's: numbers, enums, Guids, and typed ids, record structs of these a converter stores.) A property the configuration names (`Property`, `HasKey`, `HasAlternateKey`)
is a column, a get-only one too.

**Queries built in steps.** A query may be kept in a local and extended on some paths only (`if (kind != null) q =
q.Where(...)`), be one of two, or be returned by a method of the program that branches. Where it runs, it gives some
rows of its table: what every path agrees on is known (the table, its keys, the context, whether rows are tracked,
the query filters unless a path ignores them), and what is applied to it there (`q.Where(...)`, `Count`, a page) is
read as usual. What only one path does, or an earlier filter, isn't known: state it again in the last query if a
contract needs it. A query kept in a local that nothing reassigns is read in full, however often it runs. Its
conditions are checked where they are written (CSV1032), and so is the order `Skip` and `Take` keep rows by
(CSV1031). Rows that may be tracked on one path and not on another aren't read: put `AsNoTracking()` or
`AsTracking()` last.

```csharp
public async Task<List<Book>> InStock(int? below, CancellationToken ct)
{
    Spec.Ensures<List<Book>>(r => Spec.Forall(0, r.Count, i => r[i].Stock > 0 && !r[i].IsWithdrawn));
    var q = db.Books.AsNoTracking();                     // the entity's filter, !IsWithdrawn, holds on every path
    if (below != null) q = q.Where(b => b.Price < below); // on one path: nothing is known of Price
    return await q.Where(b => b.Stock > 0).ToListAsync(ct); // on every path: known of each row
}
```

`samples/EntityFramework/Good/Search.cs` has more of them, and `Buggy/SearchBugs.cs` the mistakes.

**Joins, groups and sets.** `Join`, `LeftJoin`, `GroupJoin` and `GroupBy` on a key that the database and .NET compare
alike (an integer, `bool`, an enum or a `Guid`, or one of those nullable; a string, where strings compare exactly; or a
tuple or anonymous type of them), and `Distinct`, `Union`, `Intersect`, `Except` and `Contains` of such values, are read
from their definitions: each pair has equal keys, a null key matches nothing (in SQL, and in LINQ to Objects), a left
join adds each row that matches none, with null for the other side, and a group holds the rows of its key. What these,
`SelectMany` or `Concat` give is in no order of their sources (SQL Server's hash join doesn't keep a row's matches
together, nor `GROUP BY` the order keys first appear in): the verifier reads it in any order. `ToDictionary`,
`ToLookup` and `ToHashSet`, made in memory from the rows, compare as .NET does. So an order joined
to its customer on the customer's key is proved to be paired with the customer who placed it, and to be one row at
most:

```csharp
var row = await db.Orders.AsNoTracking().Where(o => o.Id == id)
    .Join(db.Customers.AsNoTracking(), o => o.CustomerId, c => c.Id, (o, c) => new { Order = o, Customer = c })
    .SingleOrDefaultAsync(ct);
// row == null || row.Customer.Id == row.Order.CustomerId
```

`SelectMany` through a one-to-many navigation (`db.Teams.Where(t => t.Id == id).SelectMany(t => t.Badges)`, the
navigation a list, or a read-only one kept in a field) gives rows of the table the navigation holds, each once, since
a row there is of one principal: that table's keys and unique indexes hold of them, so a later `OrderBy` on its key
fixes an order and a `SingleOrDefault` by its key is one row at most. Which of its rows, those of the principals the
query keeps, isn't said.

A `Join` on a key of its inner rows gives each outer row once at most, so the outer table's keys are keys of what it
gives. Where the outer key is a navigation's key, or the foreign key that names it (`on h.PurseId equals p.Id`), the
inner row is the one the navigation leads to: `where h.FundId == fund && p.Number == number` is one row at most, where
`(PurseId, FundId)` is a unique index and `Number` one of purses.

**Tracking.** Read with `AsNoTracking()`, the rows are new objects, and so are what EF makes with them:
- a reference navigation not `Include`d is null; a collection not included is as the entity's constructor left it,
  empty where its initializer is an empty list (`= new List<Order>()`), null where there is none (even where its type
  says it can't be: `= null!` doesn't make one, so read it only where it is included);
- an included reference is the row its foreign key names, and not null when the key can't be null; an included
  `List` (or `IList`, or another collection interface whose initializer makes a `List`) or `HashSet` holds only rows
  whose foreign key is this row's key, no two of them alike by a key of their type (below). Each passes its type's query filters, unless the query ignores them. So does each level an
  `Include` path loads (`Include(o => o.Lines).ThenInclude(l => l.Product)`). Foreign keys are read as EF finds them:
  `HasOne(...).WithMany(...).HasForeignKey(...)` (or from `HasMany`), `[ForeignKey]`, or EF's convention (`CustomerId`
  for a navigation `Customer` to a key `Id`; the principal's name and its key's, for a collection with no navigation
  back), for a principal of one key property; a navigation the configuration names otherwise (a principal key, by
  name, `[InverseProperty]`) has no claim;
- a navigation to a type some `Include` path loads is not said null: EF sets the navigations of what it loads from one
  another (the order an included collection holds has its `Customer`);
- an `Include` by name, or a filtered one (`Include(c => c.Orders.Where(...))`), says nothing of navigations, nor does
  `AsNoTrackingWithIdentityResolution()`, whose navigations EF fixes up from the other rows it loads.

**An included collection's keys.** The rows an `Include` loads into a collection are rows of one table, read at
once, so they meet its keys: no two hold the same key, the same alternate key, or the same columns of a unique index
(where those aren't null), a filtered one's among the rows its filter keeps. They share the foreign key, so an index
of it and other columns says they differ in the others, and an index of it alone, filtered, that one row at most
meets the filter:

```csharp
// b.Entity<Lease>().HasIndex(l => l.UnitId).IsUnique().HasFilter("[IsCurrent] = 1");
var u = await db.Units.AsNoTracking().Include(x => x.Leases).SingleAsync(x => x.Id == id);
var current = u.Leases.SingleOrDefault(l => l.IsCurrent);   // one at most: the index
```

This is a fact of the objects as loaded, as the rest of what a query gives is: a later write to one of them is the
program's. An entity whose own method needs it states it as a precondition, a predicate over its collection (as
Dafny's `Valid()`), which the code that loads the entity proves from the `Include`, and code that changes the
collection keeps:

```csharp
[GhostFunction] public bool OneCurrent() =>
    Spec.Forall(0, Leases.Count, i => Spec.Forall(0, Leases.Count, j => i == j || !Leases[i].IsCurrent || !Leases[j].IsCurrent));

public Lease? Current() { Spec.Requires(OneCurrent()); return Leases.SingleOrDefault(l => l.IsCurrent); }
```

(An `[Invariant]` can't say it: it is the row's, and reads only the row's own columns. Nor does a `[Pure]` method that
counts, `Leases.Count(l => l.IsCurrent) <= 1`, serve as that predicate: a count in one method isn't known to be the
count in another.) Not claimed: a key with a
column that is no auto-property of the class (a shadow column other than the shared foreign key, a property with
code), and a filter on a nullable column.

A column that no code writes once its object is made (no setter, an `init` one, or a private one its type assigns only
in its constructors) is as it was after an `await`, whatever the method lets out: only EF writes it after, when a
context that tracks the entity saves or reloads it. This assumes no other code's context saves or reloads the same
instance meanwhile.
If the method lets none of its entities out (to a field, to a call of the program's or a constructor, to a library call on
something not local, to a lambda other than a query's), no other code reaches them: an `await` leaves their columns,
concurrency tokens among them, as they were. Read with
tracking, a row whose key the context already tracks is that instance, with its values as they are in memory, which
may not be the database's: so what the query says of its rows is known only when the context tracked no entity of
that type before it. Then an included reference is the row its foreign key names (or null). When it tracked none of
the types the `Include` paths load either, every level is the database's, as without tracking; after the query, whether
the context tracks an entity of those types it didn't before isn't known. Of what else a context tracks, which EF
fixes navigations up from, nothing is said. `Count`, `Any` and the like, and projections of columns, return no entities and are always
exact; a projection that holds the row itself (`new { Row = i }`, a record's member) gives the tracked instance, as the row alone does. How many rows a query keeps doesn't depend on tracking either. Each query of one table's rows has a relational
type, from its operators down to the table (filters, orders, projections, pages, `Distinct` and EF's own): the
columns that identify a row (its keys), the columns a filter fixes, and the order its rows are in. Keys follow the
standard derivation of unique keys:

- a table's are its key, alternate keys and unique indexes, by their columns, shadow columns too (a filter may fix
  one with `EF.Property<T>(row, "Name")`), and the keys of what a one-to-one navigation leads to
  (`HasOne(...).WithOne(...)`, or two reference navigations to each other): a row of either end has one row of the
  other at most, as its foreign key is unique;
- a key that holds a reference navigation's foreign key is also a key with the foreign key replaced by any key of the
  row it names: `HasIndex("OwnerId", "IdempotencyKey").IsUnique()` with `OwnerId` the foreign key of `Holder` makes
  `p.Holder!.Id == owner && p.IdempotencyKey == key` one row at most, where `Id` is a key of the owner; and a unique
  index on the foreign key of a `WithMany()` navigation makes it one-to-one;
- a filter that compares a column to a value not of the row (`t.ExternalId == id`, in a conjunct of `&&`) fixes it; a
  query that fixes every column of a key keeps one row at most;
- a projection (`Select`) keeps the rows, one to one, in their order; a filter or an order on its members is read as
  on the columns they are (`.Select(c => new { c.Id, c.At }).OrderBy(x => x.Id)` is ordered by the key);
- `Distinct` keeps the rows' keys but not their order; a page (`Skip`, `Take`) keeps both.

A column counts when the database and .NET compare it alike as a stored value: of a value type, a string, or one a
value converter stores (`HasConversion`), compared to a value of its type (the database finds the row as it keeps the
index unique, by the column's collation or its stored value). A nullable column, or one reached through a navigation
(null where the navigation is), is fixed only by a value not null, since null matches each row whose column is; one
configured required (`IsRequired()`, `[Required]`) is not null whatever its annotation, an entity's without nullable
annotations among them. A filtered index (`HasFilter`) is unique only where its filter holds, so it counts for a
filter that a column of it `IS NOT NULL`, and for the others above only where the query's rows meet them. A column is a
property EF's model maps, one whose value is kept in a field written by hand too (`get => number; init => number =
value;`). An order fixes the rows' places where its columns hold a key of columns NOT
NULL of the row itself (CSV1031).

A query kept in a local (`var mine = ctx.Codes.Where(c => c.Id == id);`), of a key, has one row at most past an operator of
the whole query too (`mine.IgnoreQueryFilters()`), where the key doesn't depend on a filter that takes away.

**Not read from the definitions:** on a database, those operators on other values (strings by the database's
collation, elsewhere than SQLite; dates and floating point, by the column's precision; entities, rows compared by every
column) compare as the database does: they are library calls, which say nothing of what they give. So is `RightJoin`:
EF Core applies the left side's query filters to the joined rows, which drops the right side's rows that match none.
And so are the `By` forms (`DistinctBy`...), `SequenceEqual`, `CountBy` and `AggregateBy`, which EF doesn't translate.
In a query's lambda, `Contains` of a list passed in compares as the database does too: strings by its collation.

**Query helpers.** A method that takes a query (`IQueryable<T>`) is translated: of the rows of the query passed in
(not null, where their type isn't nullable), only what its specification says is known. A private one of the same
file with no contract is read where it is awaited instead, on the query its caller passes (a table and Queryable's
and EF's operators): `Load(db.Items.Where(t => t.ExternalId == id))` is that query, ordered and listed as `Load` does.
Its body may declare locals, run statements (awaits among them), return early from an `if`, and set fields in a
`foreach` (each field it sets is some value after; an entity tracked stays tracked); every way ends in a `return`.
Its obligations are proved where it is verified. EF's
operators of the whole query (`Include`, `AsNoTracking`, `IgnoreQueryFilters`...) mean the same after a filter, an
order or a page as before them. A private method of the type without parameters that returns a query in one
expression (`IQueryable<Item> Items() => db.Items.Include(i => i.Owner)`, a table written once with its includes) is
read where a query is built on it. A query as a value is an object, not null; what it reads is read where it runs.
A `virtual` property of an entity class that nothing overrides is as one that isn't virtual (a navigation, a
column), unless the program references EF's proxies, whose lazy loading would load it where it's read. In a query's
lambda, `Contains` of a list it captures through an interface (`IReadOnlyList<long>`) is SQL's `IN`, a value of the
row not known. A selector that makes an object (an initializer of auto-properties, after a constructor that runs
only its class's initializers) makes a new object of each row, its properties the row's values; one that makes a
record's data value, that value. A tracked query's `Include` of a reference by a shadow foreign key loads null or one of the type's rows.
`EF.Property<T>(x, "Name")` is the column of that name: the class's property, or a shadow column's value, not known.
A query filter the verifier doesn't read (of a type it doesn't have, say) says nothing of the rows, as one left
out; the query is read all the same. The lambdas the model's builders take (`HasQueryFilter(x => ...)`,
`HasIndex(x => ...)`) are EF's to read, not run, and aren't verified as C#.
In a query's lambda, a subquery of a scalar correlated by the row
(`Owner = db.Owners.Where(o => o.Id == t.OwnerId).Select(o => o.Id).FirstOrDefault()`) is a value of the row not known:
of a type a column holds, a value, a string, or a class the column converts to (a value object; an object of the class
or null, as the converter makes it).
`LoadAsync` of a query reads it, tracked: its rows are tracked from there on. A list `ToListAsync` (or LINQ's `ToList`)
made is the method's own: an `await` leaves its rows as they were, where the method gives it only to LINQ's operators.

**Each row of a list.** A list a query that keeps each row once makes (a filter, an order, a page) holds a different
object at each index, tracked or not. A `foreach` over such a list may call EF's `Add`, `Attach`, `Update`, `Remove` and
`Entry` and still read its elements, since those change no list but navigations. Each element the loop hasn't reached
yet keeps its tracking (an inferred invariant, kept where it holds), so `Remove` of each row a tracking query listed
finds the instance its context tracks. `Remove` of an entity the context tracks, whose navigations all lead to its
principals (a reference with its foreign key on it), changes only that entity's state, and takes it out of their
collections.

**A navigation's own list.** EF changes a collection navigation's list as it detects changes (`Entry`, `Add`,
`SaveChanges`) or loads rows, also one kept in a private field behind a read-only property
(`public IReadOnlyList<Line> Lines => lines;`). So `foreach (var line in order.Lines) { ctx.Entry(line)... }` is
reported: the loop goes over `order.Lines.ToArray()`. A helper that takes the rows says so with
`Spec.Requires(rows is T[])`, which such a caller shows.

A private method with a list parameter that each of its calls passes the rows a tracked query gives, awaited
there (`await Remove(await db.Items.Where(...).ToListAsync())`), on a context of this object's (a `readonly` field,
or a primary constructor's parameter its code doesn't assign), its other arguments values that run nothing (a
parameter, a local, a constant), begins knowing what such a list is: its rows are different objects, each tracked by
that context, as nothing runs between the query and the call. Its `foreach` may call EF's tracker too, as above.

**A list built of a query's rows.** A `foreach` over a list may `Add` to a list it builds (a local made a new `List`
before the loop, used in it only to `Add` to, and after it) and make positional records, and still read its
elements: those change no other list. Each list it builds has at most k more than where it began for each round, k
its `Add`s in a round, and the collection is as long as it was (inferred invariants, kept where they hold); a query
helper's loop of that kind is read so at its call. So a list of one entry a row, or at most one, of a filter that
fixes a key has one entry at most.

**Compiled queries.** A `static readonly` field made by `EF.CompileQuery`, called in its own file, that gives a value
(`FirstOrDefault`, `Single`, `Count`, `Any`...) is the query its lambda writes, read and checked as one written there.
One that gives a sequence, `EF.CompileAsyncQuery`'s, and one declared in another file are library calls.

**Reported:**
- **CSV1031**, keeping rows by their place in an order the database doesn't fix: `First`, `Last`, `ElementAt`, `Take`
  and `Skip` need the query ordered by a key or a unique index (`OrderBy(o => o.Placed).ThenBy(o => o.Id)`, as its
  relational type says), or at most
  one row that matches (`FirstOrDefault(o => o.Id == id)`, proved; a `Select` of the rows keeps their count, so
  `Where(o => o.Id == id).Select(o => o.Number).FirstOrDefault()` too). A sort key that is no column
  (`OrderByDescending(v => v.SeenAt ?? v.Made)`) sorts by what it sorts by and leaves its ties to the keys after it:
  the order is fixed where the columns among its keys hold a key (`.ThenByDescending(v => v.Id)`).
  Nor is an order needed where the rows are all alike: a projection of columns of one row, a key of which is fixed
  (`.Where(o => o.Customer.Id == id).Select(o => o.Customer.Name).First()`).
- **CSV1032**, what EF can't translate to SQL: in a query's lambda, what depends on the row may read columns and
  navigations and call what EF translates (operators, string, `Math` and date members, LINQ over navigations and over
  lists passed in); a method of the program, or a property computed in C# or `[NotMapped]`, makes EF throw when the
  query runs. What doesn't depend on the row is evaluated before the query is sent, so it may call anything, and so
  may the final `Select`, which runs on the client. And an `Include` path that follows a navigation and then its
  inverse (`Include(o => o.Customer).ThenInclude(c => c.Orders)`) in a query without tracking: EF refuses it. A
  navigation back to its own type with no inverse (`Include(p => p.Offset)`) is no cycle; where the model doesn't say
  what a navigation's inverse is, one back to the type it left may be it.

## The change tracker

A context's tracked entities, their states (`EntityState`), its unsaved changes and its transaction are ghost state
the verifier follows from call to call: `Add`, `Attach`, `Update`, `Remove`, `Entry(e).State = ...`, `Find`,
`SaveChanges`, `Entry(e).Reload()`, `ChangeTracker.Clear()`, and a write of a tracked entity's field (which makes it
modified). Their `...Async` forms are the same, read where they're awaited; an entity made for one before the await
(`await set.AddAsync(new T { ... })`) is no other code's while it runs. `AddAsync` and `AddRangeAsync` await only a
value generator that does, EF says: where the model has none (no HiLo sequence, no `HasValueGenerator`), they add
where they are called, before other code runs, so what the caller says of an entity it hands over
(`Spec.Requires(s.Id == 0)`) is still so. `AddRange` of a sequence is `Add` of each
element: every one added, none null, and none of a key or alternate key value the context tracks or another element
has (CSV1033), which keys still to be generated never are (`Spec.Forall(0, xs.Count, i => xs[i] != null && xs[i].Id == 0)`; elements a
`Select` makes there, `xs.Select(x => new T { ... })`, are new, and what the initializer doesn't set is what the class's
own initializer gives it, `public string Text { get; set; } = "";`, or its default: a collection navigation's
`= new List<T>()` is a new empty list of each, so nothing comes along; a list made of them where it is given,
`AddRange(xs.Select(...).ToList())`, is read as one a local holds).

**Generated keys.** Which properties EF generates is its model's to say: a property of the key or of an alternate key
with `ValueGenerated.OnAdd` that is no foreign key's (an integer or `Guid` key by convention, one with
`ValueGeneratedOnAdd()` or `HasDefaultValueSql(...)`; not one with `ValueGeneratedNever()`). Left at its type's
default (`0`, `Guid.Empty`, `default` of a struct a column converts to, `null` of a class one does), which EF takes
for not set, it is given a value: an alternate key's where EF starts tracking the entity (`Add`, `Attach`, `Update`,
`Entry(e).State = ...`), the key's where the entity is added. So such an entity is no second instance of another's key
value, and after the call the property holds a value not known: the one a generator made, or the default still, where
EF keeps a temporary value to itself until the database gives the real one. After `SaveChanges` (in the method, or in
one it calls) an added entity's generated key holds the database's value, which isn't the default. Where the model
wasn't read, a single integer key is taken for generated, EF's convention.

An entry is a value: `ctx.Entry(o)` is its context and its entity, and `entry.Property(x => x.P)`, `Property("P")` or
`Property<T>("Shadow")` of one is that and a column of the model (a property of the class, or a shadow column).
Entries are kept in locals, passed to methods and returned like any reference; a method of the program that only
gives an entry of its arguments (an extension naming a column, a generic one over the entity too) is read as its body
where it's called. An entry's `State` is read and set as the tracker has it; a property entry's `CurrentValue` is
`o.P` where the column is known where it's read (a shadow column's, a value of its type), and its `OriginalValue` a
value of its type; reading them changes nothing. Setting `CurrentValue` writes `o.P`, as an assignment does (an entity
tracked unchanged is modified, a key's change is CSV1033). A shadow column's is set too where it only holds a value (of no
key, foreign key or index, and not generated by the database on an update): what was set isn't known when it is read. `Entity` is `o`, and `IsModified` is not known. `Entry` of a
null entity throws, as EF does. A column the model hasn't isn't translated.
A column named of an entity of a type parameter (`ctx.Entry(row).Property<DateTime>("Updated").CurrentValue = now`, `row` a `T`)
is that of whichever entity it is: of each entity with a property of the name and type, it is written as above, and a key's
change is CSV1033. Whether the entity has the column isn't checked (a warning, CSV1900).

An entry's values are read by a constant name, at the column's type: `(string)entry.OriginalValues["P"]!` or
`entry.CurrentValues.GetValue<int>("P")`, as `Property("P")`'s; and `entry.CurrentValues["P"] = v` sets it.
`entry.CurrentValues.SetValues(from)` sets each column that `from` has a property of the name of, `from` an entity or
another object of a class of the program's that no other derives from (EF reads its run-time type), and leaves the
others; the properties must have the columns' types. `from` may be made in the call (`SetValues(new Changes { Name = name })`). A key must be equal in both, or EF throws (CSV1033).
`SetValues` of a dictionary or of another entry's values isn't translated.

`entry.Reference(x => x.Owner).Load()`, and `LoadAsync()`, load the row the foreign key names: the navigation is then as
it was, or that row, tracked, or null still where there is none. For an entity the context doesn't track, EF Core 8 and
later load a row that isn't tracked either; before, EF throws (CSV1001 with EF Core 6 or 7;
`Spec.Requires(db.Entry(e).State != EntityState.Detached)` asks it of a caller). EF links the row to what else
the context tracks, so nothing is known after of the other navigations to and from its type. `Collection(...)`, `Query()`
and `IsLoaded` aren't translated.

**What EF links.** EF sets the navigations of the entities a context tracks to one another by their keys, whenever it comes
to track one more: by a query with tracking (and what its `Include`s load), `Find`, `Add`, `Attach`, `Update`, or a state
set. So after one of these, nothing is known of a tracked entity's reference that was null, nor of the size of a collection
of one, beyond that it holds what it held, where the navigation leads to a type it may have come to track, or comes from
one; a reference that held an entity still holds one. A row made where it is added that holds no other entity
(`ctx.Notes.Add(new Note { OwnerId = id })`) brings none along, so only its own navigations and those to it are linked. A foreign key written links its entity again at `Entry` of it or
`SaveChanges` (at once where it is set through the entry): each reference is as it was, null, or the tracked row its key
names. What is removed is taken out of the navigations to it. Queries without tracking, or of columns only, link nothing;
nor does any of it touch the references of an entity the context doesn't track, or a list only the method holds.

A foreign key follows the navigations the other way: where EF detects changes (`Entry`, `SaveChanges`, a set's `Local`) or
comes to track a graph (`Add`, `Attach`, `Update`, a state set), it sets the key of an entity to that of the one its
reference holds, or whose collection it is in; a nullable key it clears where the entity is taken out of a navigation, or
its principal is removed. So in a method that assigns a reference, changes a collection navigation or removes an entity,
itself or by what it calls, a key isn't known after one of these, unless the reference is null or holds an entity of that
key and no collection of such entities is changed. A method that does none of these keeps every key: a row read, edited
and saved has the one it had. It takes the entities it is given to have their navigations detected already: a caller that
assigns `c.Owner` and leaves the save to another method is the one that forgets `c.OwnerId`, after the call. So with the
navigations: a caller that has moved a line from one order to another, itself or by a method it called, and then calls one
that detects changes, knows nothing of a navigation after it, whatever that one ensures. What such a method ensures of
two values it read, one before the changes were detected and one after, is still taken as it is said.

**Raw SQL is rejected** (`FromSql`, `SqlQuery`, `ExecuteSql` and their forms: CSV1902): the verifier doesn't read SQL.
Write it in LINQ, or as `ExecuteUpdate` or `ExecuteDelete`; or keep it in a `[Trusted]` method whose contract says what it
does. After a call of a method that runs `ExecuteSql`, what a context tracks may be stale, as after `ExecuteUpdate`.

**`Find`.** It gives the tracked entity with the key, or else the row's. Where it gives null, the context tracks none with that
key, so adding one with it then is no clash (`if (await ctx.Rows.FindAsync(row.Id) is null) ctx.Add(row);`).

**Overflow in `ExecuteUpdate`.** `SetProperty(c => c.Attempts, c => c.Attempts + 1)` is computed by the database. SQL Server
fails the statement where it overflows, so where that is the program's one provider (the only `Use...` it calls, or, if
it calls none, the only provider it references), arithmetic on the row's columns there isn't checked. Elsewhere it is
CSV1010: SQLite stores the wrong value. A part that doesn't read the row (`k + 1`), EF computes in C#, and it is
checked with every provider.

A private method of the same type that returns a query in one expression is read as that query where it's called, of
its arguments: constants, and parameters and locals nothing writes after they have their value. A method that calls it
with different arguments twice isn't translated.

In LINQ to Objects' `Select`, a method of the program the lambda (or a method group) calls, static or of this object,
whose body declares locals and returns a value or a new object, is read as that body; and a library's method given
only values and strings (`Guid.Parse`) is a value of each element, not known, which may throw: it reaches none of the
program's objects, so the lambda is still a function of its element. (One the verifier has the meaning of with no
contract, `Math`'s `Min`, `Max` and `Abs`, a string's `Equals`, the floats' members, keeps that meaning.) The rows a database query gives differ in each
key of one column their elements have, a projection's member or one reached through one-to-one navigations too, so
`ToDictionary` by such a key meets its precondition.

A context made here (`new`, or `IDbContextFactory.CreateDbContext`) tracks nothing; one passed in may track
anything.

Queries read the database, not the changes a context holds. `ctx.Orders.Local` is what it holds: each entity of the
type it tracks and doesn't delete (unchanged, modified or added), once, as it is when the view is read, and LINQ over
it is read from LINQ to Objects' definitions. So after `Add(o)` on a new context, `Local` holds `o` and nothing else;
after `Remove(o)` of an added `o`, it is empty. No two of them have the same value of the key or of an alternate key,
whatever the context was handed: EF tracks one instance of each, and throws where a second would be tracked or where
it finds a tracked one's changed to another's (as reading `Local` does). So
`ctx.Members.Local.SingleOrDefault(m => m.Code == code)`, of an alternate key `Code`, meets its precondition. A key's
values are compared as their type compares them: a string's by its content, and a record struct's that a column
converts to (`HasConversion`, a typed id) by its fields, as its `==` does; a key that is a foreign key too is no
different. Entities added whose key (or generated alternate key) is still to be generated may all have it unset, so
a filter by it says so of a value that is set (`Spec.Requires(id != 0)`, `Spec.Requires(code != Guid.Empty)`). A
unique index says nothing of what is tracked: the database checks it, when the context saves.

**What a context tracks, in a contract.** `db.Tracks<T>(x => ...)` (`using CsVerify.Ef;`) says that the context tracks
an entity of type `T`, in any state but detached, that the condition holds of. A method that is passed a context, or
keeps one in a field, states with it what its caller must know of the context, and what it leaves there:

```csharp
public void Add(Guid code)
{
    Spec.Requires(!_db.Tracks<Member>(m => m.Code == code));
    Spec.Ensures(_db.Tracks<Member>(m => m.Code == code));
    _db.Set<Member>().Add(new Member { Code = code });
}
```

A caller with a context it made proves the precondition from what it put there; a second `Add(code)` is reported at
the call (CSV1001). It is a specification function, erased with the statement it is in; it is in the CsVerify library
itself, which doesn't reference EF Core, so its context is any object there, and the verifier takes a context and an
entity type of the model (anything else leaves the method not verified, CSV1902).

A method that is given no context says it of every context there is, `Tracked.Any<T>(x => ...)`: some context tracks
such an entity. An interface that a class with a context implements has it in its contract class:

```csharp
public interface IMembers { void Add(Member member); }

[ContractClassFor(typeof(IMembers))]
internal abstract class MembersContract : IMembers
{
    public void Add(Member member)
    {
        Spec.Requires(member != null && member.Id == 0 && !Tracked.Any<Member>(m => m.Code == member.Code));
    }
}
```

The class that implements `Add` with `_db.Set<Member>().Add(member)` has the precondition of its own context. A caller
proves it of a member whose `Code` is a `Guid.NewGuid()` (no entity any context tracks has that one), or requires it
of its own parameter; a second `Add` of the same value is reported at the call (CSV1001). After the call, what it
tracked isn't known, in any context. The interface, its contract class and the entity may be a project of their
own that has no context (a domain project the one with the context references): the contract is read from that
project's sources, as [the build passes them](running.md).

**Reported:**
- **CSV1033**, the tracker misused:
  - `Attach`, `Update`, `Add`, `Remove` or `Entry(e).State = ...` where the context may track another instance with
    the same value of the key or of an alternate key: EF throws. A key EF generates, the key or an alternate key,
    left unset (Generated keys, above) never clashes; of an entity passed in, the caller says so
    (`Spec.Requires(posting.Id == 0)`). Nor does a `Guid.NewGuid()`: it is a Guid there wasn't, so no entity the
    context tracks has it, whether it was read, found, added before or given its value by EF. An initializer's
    (`new T { Code = Guid.NewGuid() }`, `public Guid Code { get; set; } = Guid.NewGuid();` of a class without a
    constructor of its own) is known where the entity is made; a constructor that sets one says so,
    `Spec.Ensures(Spec.Fresh(Code))`. A Guid made before a call that may track more is not known to be none of
    those. Any other value the program sets clashes where another tracked entity may have it: a
    context made in the method tracks what the method put there; one passed in may track an entity with any value,
    and its caller says what it doesn't (`Spec.Requires(!db.Tracks<Member>(m => m.Code == code))`, above).
  - `Remove` of an entity the context doesn't track whose key, one the database generates, isn't set: EF attaches it
    first, as unchanged, with a temporary key, and throws. Remove the one read or found, or one with its key set. A
    `Guid` key is generated where the entity is attached, a value of its own, and `Entry(e).State =
    EntityState.Deleted` attaches nothing first: neither is reported.
  - a write of a key's or an alternate key's property of an entity a context may track: EF throws where it detects
    the change. An added entity's may change, to a value no other the context tracks has. A new entity's, and a
    constructor's, are not tracked.
  - `Update` of an entity whose navigations hold something: EF marks what they hold as modified too, and writes every
    column of each. Update the one entity (`Entry(e).State = EntityState.Modified`), or load the graph tracked.
  - a context used after `SaveChanges` failed on it, or after its transaction rolled back (or was disposed
    uncommitted): what it tracks is no longer what the database holds.
  - `SaveChanges` writing an entity that `ExecuteUpdate` or `ExecuteDelete` on its table may have changed since it was
    read: reload it first.
- **CSV1034**, concurrency tokens:
  - `Attach`, `Update` or `Entry(e).State = Modified` of an entity this context read, whose token was changed since:
    EF would check the row against the new value. Mark it first, then change it.
  - a write of a row version, which the database sets (and does, at each `SaveChanges` that writes the entity).

## Frames of rows a method loads

A method that loads a row and changes it can't name the row to its callers, who may hold it already: a context has one
object for each key. It says so by type (a generic helper by its type parameter, `ObjSet.Any<T>()` with `where T : class`):

```csharp
public async Task<Parcel?> GetAsync(int id)
{
    Spec.Modifies(ObjSet.Any<Parcel>());    // some parcel, and nothing that isn't one
    var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id);
    if (p != null) p.Weight = 0;
    return p;
}
```

A caller forgets what it knew of parcels, and keeps the rest; one that awaits it keeps, of that, what no other code
reaches ([State across `await`](limitations.md)). Where the row is one it was given, `ObjSet.Of(p)` says more.

## An entity's invariant

An entity is a mutable class, so its `[Invariant]` is [the contract of trusted code](objects.md) about it, and the
database is trusted code: what it gives holds the invariant, and what it is given is proved to.

```csharp
public sealed class Parcel
{
    public int Id { get; set; }
    public string? SentBy { get; private set; }
    public int SentAt { get; private set; }

    [Invariant, Pure] public bool Valid() => (SentBy == null) == (SentAt == 0);

    public void Recall() { Spec.Requires(Valid()); Spec.Modifies(ObjSet.Of(this)); Spec.Ensures(Valid()); SentBy = null; SentAt = 0; }
}

var p = await db.Parcels.FirstOrDefaultAsync(x => x.Id == id);
if (p == null) return;
p.Recall();                     // its precondition, from the query
await db.SaveChangesAsync();    // CSV1015 if p might not be valid here
```

**A row read holds it.** Each row a query without tracking gives, and each it loads by an `Include`; of a tracked
query, each row the context didn't track before (one it tracked is the instance the program left, of which the query
says nothing), and what its `Include`s load where the context tracked none of their types; what `Find` reads where
the context didn't track it; an entity after `Entry(e).Reload()`. A context made in the method tracks nothing,
so every row of its queries is the database's; one disposed (`using`, `await using`) tracks nothing from there on,
and writes nothing. A context passed in may track anything: its caller says what it
doesn't, `Spec.Requires(!db.Tracks<Parcel>(x => true))`, or, where nothing is awaited before the row is used, that it
tracks none that is broken, `Spec.Requires(!db.Tracks<Parcel>(x => !x.Valid()))`. (Across an await other code may
have changed an instance the context tracked.)

**A projection of its columns is as it says.** `db.Parcels.Select(x => x.Code)`, or `x => new { x.Code }`, gives the
database's values, so what the invariant says of `Code` holds of each; and so does `db.Runs.Select(x => x.Parcel.Code)`
of a navigation the query goes by.

**A save proves it** (CSV1015), of every entity the context has added or modified that this method changed: one it
wrote a column of, added, attached, or set the state of, and one a call it made changed. That is the
method's own record, as its other records of a context are ([Across calls](#across-calls)): an entity its caller
changed is the caller's, which proves the same of its own where it calls a method that may save (CSV1015 at the
call): one whose code saves, or one called through an interface or a virtual method, whose code isn't seen. So each
change is answered for by the method that made it, at the first save that could write it. An awaited
`SaveChangesAsync` is proved where it is called: EF detects the changes there, before any other code runs. What a
save proved is answered for: the record goes on without the entities that held their invariants there.

- A change is recorded as of the entity types it could be of, so a save in a method that changed only entities of
  other types has nothing to prove of an invariant's type:
  - a column written through an expression of type `T`: the entity `T` is (a derived one is one too); through a base
    class that is no entity, the entities that inherit the column;
  - `Add`, `Attach`, `Update` and a state set of a `T`: `T` and the entity types its navigations reach;
  - `Remove` of a `T`: those, and the dependents its foreign keys reach, which EF may delete or orphan with it (of
    the model EF builds at run time; any type, where the verifier reads the model from the code alone);
  - a call: for a column it wrote, the entities that have the column.
- A call's changes are told by what it wrote: an entity whose columns (those an invariant reads) differ after the
  call. `Spec.Modifies` is what keeps the others out of it: a method without one may have written any entity, and
  then every entity the context writes must be shown valid. Where the callee may run an operation of EF's (or its
  code isn't seen), only an entity a context held before the call is the caller's, at a save of that context: one a
  context came to hold in the call is the callee's (below). What an operation of EF's writes is what its model
  says, so a helper that only saves changes no entity; and what other code changed while an `async` callee awaited
  is not the callee's change, where its own code writes none of the columns.
- A method that runs no operation of EF's changes what contexts track only by writing columns: an unchanged entity
  it writes is modified, and nothing else of the tracker changes. (Until this, such a method's frame said that a
  context outside it tracked what it did before, so an entity changed by a call stayed unchanged in the caller's
  eyes.)
- After a loop that changes entities, what it changed is what its invariant says. That nothing the context tracks is
  broken, `Spec.Invariant(!db.Tracks<Parcel>(x => !x.Valid()))`, is what the save needs; that each row of a list
  is valid, `Spec.Forall(0, ps.Count, k => ps[k].Valid())`, is what a call in the loop needs.

**A method that hands an entity to a context answers for it where it returns** (CSV1015 at the return): one it
added, attached, updated or set the state of, that the context still tracks then, other than as deleted. The caller
can't: nothing tells it that the call put the entity there, so its own save proves nothing of an entity whose
columns the call left alone. A method that can't establish the invariant requires it, and its callers prove that:

```csharp
public void Put(Parcel p)
{
    Spec.Requires(p.Valid());   // without it: CSV1015 where Put returns
    _db.Parcels.Add(p);
}
```

- What a save in the method wrote is answered for there, and what it removed or detached isn't written: neither
  is proved again at the return.
- It holds on every way out by a return, and after a loop that hands entities, which keeps it (an inferred
  invariant).
- An interface's method requires it in its contract class, as any precondition of one.
- As before a save, nothing may be awaited between the handing and the return: after an `await` other code has run,
  and the entity is no longer known to be valid. So `Add`, not `await AddAsync`, in a method that doesn't save.
- A way out by an exception isn't checked: a caller that catches it and saves answers for nothing the method
  handed over.

**A method answers, where it returns, for what a context came to hold in it** (CSV1015 at the return): an entity
the context didn't hold when the method began and would write now (one read, made or handed over there, by the
method or by a call of its) that the method changed. Its caller can't: it never saw the entity. So a method that
reads a row, leaves it broken and returns without saving is reported, where its caller's save used to be:

```csharp
public void Hold(int id)
{
    var p = _db.Parcels.FirstOrDefault(x => x.Id == id);
    if (p == null) return;
    p.Tear();                   // CSV1015 where Hold returns: nobody else will prove the row valid
}
```

- Its caller assumes it: after a call, each entity a context didn't hold before it and would write holds its
  invariant. A save after a call that reads and changes rows, or adds new ones, has nothing to prove of them, a call
  through an interface included.
- Nothing is proved of an entity the method didn't change, of one a save of its own proved, of one the context is
  to delete or no longer tracks, nor of a context made and disposed in the method.
- Of a row a call read, the method knows what the call ensures, and no more: to change it and return, it
  establishes the invariant (a method that ensures it), or the callee ensures it of what it returns.
- As before a save, nothing may be awaited between the change and the return, but a save: the method's own
  `await db.SaveChangesAsync()`, or an awaited helper whose code saves and writes none of the invariant's columns.
  After any other `await` other code has run, and the entity is no longer known to be valid.
- A call through an interface changes an entity only where its contract says it may (`Spec.Modifies`): with none
  it changes no object ([Object-oriented code](objects.md#object-oriented-code)), so saving through a unit of work
  behind an interface leaves what was proved before the call as it was. What it does to the context isn't known:
  it may save, and it may track.

**Code that isn't seen may call a method**: a library runs the lambda it is given (`rows.ForEach(p => p.Tear())`), a
method made a delegate, an override of its own base class's member or an implementation of its own interface's
(`ToString`). No caller is known to save after it, so such a method answers, where it returns, for every entity it
changed that a context would write, one held when it began too (CSV1015 there). So a call that runs code not seen
(`Console.WriteLine(o)`, `after()` of an `Action`) keeps the entities that were valid before it. The same holds of a
method whose frame has any object of a type (`Spec.Modifies(ObjSet.Any<Parcel>())`), an interface's too: it doesn't say
which it changes, so it answers for each, and its caller keeps those that were valid.

**A call changes only what its frame allows.** A caller answers for an entity after a call only where the callee's frame
may have it, by its types too. What the call's own operations have EF generate is no change of the callee's: EF gives a
generated key a value only where it isn't set, so one that is set, outside the frame, is as it was.

**It is the row's.** The invariant is assumed of a row and proved of a row, so it may read only the entity's own
columns (CSV1015 on the invariant otherwise): not another entity's through a navigation, which may not be loaded and
is saved on its own, nor a member EF doesn't map. And `ExecuteUpdate`, which writes rows no save proves, may set no
column an invariant reads (CSV1015); `ExecuteDelete` may delete what it likes.

What the proof rests on: every row is written by a save of this program, or by what keeps the invariant too. Rows
another program writes, raw SQL, and rows that were there before the invariant was, are trusted to hold it, as the
database's own check constraint would have them.

## Transactions

- **CSV1035:**
  - `BeginTransaction` where one may be open: EF throws. Code that joins the caller's transaction or begins its own
    (`db.Database.CurrentTransaction == null ? await db.Database.BeginTransactionAsync() : null`) verifies.
    A method that begins its own says so: `Spec.Requires(db.Database.CurrentTransaction == null)`, proved of its callers.
  - `Commit` with changes not saved: they aren't in the transaction. A helper that leaves none says so:
    `Spec.Ensures(!db.ChangeTracker.HasChanges())` (a conjunct of a contract; that there are some can't be said).
  - a second `SaveChanges` on a context outside a transaction: if it fails, what the first saved stays.

## One operation at a time

A context isn't thread safe, and EF throws when two of its operations overlap.

- **CSV1036:**
  - an asynchronous operation on a context (a query, `SaveChangesAsync`, `BeginTransactionAsync`...) not awaited where
    it starts: `Task.WhenAll` of two queries on one context is reported. One returned by a method that isn't async is
    not: it is the caller's to await. Of a conditional's arms, or a switch expression's, one runs: each is awaited
    or returned as the whole is (`return id is null ? q.FirstOrDefaultAsync() : q.FirstOrDefaultAsync(x => x.Id == id)`
    is one operation). What an await of such a choice gives is only its type's.
  - a context from outside used in code that runs alongside (`Task.Run`, `Task.Factory.StartNew`, `Parallel`,
    `ThreadPool`, a `Thread`). Each such task makes its own (`IDbContextFactory`).

## Across calls

A method that takes a query (`IQueryable<T>`) and returns a list or an array is verified once, whatever its body does:
other queries, loops, dictionaries, calls. Of each query it takes, the verifier infers, and proves in its body, that
where the query has one row at most its result has one element at most, and is a new list no other code holds. A
caller whose argument's relational type says one row at most (`Where(a => a.ExternalId == id)`) then knows that of
the result. Where the body doesn't keep it (it adds a row twice, returns a list a field holds), the fact isn't
inferred, and the caller's `SingleOrDefault` is reported.

A failed save, a rollback, entities read and the tokens read, a bulk update's stale rows, saves outside a
transaction and the entities changed ([An entity's invariant](#an-entitys-invariant)) are each method's own record, none at its start: what a caller did to a context passed in isn't seen. A
call of the program's adds what the callee's code (and its callees') may do to a context:
- break it: it rolls back, or catches a failed save or commit without throwing again;
- save outside the transaction the caller has open;
- change rows the caller tracks, with `ExecuteUpdate` or `ExecuteDelete`;
- change an entity a context held before the call: that one is the caller's to answer for at its next save;
- make a context hold an entity (read it, add it, attach it): that one is the callee's own to answer for, where it
  returns, and the caller assumes it valid if the context would write it.

So a helper that saves and lets a failure out leaves the context usable, one that swallows the failure doesn't, and
the caller's own save after a helper's is a second one outside a transaction.

A method that isn't async and returns a query's task (`Task<Order?> ByName(string n) => db.Orders.FirstOrDefaultAsync(...)`)
reads the database where the query is made, and writes nothing: a caller's entities are as they were after it. What
the caller's `await` of it gives is only its type's.

## Limits

- What the database does with a query (its SQL) is not proved: the definitions are trusted, and checked against EF on
  SQLite and on SQL Server (`tests/CsVerify.EfTests`, `EfConformanceTests`): each rule above is run there, and where
  the two differ (collation, overflow in a query, overlapping operations), the model claims only what both do. Joins,
  groups and set operators are checked there against LINQ to Objects.
- An entity whose type is a type parameter (`Set<T>().Add(e)`, `Entry(e)`) is tracked as one of an unknown table: what
  is checked of a table's keys isn't checked of it (CSV1900).
- Raw SQL (`FromSql`, `SqlQuery`, `ExecuteSql`) is rejected (CSV1902).
- An `ICollection` navigation EF makes a `HashSet` (one without an initializer) has no claim: what is read through
  `ICollection` isn't followed to the set it is. Declare it `HashSet<T>` to have one.
- String members inside a query (`Contains`, `ToUpper`, `Length`...) translate, but their values are unknown: SQL
  Server's and .NET's differ.
