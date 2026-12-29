# Contracts for code without sources

The verifier reads contracts from source code. The BCL and third-party assemblies have none, so without help a call
into them gets no contract: a result of its declared type, its nullability annotations, and a fixed frame rule
(see [How it works](how-it-works.md#layer-2-the-verifier-z3-separate-process)). *Stubs* give such members contracts,
and *model functions* give their objects ghost state to state them over.

CsVerify ships stubs for part of the BCL (`List<T>`, `Dictionary<K, V>`, `string`, `int.Parse`, `Math`). They work
without any setup. To use their model functions in specifications, add `using CsVerify.Bcl;`.

```csharp
using System.Collections.Generic;
using CsVerify;
using CsVerify.Bcl;

public static List<int> Squares(int n)
{
    Spec.Requires(0 <= n && n <= 1000);
    Spec.Modifies(ObjSet.Empty);                       // changes no list the caller has
    Spec.Ensures<List<int>>(r => r.Count == n);
    Spec.Ensures<List<int>>(r => Spec.Forall(0, n, i => r[i] == i * i));
    var squares = new List<int>(n);
    for (int i = 0; i < n; i++)
    {
        Spec.Invariant(0 <= i && i <= n && squares.Count == i);
        Spec.Invariant(Spec.Forall(0, i, j => squares[j] == j * j));
        squares.Add(i * i);
    }
    return squares;
}
```

`samples/Good/LibraryContracts.cs` has more, and `samples/Buggy/LibraryContractBugs.cs` has what the contracts catch:
an index or a key that may be missing, `Substring` past the end, a list changed outside the caller's frame.

## Stubs: `[ContractsFor]`

A stub is a class marked `[ContractsFor(typeof(X))]`. Its methods match X's members by signature, and each
method's leading `Spec.Requires`/`Ensures`/`EnsuresOnThrow`/`Modifies` statements become that member's contract.

| X's member | the stub's method |
|---|---|
| static method `M(p…)` | `static R M(p…)` |
| instance method `M(p…)` | `static R M(X @this, p…)`: `@this` is the receiver |
| a struct's member that changes it | `static R M(ref X @this, p…)` ([structs](#a-librarys-struct)) |
| property getter / setter | `get_P(X @this)` / `set_P(X @this, T value)`, or a getter named `P` |
| indexer | `get_Item(X @this, int index)`, `set_Item(X @this, int index, T value)` |
| constructor `X(p…)` | `static X @new(p…)` |

A generic type's stub has its type parameters, in order. A generic method's stub has the method's.

```csharp
[ContractsFor(typeof(List<>))]
public static class ListContracts<T>
{
    [Pure]
    public static T get_Item(List<T> @this, int index)
    {
        Spec.Requires(0 <= index && index < @this.Size());
        Spec.Ensures<T>(r => Ghost.Of(r) == @this.Items()[index]);
        throw null!;
    }

    public static void Add(List<T> @this, T item)
    {
        Spec.Modifies(ObjSet.Of(@this));
        Spec.Ensures(@this.Size() == Spec.Old(@this.Size()) + 1);
        Spec.Ensures(@this.Items() == Spec.Old(@this.Items()).Update(Spec.Old(@this.Size()), Ghost.Of(item)));
        throw null!;
    }
}
```

- **Preconditions are proved** at every call (CSV1001), like any callee's.
- **A stub of yours replaces CsVerify's.** `ArgumentException.ThrowIfNullOrEmpty(value)` is read as code that throws
  for a bad argument, and at the start of a method as [that method's precondition](semantics.md#guard-clauses). If a
  guard should never throw anywhere, say so once in a stub, and every call of the guard itself must prove it:

  ```csharp
  [ContractsFor(typeof(ArgumentException))]
  public static class GuardContracts
  {
      public static void ThrowIfNullOrEmpty(string? argument, string? paramName)
      {
          Spec.Requires(argument != null && argument.Length > 0);
          Spec.Ensures(argument != null && argument.Length > 0);
          throw null!;
      }
  }
  ```

  A method with that guard then needs `Spec.Requires(value != null && value.Length > 0)` of its own, which its callers
  prove in turn: a guard whose stub has a precondition is not taken as one for the method.
- **A stub can make a guard.** One for a static `void` method of an exception class derived from `ArgumentException`,
  with a postcondition and no precondition, says what holds when it returns. A method that starts with it then has that
  as its precondition.
- **Postconditions are assumed, never proved.** A stub's contract is trusted, like `[Trusted]`. A wrong stub makes
  wrong things provable (`StubTests.StubContracts_AreTrusted_AndCounted` shows one). CsVerify's own stubs are tested
  against the real BCL instead ([below](#conformance-tests)). Every run counts the stubbed
  members its proofs used: the summary line ends with `, N library contract(s) assumed`, and `-v` lists them
  (`assumed System.Collections.Generic.List<T>.Add(T)`).
- **Frames.** A stub's `Spec.Modifies` says which objects' model state the member may change, as for source methods:
  the model functions of the types of the objects it names (a list's for `Spec.Modifies(ObjSet.Of(list))`). Without
  one, the member changes no model state, except that a constructor sets up the new object's. A caller with
  `Spec.Modifies` must cover what the stubbed callee changes (CSV1017).
- **Classes with state.** A class of a third-party library is specified as `List<T>` is: a `[Model]` for each part of
  its state, `[Pure]` getters equal to them, a constructor's stub that says what a new object's are, and a frame on
  each method and setter that changes them ([an example](#a-class-with-state)).
- **Generic classes and methods.** Their stubs are used as any other's, whatever the type arguments, your own type
  parameters included ([an example](#a-generic-class-with-state)). Where the type arguments are types whose code the
  verifier has none of (`int`, `string`), a call has exactly the effects its stub declares. Where one is a type of
  yours, or a type parameter, the member may run code of yours (its `Equals`), and is taken to do what that may do.
  Any type in the subset may be a type argument: `int?`, `decimal`, a struct, a tuple, a list, a delegate.
- **Arrays.** A stubbed member that may write arrays (one it is handed) writes only the arrays its `Spec.Modifies`
  names: `Array.Fill(a, 0)` leaves every other array as it was. A library method without a stub, handed an array, may
  still write any array.
- **Virtual members.** A stub may specify a virtual or abstract member (`TextWriter.Write`). A call through it gets the
  stub's contract and effects, plus whatever the overrides in your sources may do (a `TextWriter` subclass of yours
  that writes a field). Your overrides inherit the stub's contract, and are checked against it like any override
  ([Object-oriented code](objects.md#object-oriented-code)). The library's own overrides (`StreamWriter.Write`) keep
  the contract of the member they override: trusted, like the rest.
- **A library's class as a base.** Your class may derive from one (`class B : Abs`). Its overrides inherit the contracts
  of the members they override, as above. Its constructor calls the base's, which may run code of yours: a constructor
  that calls a virtual member runs your override before your constructor's body does. The library's
  [spec assembly](#a-librarys-own-contracts-spec-assemblies) says whether it may. Where it may, or there is no spec
  assembly, the base's constructor is taken to change anything, your new object too, unless your class overrides
  nothing and implements nothing that changes state and the constructor is handed nothing that does.
- **Async stubs.** A stub declared `async` (`public static async Task<int> ReadAsync(Stream @this, ...)`) specifies
  what awaiting the member gives: `Spec.Ensures<int>(r => r <= count)` is of the awaited value. A call of the member
  that is not awaited at once gets no contract. The conformance tests wait for the task.
- **Fresh results.** A postcondition `Spec.Fresh(r)` makes a returned array a new one, distinct from every array in
  scope (`list.ToArray()`).
- **`[Pure]` stubs** may be used in specifications (`l.Count`, `l[i]`, `d.ContainsKey(k)`, `string.IsNullOrEmpty(s)`).
  If one has a postcondition `r == E`, or `Ghost.Of(r) == E`, its value is E itself. So `l[i]` is the model's element,
  and a quantified fact about `l[j]` carries across a change to another element. A `[Pure]` stub has no effects
  (trusted).
- **`[Pure]` stubs of objects without a model.** A `[Pure]` stub of an instance member of a library class the
  verifier has no model of (`Uri.IsBaseOf`, `Stopwatch.IsRunning`), or of a library interface
  (`IReadOnlySet<T>.Contains`, `IFormatProvider.GetFormat`), is a function of its receiver, its arguments and the
  state, as a Dafny function without a body is a function of the heap. A call changes nothing, two calls in the same
  state give the same value, it may be used in specifications, and its postconditions are axioms of the function.
  Nothing says what such an object reads, so its value is known only until the state changes: a write to a field, an
  array or a collection, or a call that may write. A library call without a contract that is handed the object (or
  any other object without a model) may change it too, whatever the caller's `Spec.Modifies` says: a frame is of
  model state. If a class of yours overrides the member without `[Pure]`,
  the member is no function, and a call of it may change anything
  (`StubTests.PureStubs_OfLibraryObjects_AreFunctionsOfTheState`).
- **Bodies** are never run or verified. Write `throw null!`, assigning `out` parameters first if a postcondition names
  them (C#'s definite assignment applies under `CSVERIFY_SPEC`).
- **Precedence.** For the same member, a stub in your sources wins over one of the library's
  [spec assembly](#a-librarys-own-contracts-spec-assemblies), and that over CsVerify's.
- **Mistakes are errors.** A stub method that matches no member (a typo, a wrong parameter type, a missing `@this`) is
  reported as CSV1021, so it can't leave a member silently unspecified.
- A stub generalises `[ContractClassFor]` ([Object-oriented code](objects.md#object-oriented-code)), which specifies the
  interfaces and abstract classes of your own sources.

## Model functions: `[Model]`

A library object's state is hidden. A model function names some of it as ghost state:

```csharp
[Model] public static Seq<T> Items<T>(this List<T> list) => throw null!;
[Model]
public static int Size<T>(this List<T> list) { Spec.Ensures<int>(r => r >= 0); throw null!; }
```

A model function is static. Its first parameter is the object, of a reference type (or a value of a library's struct,
[below](#a-librarys-struct)). It may take a second parameter, a
key (a value at each index or key), and then it may not return a ghost collection. To the verifier it is a ghost field
of the object, which stubs read and change and specifications read. Like a field, it changes only through calls that
may write it: a stubbed member within its `Spec.Modifies`, or a library method without a stub that is handed something
that may lead to the object (CsVerify cannot know what such a method does). Its own `Spec.Ensures` hold of every value
it has (trusted). Model functions are ghost: calls to them are specification only, and erased.

Without model functions, a library property was a new unknown value at each read in code, and could not appear in a
specification (CSV1900, CSV1901). With a `[Pure]` stub defined by a model, `l.Count` is a function of the list's state.

### A class with state

A package's `Counter`, whose sources the verifier doesn't have, and its contracts, in yours:

```csharp
[ContractsFor(typeof(Counter))]
public static class CounterContracts
{
    [Model] public static int Total(this Counter counter) => throw null!;

    public static Counter @new(int start)
    {
        Spec.Requires(start >= 0);
        Spec.Ensures<Counter>(r => r.Total() == start);
        throw null!;
    }

    [Pure]
    public static int get_Value(Counter @this)
    {
        Spec.Ensures<int>(r => r == @this.Total());
        throw null!;
    }

    public static void Add(Counter @this, int n)
    {
        Spec.Requires(n >= 0);
        Spec.Modifies(ObjSet.Of(@this));
        Spec.Ensures(@this.Total() == Spec.Old(@this.Total()) + n);
        throw null!;
    }
}

public static void Use(Counter other)
{
    Spec.Requires(other.Value == 7);
    var c = new Counter(3);         // new Counter(-1): CSV1001
    c.Add(2);
    Spec.Assert(c.Value == 5);
    Spec.Assert(other.Value == 7);  // another object's state is as it was
}
```

The new object is distinct from every object there was. A constructor without a stub (or whose stub only marks its
parameters) makes an object of which nothing is known. A stub the verifier can't use is reported at its calls
(CSV1902), never passed over: [Limitations](limitations.md) says which.

### A generic class with state

A generic class's stubs and models have its type parameters. A model is of the class constructed with the model's own
type parameters (`Box<T>`, not `Box<int>`), and gives a `T`, a `Seq<T>`, or a type that has no type parameter in it:

```csharp
public static class BoxModels
{
    [Model] public static T Content<T>(this Box<T> box) => throw null!;
}

[ContractsFor(typeof(Box<>))]
public static class BoxContracts<T>
{
    public static void Put(Box<T> @this, T value)
    {
        Spec.Modifies(ObjSet.Of(@this));
        Spec.Ensures(Ghost.Of(@this.Content()) == Ghost.Of(value));
        throw null!;
    }
}
```

### A library's struct

A struct is a value: a copy of it is another, and nothing changes it but a member called on the variable it is in. So
a model of a struct is a function of its value, which no call changes, and a member that changes the struct says so by
taking `@this` by `ref`, as C# itself passes it:

```csharp
[ContractsFor(typeof(Point))]
public static class PointContracts
{
    [Model] public static int Across(this Point p) => throw null!;

    [Pure]
    public static int get_X(Point @this) { Spec.Ensures<int>(r => r == @this.Across()); throw null!; }

    public static void Move(ref Point @this, int dx)
    {
        Spec.Ensures(@this.Across() == Spec.Old(@this.Across()) + dx);
        throw null!;
    }
}

public static void Use(Point p)
{
    Spec.Requires(p.X == 1);
    var q = p;
    q.Move(2);
    Spec.Assert(q.X == 3 && p.X == 1);   // the copy moved
}
```

- Its public fields need nothing in the stub (`v.X = 2` leaves `v.Y` as it was). A field written may be one a model or a
  member is of, so what those give is unknown after it, unless a contract says it of the fields: `r == @this.X * 2`.
- A postcondition of a `ref @this` member says everything the caller knows of the new value: what it leaves out (`Y`
  above, had `Point` one) is unknown after the call.
- A stub that takes `@this` by value is for a `readonly` member or a `[Pure]` one. For any other its calls are not
  verified (CSV1902), as C# lets such a member change the struct. Nor is a call of a member that is neither `readonly`
  nor stubbed.
- A struct that holds a reference to an object (`Memory<T>` does) may give different answers as the object changes.
  Don't write a model of such an answer: a `[Pure]` member without one is a function of the value and the state.
- `default(Point)` is one value, of which nothing is known. Nothing says that two values are the same or different but
  what the stubs say.
- A struct with no stub class of yours is as before: its values are not in the subset.

## A library's own contracts: spec assemblies

A library verified with CsVerify has its contracts in its sources, which its users don't have. It can ship them as a
*spec assembly*: `Acme.Ranges.Spec.dll`, beside `Acme.Ranges.dll`, with the contracts of its public members as
`[ContractsFor]` stubs, and no code. (.NET's Code Contracts did the same with its reference assemblies,
`Acme.Ranges.Contracts.dll`.) In the library's project:

```xml
<PropertyGroup>
  <CsVerifySpecAssembly>true</CsVerifySpecAssembly>
</PropertyGroup>
```

```bash
dotnet pack -c Release -p:CsVerifyEnabled=true
```

The build writes it to `bin/<configuration>/<framework>/spec/`, and the package has it at `lib/<framework>/spec/`.
**Pack with `CsVerifyEnabled=true`:** the library's users trust these contracts, and with it a contract that isn't proved
stops the pack.

**Its users do nothing.** A project that references the CsVerify package and the library's finds `spec/X.Spec.dll` (or
`X.Spec.dll`) beside each `X.dll` it references. The verifier takes its stubs, the analyzers its `[Pure]` members, and
nothing of it is copied to the output. So does `dotnet csverify`, given a project. A spec assembly from elsewhere works as
an ordinary reference too (`<Reference Include="Acme.Ranges.Spec.dll" Private="false" />`).

**Target frameworks.** The CsVerify package has its assembly for `net10.0` alone. A library for `net8.0;net10.0` is verified,
and has its spec assembly, for `net10.0`; for `net8.0` it is [built erased](erasure.md), without its contracts
(`netstandard2.0` isn't supported):

```xml
<PropertyGroup>
  <CsVerifySpecAssembly Condition="'$(TargetFramework)' == 'net10.0'">true</CsVerifySpecAssembly>
  <CsVerifyErase Condition="'$(TargetFramework)' == 'net8.0'">true</CsVerifyErase>
</PropertyGroup>
```

**What is in it.** `Acme.Ranges.Spec.cs`, written beside it, is its source, to read:

| in the library | in the spec assembly |
|---|---|
| a contract over public members and parameters | the same contract |
| a private field in it (`_count`), or an auto-property | a [model function](#model-functions-model) of the object, or of the struct's value |
| a property with a setter | what the setter sets: the property's model, and nothing else |
| a struct's member that may change it | a stub that takes `ref @this`; one that doesn't change it says so |
| a generic class's, interface's or method's contract | the same, with its type parameters |
| a record's own constructor | what it sets: each parameter's property |
| an immutable type's `[Invariant]` | what its record's own constructor requires, and what every object of it is known to have |
| a private constant, a private `[Pure]` or expression-bodied function | its value, its definition written out |
| a public `[Pure]` or expression-bodied function | a `[Pure]` stub, with its definition where it is one expression (not an `[Opaque]` one's) |
| an interface's or abstract member's contract class | the contract, on the member |
| what a member changes, and its [default frame](objects.md), with a contract or without | the member's header, `[SpecHeader]` |

So a private field's name and type, and such functions' expressions, are visible to who reads it; no other code is.

**Headers.** A proof of the library's gives each member what Boogie calls a procedure's header: its contract, the objects
it may change, and which of their state. A stub has words for the first. The rest is a table of attributes in the spec
assembly, a line for each member a user can call or implement:

```csharp
[assembly: SpecHeader("M:Acme.Person.Birthday", Writes = new[] { "Acme.Ranges_Contracts.StateOf.Acme_Person_Age" }, WritesHidden = true)]
[assembly: SpecHeader("M:Acme.ISource.Next", Frame = "Nothing", WritesAnything = true)]
[assembly: SpecHeader("M:Acme.IRule.Limit", ReadsOnlyOwnState = true)]
```

So a call of `Birthday()`, which has no contract, keeps the person's `Name`; and a class of yours that implements `ISource` is
held to changing nothing in `Next()`, which the library's own proofs of code that calls it count on. The library's proofs may
keep `rule.Limit()` through such a call, so a class of yours whose `Limit()` reads a static field that changes, or a stream, is
reported (CSV1018). You write none of this.
A stub of your own for a member replaces the library's stub and its header.

**What is left out** is reported as a warning at the member, CSV1038, with the reason. What that means depends on who
relied on the clause:

- **a postcondition or a frame of a member that is only called:** its users know less (of a frame, that it may change what
  its header says, of any object);
- **a precondition:** the library's proof counts on it, and a caller couldn't prove it, so a method that calls the member is
  not verified (CSV1902). The same of what a type's invariant asks of a constructor, and of an `init` property of a type
  that has one;
- **any clause of a member that others can implement or override:** the library's proof counts on it of every
  implementation, so there may be none outside the library (CSV1018, at the class).

Left out are:

- what names static state, a field whose type isn't public, or a public field that isn't `readonly`;
- operators, iterators, parameters by `ref` or `in`, and members of a type nested in a generic one;
- in a generic class, what names a private field whose type is made of a type parameter (`List<T>`, `T[]`; one of type `T`
  is fine): name a public member that reads it (`Count`). And the definition of a function that asks what `T` is
  (`typeof(T)`, `x is int`);
- contracts of permissions, views, ghost values and locks; private recursive functions; functions of an array's cells;
- lemmas, `[GhostFunction]`s and `[Predicate]`s, which a library's users can't use in their own proofs.

Without MSBuild, `csverify spec` writes one (`csverify spec -h`).

## Library models of EF contexts: `[ModelOf]`

A library's `DbContext` (ASP.NET Core Identity's `IdentityDbContext`) configures its entities in its own
`OnModelCreating`, compiled code the verifier doesn't read. A class marked `[ModelOf(typeof(C<,>))]` is that method
written out in EF's fluent API, generic in the library context's type parameters, in the same order: the verifier reads
its calls as it reads the program's configuration, with the type arguments of the program's context. CsVerify ships
one for Identity (`src/CsVerify.Spec/Ef/Identity`), compiled in when the program references Identity's EF Core
stores; [Entity Framework Core](entity-framework.md#the-model) says what an entity no model describes is.

## CsVerify's BCL contracts (`CsVerify.Bcl`)

The stubs are in [`src/CsVerify.Spec/Bcl`](../src/CsVerify.Spec/Bcl). They are part of the `CsVerify` package (so a
normal build, and the analyzers, see the model functions), and the verifier compiles them in from source.

| type | models | members |
|---|---|---|
| `List<T>` | `Items()`: `Seq<T>`, `Size()` | constructors, `Count`, the indexer (get and set), `Add`, `Insert`, `AddRange` (keeps the elements, and adds those of an array, a `List` or a list interface in order; of another sequence, grows), `RemoveAt`, `RemoveRange`, `Clear`, `Reverse`, `Sort` (frame and count), `ToArray`, `GetRange`, `IndexOf`, `Contains`, `Remove(T)` (by `Spec.Equal`: below), `GetEnumerator`; `foreach` (below) |
| `Array` | the arrays' contents (built in) | `Empty`, `Fill` (whole and a range), `Reverse<T>`, `Copy` (bounds, the frame, and the destination's other elements), `Resize` (the new length), `IndexOf<T>` (its range), `Sort<T>` (the frame) |
| `Dictionary<K, V>` | `Domain()`: `Map<K, bool>`, `Entries()`: `Map<K, V>`, `Size()` | constructors (with a capacity too), `Count`, `ContainsKey`, the indexer (get and set), `Add`, `TryAdd`, `Remove` (and with the value out), `TryGetValue`: keys compare as the dictionary does (below) |
| `IReadOnlyList<T>`, `IList<T>`, `IReadOnlyCollection<T>`, `ICollection<T>` | a `List`'s, an array's (built in) | `Count`, the indexer (get and set), `Contains`, `IndexOf`, `Add`, `Insert`, `RemoveAt`, `Remove`, `Clear`, and `foreach`: by what the object is (below) |
| `HashSet<T>` | `Members()`: `Map<T, bool>`, `Size()` | constructor, `Count`, `Contains`, `Add`, `Remove` (their results), `Clear` |
| `Stack<T>` | `Items()` from the bottom, `Size()` | constructor, `Count`, `Push`, `Pop`, `Peek` (not empty: a precondition), `Clear` |
| `Queue<T>` | `Items()` from the head, `Size()` | constructor, `Count`, `Enqueue`, `Dequeue`, `Peek` (not empty: a precondition), `Clear` |
| `StringBuilder` | `Size()` (its `Length`; the characters are not modeled) | constructors, `Length` (get and set), the indexer (its range), `Append` (`char`, a repeated `char`, `string`, part of a `string`, `StringBuilder`, `int`, `long`, `object`), `AppendLine`, `Insert(int, string)`, `Remove`, `Clear`, `ToString` (whole and a range): each `Append` returns the builder |
| `TextWriter` | | `Write`, `WriteLine` (for `string`, `char`, `int`, `long`, `bool`, `object`, format strings, a `char[]` range) and `Flush`: they change nothing modeled |
| `Stream` | | `Read(byte[], int, int)` and `ReadAsync(byte[], int, int)` (an async stub): the range is in the buffer, only the buffer changes, at most `count` bytes are read |
| `ArgumentException` | | `ThrowIfNullOrEmpty`, `ThrowIfNullOrWhiteSpace`: the argument is not null and not empty (not white space) when they return; at the start of a method, its [precondition](semantics.md#guard-clauses) |
| `MemoryExtensions` | spans (built in) | `IndexOf`, `LastIndexOf`, `IndexOfAny` (their ranges), `SequenceEqual` (equal lengths when true), `StartsWith` (the prefix fits): what they say of elements would depend on `T`'s `Equals` |
| `BinaryPrimitives` | | `Read{Int16,UInt16,Int32,UInt32,Int64}{Big,Little}Endian`: the span holds the bytes |
| `string` | its `Length` and characters (built in) | exact on characters: `IsNullOrEmpty`, `IsNullOrWhiteSpace`, `Substring`, `Concat(string, string)`, `StartsWith` and `EndsWith` (`char`, or `StringComparison.Ordinal`), `Contains`, `IndexOf(char)`, `LastIndexOf(char)`; nothing about characters: `StartsWith(string)`, `EndsWith(string)` (culture), `Trim`, `ToUpperInvariant`, `ToLowerInvariant` |
| `int` | | `Parse(string)`, `TryParse(string, out int)` |
| `Math` | | `Clamp` and `Sign` for `int` and `long` |
| `Random` | | `Next()`, `Next(max)`, `Next(min, max)`: in the range asked for (an argument out of range, the precondition `Next` throws for) |
| `RandomNumberGenerator` | | `GetInt32(to)`, `GetInt32(from, to)`: in `[from, to)`, an empty range a precondition |

`Seq.Contents(a)` is an array's elements whatever its type, for contracts over `System.Array`, whose elements C# cannot
index. Compare them with each other, not with typed values. `Array.Copy` says nothing of the elements it copies,
because it converts between element types (`int[]` to `long[]` or `object[]`), and the converted values are not the ones
stored.

**A collection changed while it is enumerated.** `List`, `Dictionary`, `HashSet`, `Stack` and `Queue` each have a
`Version()` model, which a change of the collection (within its stub's `Spec.Modifies`) may change. An enumerator
remembers its collection and the version from `GetEnumerator`, and each `MoveNext` requires the version to be the same
still. Otherwise it would throw `InvalidOperationException` ("Collection was modified"), and that is reported (CSV1001):

```csharp
foreach (var x in list) { if (x > 0) list.Add(x); }   // reported: the next MoveNext throws
```

In a `foreach`, "the version is still the enumerator's" is inferred as a loop fact. It holds where the loop changes
another collection (one shown to be different), or changes this one and leaves at once (`break`): the next `MoveNext`
is what fails, and it never runs. `Dictionary.Remove`, and overwriting an existing key's value (`d[k] = v`), keep the
version, since both are allowed during enumeration from .NET Core 3.0 on. The conformance tests check that against
the collections' own `_version`. A `foreach` through an interface, or over a query, checks the version of each collection
it enumerates in the same way.

A dictionary's `Keys` and `Values` are views of it: their enumerators check the dictionary's version, and their
`Count` is its `Count`. In a `foreach` over a dictionary, the current pair is one the dictionary has
(`d.ContainsKey(kv.Key)`, `d[kv.Key] == kv.Value`); over its `Keys`, the current key is one of them. So
`foreach (var kv in d) d[kv.Key] = 0;` is fine, and `foreach (var k in d.Keys) d[k + 1] = 0;` is reported.

**Lists through their interfaces.** `Count` and the indexer of `IReadOnlyList<T>`, `IList<T>`,
`IReadOnlyCollection<T>` and `ICollection<T>` read what the object is. For a `List<T>` they read its models, so a list
passed as an `IReadOnlyList<T>` keeps its facts, and a change made through the list is seen through the interface.
A `Queue<T>` is read in its order too; of a `Stack<T>`, a set or a dictionary the count is known, and not the order.
For an array they read its length and cells. For anything else (a library wrapper, a collection the verifier does not
model) they read a function of the heap and the model state, which is the same between two reads and changes whenever
those might. The indexer's range is checked as the list's (CSV1003). If a class of the program implements one of these
interfaces, that last case is an unknown value at each read, since the program's own list could change in ways no
model follows.

`Contains` and `IndexOf` search as `Spec.Equal` compares, over the same reads. Writes (the indexer, `Add`, `Insert`,
`RemoveAt`, `Remove`, `Clear`) change, by what the object is:
- a `List`'s models, as its own contracts say;
- an array's cells for the indexer. The other writes throw `NotSupportedException`, since arrays are fixed-size.
- anything at all for another collection, as a library call without a contract may.

A `foreach` over an `IReadOnlyList<T>` or `IList<T>` whose loop changes nothing the list may be (and when the program implements no
list of its own) runs over `Count` and the indexer, like a foreach over an array: `Spec.Index(x)` is its index, it ends
by itself, and its enumerator's `Dispose` is taken to do nothing. Library collections are trusted to enumerate as they
index.

**Comparers.** A `HashSet<T>`'s members and a `Dictionary<K, V>`'s keys, in the contracts, are the values it answers
for: `k` is one where `Contains(k)` or `ContainsKey(k)` is true. `new HashSet<string>(StringComparer.Ordinal)` compares as
one made without a comparer does. After `new HashSet<string>(StringComparer.OrdinalIgnoreCase)` a write says what the
collection answers at the key written, and of the others only those of another length, which that comparer never takes
for equal: `h.Add("x")` may change `h.Contains("X")`, not `h.Contains("xy")`. A program
that makes such a collection knows as little of a set or a dictionary of strings it is handed, which may be one; of
those it makes without a comparer it knows all it did (`ComparerTests`).

**Sets and dictionaries through their interfaces.** The queries of `IReadOnlySet<T>` and `ISet<T>` (`Contains`,
`IsSubsetOf`, `IsSupersetOf`, `IsProperSubsetOf`, `IsProperSupersetOf`, `Overlaps`, `SetEquals`) and of
`IReadOnlyDictionary<K, V>` (`ContainsKey`, the indexer, `TryGetValue`, `Count`) are `[Pure]` stubs of that kind:
functions of the state. So `if (Seen.Contains(id)) return;` changes nothing, and `Seen = new HashSet<int>(Seen) { id }`
changes only the new set. Where the object is known to be a `HashSet<T>` or a `Dictionary<K, V>` (it was made in the
method, or is a field of that type returned as the interface), a query's value is that collection's own:
after `IReadOnlySet<int> s = h;`, `s.Contains(1)` is `h.Contains(1)`. The indexer requires `ContainsKey(key)`
(CSV1001), and `TryGetValue` gives the indexer's value where it returns true. A set's `Count` is read as a list
interface's. `ISet<T>`'s writes (`Add`, `Remove`, `UnionWith`) are calls without a contract, which may change
anything. What a copy of a set behind an interface holds (`new HashSet<int>(Seen)`) is not said, since the comparer of
what is behind it is unknown; a copy of a `HashSet<T>` holds what that one holds
(`InterfaceTests.SetsAndDictionaries_AreRead_ThroughTheirInterfaces`). A `[Pure]` member of yours that reads one
(`[Pure] bool Has(int x) => Seen.Contains(x)`) is a function of the state as well, defined by its body, and may state a
contract that reads it. A lemma's call changes nothing, so what a query answered before it, it answers after.

**LINQ's definitions.** LINQ is not specified with contracts but defined: each `System.Linq.Enumerable` member
(and `List`'s predicate methods) has a definition in `CsVerify.Bcl` (`src/CsVerify.Spec/Bcl/Linq.cs`), a method of a
`[ContractsFor(typeof(Enumerable)), Comprehensions]` class written with `CsVerify.Q`'s comprehensions:

```csharp
public static IEnumerable<T> Where<T>(IEnumerable<T> source, Func<T, bool> predicate) =>
    Q.For(source, x => Q.If(predicate(x), Q.Yield(x)));

public static T First<T>(IEnumerable<T> source, Func<T, bool> predicate)
{
    Spec.Requires(Q.Count(Where(source, predicate)) > 0); // (else InvalidOperationException)
    return Q.At(Where(source, predicate), 0);
}
```

`Q.For(s, x => body)` is the body's elements for each x of s, one after another, `Q.If(c, q)` is q where c holds and
nothing otherwise, and `Q.Yield(v)` is v alone; `Q.Count`, `Q.At`, `Q.Range`, `Q.Fold`, `Q.Scan`, `Q.Sort`/`Q.ThenSort`
(stable), `Q.Group(key, k => elements)` (a group: its key and its elements, one at least) and `Q.Objects(s)` (a
sequence that doesn't say its elements' type, `System.Collections.IEnumerable`, as one of objects) are the rest. What a
body yields may itself be a comprehension or a group, one for each x (`GroupBy`'s groups, `GroupJoin`'s matches). A definition's Spec.Requires is where the member throws (proved at each call), and
its Spec.Ensures are facts of its result (Min and Max are no larger, and no smaller, than every element: induction the
solver would not do). The verifier reads a definition at what the call is given (Lowering.Linq): it puts the comprehension
into the normal form of Cheney, Lindley and Wadler's "A Practical Theory of Language-Integrated Query" (ICFP 2013),
whose sources are never comprehensions and whose conditions in a row are one (their union rule, which reorders, is not
used, so LINQ to Objects' order is kept), and compiles that into its encodings: a filter for each condition, sequences
one after another for each nested For. The definitions are code that runs (`Q` is written without System.Linq), and
`QueryConformanceTests` runs each against the member it defines on random inputs: the same elements in the same order,
a throw exactly where its precondition fails, its Ensures holding. Adding a member is adding its definition there.

`OfType` and `Cast` take a sequence that doesn't say its elements' type, so their definitions test and cast:

```csharp
public static IEnumerable<R> OfType<R>(System.Collections.IEnumerable source) =>
    Q.For(Q.For(Q.Objects(source), x => Q.If(x is R, Q.Yield(x))), x => Q.Yield((R)x!));
```

which is `Where(x => x is R).Select(x => (R)x)`, as Dafny's `seq` of the `x as Dog` of the elements that are one.
The reader has the elements at the type the call's source has them (`animals.OfType<Dog>()`: an `Animal` each), and
`x is R` and `(R)x` at the type the call has for `R`: an instance of the class, or a case of the data type. A test
for a type the source's elements already are is whether the element is null (`dogs.OfType<Animal>()`,
`dogs.Cast<Animal>()`); `Cast`'s precondition is that every element is one or null (CSV1001 at the call, where the
member would throw as it is enumerated). The elements must be references: a value as an object is a box of it, so
`ints.OfType<int>()` and a test for a value type are not translated.

A lambda a definition applies is checked where it is applied: on the element the comprehension binds, under the
conditions before it. So `rows.Where(r => r.N != null).Select(r => r.N!.Value)` needs no precondition (what the
filter kept is what the selector is given), a lambda over a list's elements uses what is known of them, and one that
divides by a captured variable is checked with that variable's value there. Such a lambda is not verified on its own
for every argument; a failure in it is reported at the lambda.

**Your own operators, as definitions.** A static class of the program's marked `[Comprehensions]` holds operators
that are their own definitions, as a function is in Dafny: read where they are called, by the same reader, with the
call's types (so generic ones need nothing more), and with the lambdas they are given checked on what they apply them
to there:

```csharp
[Comprehensions]
public static class Ops
{
    public static IEnumerable<R> Each<T, R>(this IEnumerable<T> xs, Func<T, R> f) => Q.For(xs, x => Q.Yield(f(x)));
    public static IEnumerable<R> KeepThen<T, R>(this IEnumerable<T> xs, Func<T, bool> p, Func<T, R> f) => xs.Where(p).Select(f);
    public static T Nth<T>(this IEnumerable<T> xs, int n)
    {
        Spec.Requires(0 <= n && n < Q.Count(xs));
        return Q.At(xs, n);
    }
}

rows.KeepThen(r => r.D != 0, r => 10 / r.D)   // verified: the filter's condition is known in the selector
```

A member's body is statements `Spec.Requires`, locals and one `return`, of `Q`'s constructs, other definitions
(LINQ's members and the program's), and the lambdas it is given, applied; a lambda of its own only binds an element
(`Q.For`'s, a fold's step). Its `Spec.Requires` is proved at each call. It states no `Spec.Ensures`: what it gives is
what its body gives. A method outside such a class whose body calls `Q` is one too. A class marked
`[ContractsFor(typeof(X)), Comprehensions]` defines a library's members the same way, and is trusted, as stubs are.
The other way to write an operator is a method with a contract over its delegate (see
[Delegates](specifications.md#delegates)): its body is hidden from its callers, and verified against the contract.

**LINQ.** Over a `List`, an array, an `IReadOnlyList<T>` or an `IList<T>` (read as above), `Count`, `Any`, `All`,
`Contains`, `First`, `FirstOrDefault`, `Last`, `LastOrDefault`, `ElementAt`, `ToList` and `ToArray`, and `List`'s `Find`,
`FindIndex`, `Exists` and `TrueForAll`, are exact. A predicate that is a pure lambda (an expression with no assignments,
calling only `[Pure]` members: `x => x > k`, `s => s.Length == 3`) is inlined as a condition on each element, so
`a.First(x => x > 5)` is the first element above 5 and `a.All(x => x > 0)` a quantifier. What would throw (`First` of a
sequence with no match, `ElementAt` past the end) is reported (CSV1001). The lambda's own obligations are checked where
the member's definition applies it, of the element it is given there: in `xs.Where(t => t.Owner != null)
.Select(t => t.Owner!.Value)`, the selector's `t` passed the filter. A lambda that makes an object
(`x => new Dto { V = x }`, a constructor that runs only its class's initializers, each a function, and an initializer
of auto-properties) makes a new object
of each element it is applied to, in any member read so: `Select`, a `Zip`'s or a `Join`'s result selector, a
`Select` inside a `SelectMany`'s lambda. The objects are different, none is one there was before, and each has the
values the lambda gave it; a member it doesn't set has its own initializer's value (`public int Kind { get; set; } = 3;`),
or its default. A value that makes an object makes a new one of each: `public List<int> Items { get; } = new();` is
an empty list of each object's own, by `List<T>`'s constructor's contract. With another lambda, or another source, the call is a library call as before.

A lambda may ask a collection (`x => known.Contains(x)`, `x => names.ContainsKey(x)`: a function of the collection
and the value) and may state a precondition (`x => { Spec.Requires(x > 0); return 10 / x; }`), which is checked
of each element the definition applies it to (CSV1001). `Enumerable.Range`, `Repeat` and `Empty` are their
definitions too, and `Order` and `OrderDescending` are sorts by the element itself.

A query that isn't enumerated where it is made (returned, handed to a method) runs its lambdas later, on whatever
its source then holds. So each of its lambdas is verified on its own, of any element: `return a.Select(x => 10 / x);`
reports the division (CSV1009) whatever is known of `a` there, and a lambda that states a precondition is refused
(CSV1029). Its element is still one its source gives: past a filter it met the predicate (the stages run one after
another for each element, and a pure predicate changes nothing in between), and past a map it is what the selector
gave of some element. So `Where(t => t.Owner != null).Select(t => t.Owner.Name)` verifies, returned. Past a stage
that reads its whole source first (`OrderBy`, `Reverse`, `Distinct`, `ToList`) the program may have run between the
predicate and the lambda, so only what is of the element alone is still known (`x != 0`), not what reads an object
or a captured variable. An index a lambda takes (`Select((x, i) => ...)`) is from 0 and below `int.MaxValue`; a
filter of the element and its index held of the element at some index; and a fold's step is given an element of its
source, its accumulator anything. A sort kept as a value is such a query, as `IEnumerable<T>` or as the `IOrderedEnumerable<T>`
it is (`return a.OrderBy(x => x);`). A query kept in a local and enumerated later in the same method is read where
it is enumerated, of what its source holds then. A sequence that is some other value (a call's result, a field's,
a property's: `Sorted(a).Count()`) is some elements of its type, how many and which not known.

`Sum`, `Min`, `Max` and `Average` of `int`, `long` or `double` elements (or of a pure selector's values of those
types), `LongCount` and `Aggregate` (with a seed, a result selector, or neither) are exact too: a running total,
minimum, maximum or accumulator, defined one element at a time. `Sum` of integers checks its additions, as .NET
does, so a partial sum out of range is reported (CSV1001, it would throw `OverflowException`); `Min`, `Max`,
`Average` and an unseeded `Aggregate` of an empty sequence are reported (they throw `InvalidOperationException`).
Over `double` the arithmetic is IEEE's ([Floating point](semantics.md#floating-point)): `Sum` adds in order from 0.0,
rounding each step, so `{ 0.1, 0.2 }.Sum()` is not 0.3; `Min` is NaN if any element is, and `Max` skips NaN unless all
are; `Average` is the sum over the count, but for the sign of a zero (.NET adds from 0.0 or from the first element
by the source's kind, so an average of `-0.0`s is either zero). Over `decimal`, `Sum` adds in order from 0, each sum
as decimal `+` gives it (rounded to what a decimal holds). Sums and bounds that need induction over an unknown
length (a `double[]` of 2.0s averages to 2.0) are not proved. `Min` and `Max` of `DateTime`s, `DateOnly`s,
`TimeOnly`s and `TimeSpan`s are the first and the last in time. Of nullable integers
or times they pass nulls over, and are null where nothing else is left. `float`, `decimal`, nullable sums and comparers are
library calls.

**Lazy LINQ.** `Select`, `Where`, `Take` and `Skip` (with pure lambdas, over what the verifier reads or over each
other) make views. A view is read when it is enumerated: by the eager methods above, `ToList`, `ToArray`, or a
`foreach`. It reads its source as it is then, and runs its lambda then, on what it captures as it is then. So
`var q = list.Select(x => x); list.Add(5); q.First()` is 5. A `Select`'s elements are its selector's values. A
`Where`'s elements are the matching ones, in order and all of them: `a.Where(x => x > 5).Count()` is exact. A
`foreach` over such a chain, whose loop changes nothing the chain reads, runs over the view like a foreach over an
array. A view kept in a variable is known in its own method only.

A `foreach` runs its body between the elements, and the query goes on in the state the body leaves. Where the body
may change what the query reads (an element of the source, a field a lambda reads, a captured variable), each element is
read, and each lambda checked, in the state it is reached in:

```csharp
foreach (var x in a.Select(y => 10 / y)) { a[1] = 0; }                    // reported: division by zero, at the second element
foreach (var x in a.Where(y => y != 0).Select(y => 10 / y)) { a[1] = 0; } // verified: the filter runs then too
foreach (var o in orders.Where(o => o.Open)) { o.Open = false; }          // verified
foreach (var x in a.Select(y => 10 / y).ToList()) { a[1] = 0; }           // verified: all read before the loop
```

Some operators read a source to its end before they give their first element, so the body can't change what they read: the
sorts, `Reverse`, `GroupBy`, the inner source of a `Join` or `GroupJoin` (the outer one of a `RightJoin`), and the second of
`Intersect` and `Except`. Their definitions say so (`[Buffers]`), and the conformance tests check it against .NET.

These make views too, read the same way:

- `Select((x, i) => ...)` with the element's index.
- `Distinct()`: the first occurrence of each value, in order, by `EqualityComparer<T>.Default` (as `Spec.Equal`).
- `OrderBy` and `OrderByDescending`, then `ThenBy` and `ThenByDescending`: a permutation of the source, stable, in
  the keys' order (the first key, then the next among equal ones) where the keys are integers, chars or enums. From
  the first key of another type (strings, which order by culture) on, only the keys before it are known. A `ThenBy` of an
  order made elsewhere (a helper's `IOrderedQueryable<T>`) is a permutation too, in an order not known.
- `Zip(other, (x, y) => ...)`: the selector's values on the pairs at each index, as many as the shorter source has.
- `Join(inner, x => key, y => key, (x, y) => ...)`: for each outer element in order, the inner elements with an equal
  key (by `EqualityComparer<TKey>.Default`; a null key matches none), in order. It is a filter over all the pairs, the
  normal form of a join comprehension in Cheney, Lindley and Wadler's "A Practical Theory of Language-Integrated Query"
  (ICFP 2013).
- `LeftJoin` and `RightJoin`: the same, with each element that matches none paired with default, in its place. The
  result selector is given both kinds of pair: `(r, t) => t.W` is reported (a row with no match has `t` null),
  `(r, t) => t == null ? 0 : r.D / t.W` is checked of the matches.
- `SelectMany(x => x.Items)`, where the inner sequence is a List, an array or a list interface: the inner sequences one
  after another; `SelectMany(x => ..., (x, y) => ...)` the result selector's values on each pair.
- `GroupBy(x => key)`: the groups in the order their keys first appear, each with its key (`g.Key`) and its elements,
  the source's with that key, in order. With an element selector, a group's elements are its values; with a result
  selector, `(k, g) => ...` is applied to each key and its elements. A group is a value like any other: the first
  one (`First().Key`), each one of a `foreach` (which may contain a `foreach` over the group), one a lambda is
  given (`Select(g => g.Sum())`, `ToDictionary(g => g.Key, g => g.Count())`). What a lambda does with a group is
  checked of the groups it is given, so `g.First()` needs no check (a group has an element) and `100 / g.Key` is a
  division by what the key selector gave. Where a group comes from elsewhere (a method's `IGrouping<TKey, T>`
  parameter), it has one element at least, and its `Key` is some value, not null where `TKey` isn't nullable: the
  key selector's return is checked against it.
- `GroupJoin(inner, x => key, y => key, (x, ys) => ...)`: for each outer element in order, the selector applied to it
  and its matches, the inner elements with an equal key (not null), in order. The selector is checked of the
  matches it is given (`ys.First()` where each outer element has one).
- A `HashSet<T>` as a source (and in a `foreach` that changes nothing): its `Count` elements, each a member and none
  twice, in the order its enumerator gives, of which nothing else is known.
- `Concat`, `Reverse`, `Append`, `Prepend`, `DefaultIfEmpty`, `TakeLast`, `SkipLast`, `TakeWhile`, `SkipWhile`,
  `Where` and `SelectMany` with an index, `Index`, and `Zip(other)` into tuples `(First, Second)`.
- `OfType<T>()`: the elements that are a `T`, in order, each as one; `Cast<T>()`: each element as a `T`, which each
  must be, or null (CSV1001). Of objects of the program's classes and data records.
- `DistinctBy`, and the set operations `Union`, `Intersect`, `Except` (and their `By` forms): each value (key) once,
  in the order it first appears, by `EqualityComparer<T>.Default`.

`Single` and `SingleOrDefault` (with or without a predicate or a default) need exactly one, or at most one, element;
`SequenceEqual` is element by element; `MinBy` and `MaxBy` are the first element with the least or greatest key (a
stable sort's first): of an empty source they give null where the elements' type has one (a reference, a nullable
value) and throw otherwise, as .NET's do, and they say only "some element" for keys the verifier does not order. `ToDictionary` is a precondition only:
no key is null, and none repeats (else it throws); the dictionary is a library value. `ToHashSet` is a new
`HashSet<T>` whose members are the elements: `Contains` is whether some element is that value, and `Count` is the
number of elements where no two are the same, at most that otherwise.

A lambda may call these members itself, on a list or an array of its element or on the group it is given:
`rows.Select(r => r.Parts.Count(p => p > 5))`, `rows.Where(r => r.Parts.Any())`, `(k, g) => g.Sum()`. The call is
read by its definition there, one comprehension for each element, and what it requires is the lambda's to show:
`rows.Select(r => r.Parts.First())` reports that `First` may find no element, in the lambda, unless every row is
known to have a part (a `Where(r => r.Parts.Count > 0)` before it is enough).

**Query syntax** is the method calls it stands for (C#'s translation): `from x in a from y in b select e` is
`SelectMany` with a result selector, `join ... into` a `GroupJoin`, `group ... by ... into g` a `GroupBy`. A `let`, or
a second `from` followed by more clauses, makes an anonymous object carrying the range variables
(`new { x, y }`), which the clauses after it read. Each clause's lambda is also verified as a unit of its own.

**Tuples and anonymous objects** are values: one made of equal parts equals another (`EqualityComparer` compares
them part by part), so `GroupBy(x => (x.A, x.B))`, `GroupBy(x => new { x.A, x.B })` and `Distinct()` over them are
exact where the parts' equality is known. `==` between two anonymous objects compares references in C#, which is not
modeled (an unknown value). An anonymous object is never null.

These model `System.Linq.Enumerable`, which runs in memory. Entity Framework Core's queries are read from them too, as the
database runs them ([Entity Framework Core](entity-framework.md)); other `Queryable` providers' are library calls.

**Equality.** `Spec.Equal(a, b)` is what `EqualityComparer<T>.Default.Equals(a, b)` gives, for `T` as the call
instantiates it. It is exact where the verifier knows `T`'s `Equals`: numbers, chars, bools, enums, strings (their
contents), classes that do not override `Equals` (references), and data records; and `float` and `double`, where it is
IEEE `==` except that NaN equals NaN. For other types (a class with its own `Equals`, a struct) it is a relation the
verifier knows nothing of, fixed within one call's contract (and so it is for floats in `Distinct`, `GroupBy` and the
set operations, whose keys are compared as values). So `List<int>.IndexOf(7)` is exact, and `List<Customer>.Contains(c)`, with
`Customer.Equals` overridden, says nothing it should not. A `Map`'s keys compare the same way: by value where `T`'s
equality is known, and otherwise through a key function, which is sound as long as a key does not change while it is
one (which .NET's dictionaries and sets require too). A dictionary or set built with a custom comparer is not modeled
apart from this. `Sort` gives the frame and the count only.

**`foreach` over a `List<T>`** runs like a `foreach` over an array, over the list's model: the iteration variable is
`Items()[i]` for `i` from 0 to `Size()`, `Spec.Index(x)` is `i`, and the loop ends by itself. That holds only if the loop
changes no list. In .NET, changing the list makes the next `MoveNext` throw. So if the loop may change any model state,
it goes through the enumerator instead: `GetEnumerator` and `MoveNext` are calls, the version checked at each, and
`Current` is still `Items()[i]`, the element `MoveNext` has just taken. Either way the enumerator's `Dispose`, which does nothing for a list, is left out.

`Map<K, V>` is a ghost total map, like `Seq<T>` but indexed by keys: `m[k]`, `m.Update(k, v)`, `Map.Const<K, V>(v)`, `==`.

`Math.Min`, `Max` and `Abs` stay built into the verifier. Their definitions are needed inside the definitions of
`[Pure]` functions, which unfold only one level, and `Abs(int.MinValue)` throws `OverflowException`, which is not a
precondition. They take decimals as well as integers. `Round`, `Ceiling`, `Floor` and `Truncate` of a decimal
(`Math`'s and `decimal`'s own) are stubs. They say that the result keeps its sign, how near it is (`Round(d, 2)` within
0.01) and on which side for a mode that has one, but not which way a tie goes. Without a number of places the result
is whole. The floating-point functions are built in too (see [Floating point](semantics.md#floating-point)).

## Conformance tests

Every stub in `CsVerify.Bcl` is run against the real BCL on random inputs (`StubConformanceTests`). For each stub
method the test generates a checker and compiles it:
1. it assumes the preconditions, skipping inputs that break them;
2. it copies the arguments, for `Spec.Old`;
3. it calls the real member;
4. it checks the postconditions, and that only the objects `Spec.Modifies` names changed their models.

The model functions get their run-time meanings: `Items()` is the list's elements, `Size()` its `Count`, `Domain()`
its keys. Where a model means nothing (`Items()` past `Size()`, `Entries()` at a missing key) its value is
undetermined, and matches anything.

A `[Pure]` stub's member must not throw where its preconditions hold, because the verifier assumes it returns, and a
second call must give the same value, because the verifier takes it for a function. Any
other member may throw, since every call may in CsVerify's model; then its `EnsuresOnThrow` and its frame are checked.
Type parameters are `int`, and `string` for a dictionary's keys. An interface's stub is run on more than one class
behind it (a `HashSet` and a `SortedSet`, a `Dictionary` and a `SortedDictionary`). `WrongStubs_AreCaught` checks that
the checkers catch wrong stubs: a wrong count, a write outside the frame, a `[Pure]` member that throws, one that
answers differently the second time, a wrong `Spec.Old` under a quantifier. A stub added to `CsVerify.Bcl` is tested the same way, with no test to write, as long as its parameter
types have random inputs in the test.

Where the contracts are weaker than the library, or trusted for more than they say, see
[Limitations](limitations.md).
