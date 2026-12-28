# Writing specifications

## The encoding: ATS concept → C# construct

ATS separates the **statics** (types and indices, reasoned about at compile time) from the **dynamics** (programs that run). Proofs and indices are erased before run time. CsVerify keeps the same split. Everything static is either a `[Conditional("CSVERIFY_SPEC")]` call, which the C# compiler deletes together with its arguments, or a type that carries no data.

| ATS / Xanadu | CsVerify (plain C#) |
|---|---|
| static index `{n:int}`, `{n:nat}` | `Ghost<int> n` parameter, read as `n.Value` inside specs; `e` itself passes one, or `Ghost.Of(e)` |
| singleton / indexed types `int(n)`, `array(T, n)` | a refinement on the value: `Spec.Requires(a.Length == n.Value)` |
| guard `P ⊃ T` | `Spec.Requires(P)` (top-level statement of the body) |
| assertion `∃r. P ∧ T` on the result | `Spec.Ensures<R>(r => P)`, or `Spec.Ensures(P)` with `Spec.Result<R>()` / `Spec.Old(x)` |
| constraint solving over static terms | the verifier sends the constraints to Z3 (linear and non-linear integer arithmetic, quantifiers) |
| `Debug.Assert(c)`, `Trace.Assert(c)` | proved like `Spec.Assert(c)` (CSV1004), and assumed after. At run time they are unchanged: `Debug.Assert` runs in debug builds only |
| Xanadu loop invariant at the loop head | `Spec.Invariant(P)` as the first statements of a `while`/`for`/`do` body |
| termination metric `.<n>.` | `Spec.Decreases(e)` on a recursive method or loop body |
| lexicographic metric `.<m, n>.` | `Spec.Decreases(m, n)` (up to three components) |
| `prfun` (proof function, total, erased) | `[Lemma, Conditional("CSVERIFY_SPEC")] void L(...)`: body is the proof, recursion is induction |
| `prval () = lemma(...)` | a plain call `L(x);` (erased; adds L's postconditions) |
| `datatype` (ATS), `datatype` (Dafny) | a closed positional record hierarchy, generic or not: `abstract record List<T> { private List() { } public sealed record Nil() : List<T>; public sealed record Cons(T Head, List<T> Tail) : List<T>; }` |
| `case`/`match` on constructors | `switch` and `is` patterns (`Cons c`, `Cons(var h, Nil)`, `{ Head: > 0 }`), exhaustiveness proved |
| metric on a datatype (structural recursion) | `Spec.Decreases(xs)`: the size of a data value |
| the default metric, the object itself | none written: a `[Pure]` member recurses on what a `readonly` field of an immutable class holds |
| `dataprop` (proof as data: `FACT(n, r)`) | a closed record hierarchy whose cases are the proof rules (`record Ind(Fact Prev) : Fact(Prev.N + 1, ...)`), passed as `Ghost<Fact>` in run-time code; case analysis is `switch`, induction is recursion |
| an index's sort `{n:nat}` on a dataprop or datatype | an object invariant: `[Invariant, Pure] bool Natural() => N >= 0;` |
| static function in constraints | `[Pure]` method: an uninterpreted function whose `return` body is unfolded at each use |
| view `T @ l` | `[Linear] struct PointsTo<T>` with ghost `Addr` (the `l`) and `Value` |
| `ptr(l)` | `Ptr<T>` with ghost `Addr` |
| `getVar (pf: a@l \| p: ptr l)` | `Mem.Read(in view, p)`: `in` borrows the view (ATS `!pf`) |
| `setVar` | `Mem.Write(ref view, p, v)`: `ref` borrows the view and updates it |
| `allocVar` / `freeVar` | `Mem.Alloc(init, out view)` produces a view; `Mem.Free(view, p)` consumes it |
| array view `array_v(T, n, l)` | `[Linear] struct ArrayView<T>` with ghost `Addr`, `Length` and contents `Elems : Seq<T>` |
| `p->[i]`, `p->[i] := x` | `Mem.Get(in view, p, i)`, `Mem.Set(ref view, p, i, x)` (bounds are preconditions on the view) |
| `array_v_split` / `array_v_unsplit` (`praxi`) | `Mem.Split(whole, Ghost.Of(i), out left, out right)` / `Mem.Join(left, right, out whole)` |
| `array_v_takeout`: `a @ (l+i)` and a linear function `a @ (l+i) -<lin> array_v(a, n, l)` | `Mem.TakeOut(whole, Ghost.Of(i), out cell, out hole)` gives a `PointsTo<T>` and a `[Linear] ArrayHole<T>` token standing for the linear function; `Mem.PutBack(cell, hole, out whole)` applies it |
| pointer arithmetic `l + i` | `p.Offset(i)` (`Addr` of the result is `p.Addr + i`) |
| `mfree_gc_v(l)` | `[Linear] FreeGc<T>` from `Mem.AllocArray`; `Mem.FreeArray(gc, view, p)` needs it and the whole view |
| static lists of elements | `Seq<T>`: ghost sequence with `s[i]`, `Update`, `Drop`, `Concat`, `Seq.Const`, `==` |
| static function | `[GhostFunction]`: specification-only, its body is ghost context (quantifiers, `Seq`), unfolded at each use |
| Dafny's `opaque function` and `reveal F();` | `[Opaque]` on a `[Pure]` or `[GhostFunction]`: where it is applied, its contract is known and its body is not, until `Spec.Reveal(F);`. From that statement on, on its path, the body is unfolded as any function's. A lemma that reveals it for its own proof gives its caller the lemma's conclusion alone |
| Dafny's function that reads the heap, and its function without a body | a `[Pure]` member that reads through a set, dictionary or list interface, or a `[Pure]` stub of a library object: a function of the whole state, the first defined by its body. Its value is the same until something is written; a lemma's call writes nothing |
| linear logic on views (used exactly once) | `[Linear]` types checked by the `LinearityAnalyzer` on Roslyn's control-flow graph |
| frame rule `(ext)` | calls only change what they receive by `ref`/`out`, and the arrays and fields they may write (inferred) |
| nested views: a node's view holding the rest of the list's | `[Owns] Node? Next` in an `[Owned]` class; `Own.Take(ref n.Next, out var v)` unfolds, `Own.Give(ref n.Next, x, v)` folds |
| Dafny's `multiset(a[..n])`, ACSL's `MultisetReorder` | `Spec.Multiset(a, n)`, a ghost `Bag` (`Count`, `Add`, `Union`, `==`); a permutation is `Spec.Multiset(a, n) == Spec.Old(Spec.Multiset(a, n))` |
| Dafny's `ghost var Repr: set<object>`, `Valid()`, `modifies`, `reads`, `fresh` | `Ghost<ObjSet> Repr` field, `[GhostFunction] bool Valid()`, `Spec.Modifies(Repr.Value)`, `Spec.Reads(Repr.Value.Add(this))`, `Spec.Fresh(Repr.Value)` |
| a view of an object's fields, `(pf \| p)` | `[Owned]` class; `Own.New(new C(...), out Own<C> view)`; pass `(C obj, ref Own<C> view)` with `Spec.Requires(view.Obj.Value == obj)` |
| several results, `[r1, r2: int] (...)` (Dafny `returns (k, m)`) | a C# tuple `(int k, int m)`; `Spec.Ensures<(int k, int m)>(r => ... r.k ... r.m ...)`; callers read `t.k` or deconstruct with `var (k, m) = ...` |
| `$UNSAFE` | `[Trusted]`: the body is not verified, its contract is taken as an axiom, linearity is not checked |
| a constraint solver of linear arithmetic; the prelude's `mul_gte_gte_gte`, `mul_distribute`, `divmod_istot` | the solver's arithmetic is linear too: a product of two variables or a quotient by one is what a proof states of it, with `Arith.MulSign`, `MulMonotone`, `MulBounded`, `MulDistributes`, `MulAssociates`, `DivRem`, `DivOfMultiple`, `DivMonotone`, or a lemma of its own marked `[Nonlinear]` ([Nonlinear arithmetic](semantics.md#nonlinear-arithmetic)) |
| contracts for code without sources (ATS's `extern fun` with a type; Dafny's `{:extern}` with a spec) | a `[ContractsFor(typeof(X))]` stub, with `[Model]` functions for X's state; CsVerify ships stubs for `List<T>`, `Dictionary<K, V>`, `string`, `int.Parse` and `Math` (see [Contracts for code without sources](library-contracts.md)) |
| proof erasure | `[Conditional]` erasure: in a normal build no spec, lemma call or argument remains |

## Specification rules

- `Requires`, `Ensures` and `Decreases` must be **top-level statements of the method body** (anywhere among them, conventionally first). An `out` parameter must be assigned before an `Ensures` mentions it, because C#'s definite assignment applies to the erased call too.
- A guard at the start of a method (`ArgumentNullException.ThrowIfNull(x)`, `if (n < 0) throw new ArgumentOutOfRangeException(...)`) is a precondition without a `Requires`: see [Guard clauses](semantics.md#guard-clauses).
- `Invariant` and a loop `Decreases` must be the **leading statements of the loop body**. They hold each time the loop condition is tested, Xanadu-style, not only inside the body. For a `goto` loop they are the statements right after the label the `goto` jumps back to.
- `Spec.Index(x)` is the index of `x`, the iteration variable of a `foreach` over an array or a string. In the loop's invariants it is the number of elements gone through.
- `Spec.Ensures<R>(r => …)` binds `r` to the return value. Lambdas cannot capture `ref`/`in` parameters, so for those use `Spec.Ensures(bool)` with `Spec.Result<R>()` and `Spec.Old(x)`.
- `Spec.Forall(lo, hi, i => P)` / `Spec.Exists(...)` are bounded integer quantifiers.
- `Spec.Pre(f, x)`, `Spec.Post(f, x, r)` and `Spec.Total(f)` say what a `Func` or `Action` accepts and gives, as Dafny's `f.requires` and `f.ensures`, `Spec.ReadsOf(f, x)` and `Spec.Reads(f, x => frame)` what those read (`f.reads`), and `Spec.Changes(f, x => frame)` and `Spec.ChangesNothing(f)` what it may change (see [Delegates](#delegates)).
- Specification expressions should be side-effect free. Calls in them must be `[Pure]`: a source method, or a library member whose stub is (`l.Count`, `string.IsNullOrEmpty(s)`; see [Contracts for code without sources](library-contracts.md)). A property of the program needs no `[Pure]` where its getter is a single expression with no effects (`public bool IsOpen => State == State.Open;`): a specification that reads it takes it as a function. A `[Pure]` member may be a LINQ query whose lambdas are pure (`[Pure] public Account? Main => accounts.FirstOrDefault(a => a.IsMain);`): no specification reads a query, so the function is of its contract alone, and its body, verified as code, says what it gives. A specification that reads it gets the same value the code got, as long as nothing it reads has changed. One that reads a collection behind an interface (`IReadOnlyList<T>`, `IEnumerable<T>`) is a function of the whole state, since its value is of whatever is behind the interface: any write may change it. One that reads a list or an array of the program's (or a property whose getter only returns such a field) is of what it names, as other functions are.
- A function may throw: `public State Current => Stored ?? throw new InvalidOperationException("No state.");`. It is defined where it doesn't. Code that reads it may get the exception, and knows afterwards that it didn't. A specification may read it only where it is defined, so `Spec.Ensures<bool>(r => r == (Current == State.Open))` verifies in a method that read `Current` on the way (or requires `Stored != null`), and is CSV1012 otherwise.

## Delegates

A delegate type of the program can carry a contract, as an interface does (see [Object-oriented code](objects.md#object-oriented-code)). A `Func` or `Action`, or a delegate type without one, is spoken of with `Spec.Pre(f, x)` (Dafny's `f.requires`), `Spec.Post(f, x, r)` (`f.ensures`) and `Spec.Total(f)` (`Spec.Pre` for every argument):

```csharp
static int Apply(Func<int, int> g, int x)
{
    Spec.Requires(Spec.Pre(g, x));
    Spec.Ensures<int>(r => Spec.Post(g, x, r));
    return g(x);
}

var y = Apply(x => x < 100 ? x + 1 : 0, 1);
Spec.Assert(y == 2);   // what the lambda gives is its value
```

- **A call** `g(x)` proves `Spec.Pre(g, x)` and gives a result `r` with `Spec.Post(g, x, r)`.
- **No delegate is taken to accept anything.** What a parameter, a field or a call's result accepts is what a specification says, and nothing otherwise, as in ATS. A delegate kept in a `readonly` field is spoken of by its object's invariant: `[Invariant, Pure] bool AcceptsAny() => Spec.Total(find);` says it accepts every argument in every state, proved where the object is made (its constructor requires `Spec.Total` of what it is given) and known wherever the field's delegate is called. So does a method of the delegate it returns, `Spec.Ensures<Func<int, int>>(f => Spec.Total(f))`: in every state, since its caller calls it later. A method that calls one says what it needs: `Spec.Requires(Spec.Pre(g, x))`, `Spec.Requires(Spec.Forall(0, n, i => Spec.Pre(g, i)))`, or `Spec.Requires(Spec.Total(g))`.
- **A lambda** made a delegate has its own `Spec.Requires` as its `Spec.Pre`; without one it is total, since its body is proved for every argument. Its `Spec.Post` implies what it ensures and, for an expression, its value. A method group gives its method's contract the same way. Both count only as far as they depend on the parameters, constants and captured variables that are never written after they're declared; the rest is left out, and a proof that needs it must say more, or use a delegate type with a contract. A precondition that reads fields or array cells needs a reads frame (below); without one, it is reported (CSV1029).
- **Handed to a library,** a delegate must accept what the library calls it with:
  - **Each element** of a list or array, for `List.ForEach`, `Exists`, `TrueForAll`, `Find`, `FindIndex`, `FindAll`, `RemoveAll`, `ConvertAll`, their `Array` counterparts, and the LINQ members that run at once (`Any`, `All`, `Count`, `First`, `Last`, `Single`, `Sum`, `Min`, `Max`, `Average`, `ToDictionary`): `Spec.Pre` is proved for every element there now. That holds for a lambda or method group that changes neither the list nor an array, since otherwise the elements it is called with could be others.
  - **Each index** in `[from, to)`, for `Parallel.For(from, to, body)`.
  - **What a stub says,** for a member whose `[ContractsFor]` stub names the delegate in `Spec.Pre` or `Spec.Total`: `Spec.Requires(Spec.Pre(valueFactory))` for `new Lazy<T>(valueFactory)`. The stub is trusted, as stubs are.
  - **Anything,** otherwise (a lazy query such as `Where` or `Select`, `Task.Run`, a lambda that may change the array): it must be total, proved there (CSV1029). A lambda without a precondition is; so is one whose precondition holds for every argument, such as `Task.Run(() => { Spec.Requires(k > 0); ... })` where `k > 0` is known.
- **Inside a lambda,** what its method requires of parameters it never assigns still holds, as `Spec.Pre` and `Spec.Total` don't change: `Spec.Requires(Spec.Total(work))` lets `Task.Run(() => work())` call it.
- **What it depends on.** A delegate's `Spec.Pre` and `Spec.Post` are the same in every state unless it says otherwise (steady), as Dafny's `->` and `-->` arrows read nothing. A method whose specifications speak of a parameter's, and not of what it reads, takes it to be steady, and its callers prove that it is. One that may read state says what with `Spec.Requires(Spec.Reads(g, x => ObjSet.Of(c)))`: then they are of the state they are taken in, and stay as they are while the fields and cells of the objects in that frame do (Dafny's `f.reads`, and its frame axiom). A lambda whose precondition reads fields or array cells says so with its own `Spec.Reads(ObjSet.Of(lim))`, and is checked to read nothing else; its precondition is then taken in the state it is made in:

  ```csharp
  Func<int, int> h = x => { Spec.Reads(ObjSet.Of(lim)); Spec.Requires(x < lim.V); return x; };
  var a = h(3);   // lim.V is 10
  other.V = 0;    // not in the frame: h(4) is still allowed
  lim.V = 2;      // in it: h(5) isn't
  ```

  What it gives is of state too: its value, where that reads only the frame's objects, and what it ensures, where that does and the lambda changes nothing (`x => x + c.V` gives `h(1) == 8` while `c.V` is 7).
- **A delegate's own frame,** as Dafny's `f.reads(x)`, is `Spec.ReadsOf(g, x)`, an `ObjSet`. A method that names it takes any delegate, whatever it reads, and says what that mustn't be:

  ```csharp
  static int M(Func<int, int> g, int[] a)
  {
      Spec.Requires(Spec.Pre(g, 0) && Spec.ReadsOf(g, 0).IsDisjointFrom(ObjSet.Of(a)));
      a[0] = 1;       // not what g reads: Spec.Pre(g, 0) still holds
      return g(0);
  }
  ```

  `Spec.Reads(g, x => S)` is short for `Spec.ReadsOf(g, x)` being within `S`; a steady delegate's frame is empty.
- **What a delegate changes** is its frame, a function of its arguments, as a method's `Spec.Modifies` is: a call forgets only the objects and arrays in it (and nothing it makes). Nothing is known of it unless a specification says so, so a call may change anything; `Spec.ChangesNothing(g)` says it changes nothing, and `Spec.Changes(g, x => ObjSet.Of(x))` that `g(x)` changes only `x`. A lambda made a delegate has its own `Spec.Modifies` as its frame (checked in it, CSV1017), or none at all if it writes nothing; only a frame that depends on its parameters and on captured variables that never change counts. A library member that only reads (see [Limitations](limitations.md)) handed a delegate that changes nothing keeps everything.
- **A library's own delegate type** (`WaitCallback`, `ThreadStart`) says nothing of what it accepts, so one is made only of a lambda that requires nothing, and calling one needs no `Spec.Pre`. What it changes isn't known. One whose contract is in its library (`[ContractClassFor]`) is as that says.
- **Not modeled:** whether it throws or ends (a call that may throw is handled as any call that may), and permissions: a delegate that needs `Spec.Acc` takes a delegate type with a contract.

**A higher-order method of your own** is written as Dafny's are: what it requires of its delegate, for each element it
will call it with, and what it promises of each result:

```csharp
public static List<int> Map(List<Row> xs, Func<Row, int> f)
{
    Spec.Requires(Spec.ChangesNothing(f));
    Spec.Requires(Spec.Reads(f, x => ObjSet.Of(x)));          // f's precondition may read its argument's fields
    Spec.Requires(Spec.Forall(0, xs.Count, i => xs[i] != null && Spec.Pre(f, xs[i])));
    Spec.Ensures<List<int>>(r => r.Count == xs.Count && Spec.Forall(0, xs.Count, i => Spec.Post(f, xs[i], r[i])));
    var ys = new List<int>();
    for (int i = 0; i < xs.Count; i++)
    {
        Spec.Invariant(0 <= i && i <= xs.Count && ys.Count == i);
        Spec.Invariant(Spec.Forall(0, i, j => Spec.Post(f, xs[j], ys[j])));
        ys.Add(f(xs[i]));
    }
    return ys;
}

Map(rows, r => { Spec.Reads(ObjSet.Of(r)); Spec.Requires(r.D > 0); return 10 / r.D; });   // needs rows[i].D > 0 of each
```

The loop keeps what it doesn't write: `xs` and its elements are as they were, since `ys.Add` changes `ys` alone and
`f` changes nothing. The lambda states what it accepts (`Spec.Requires`) and what that reads (`Spec.Reads`), as a
lambda's `requires` and `reads` in Dafny; nothing is inferred. An operator that is a comprehension needs none of this
(see [Your own operators, as definitions](library-contracts.md)).

**Generic ones** are verified once, for every type argument, and called with each:

```csharp
public static List<R> Map<T, R>(List<T> xs, Func<T, R> f)
{
    Spec.Requires(Spec.ChangesNothing(f));
    Spec.Requires(Spec.Reads(f, x => ObjSet.Of(x)));               // of a T: the object it is, where it is one
    Spec.Requires(Spec.Forall(0, xs.Count, i => Spec.Pre(f, xs[i])));
    Spec.Modifies(ObjSet.Empty);                                   // so a caller's lists are as they were
    Spec.Ensures<List<R>>(r => r.Count == xs.Count && Spec.Forall(0, xs.Count, i => Spec.Post(f, xs[i], r[i])));
    ...the same loop...
}

var r = Map(xs, x => x < 100 ? x + 1 : 0);    // xs is 3, 7
Spec.Assert(r.Count == 2 && r[0] == 4 && r[1] == 8);
```

- A `Func<T, R>` is whatever delegate it was given, seen through the type parameters: `Spec.Pre` and `Spec.Post` of it
  are the delegate's own, of the values it would be given. So the method's contract, proved for boxes, is each
  caller's of its own types, and the lambda's value comes back through `Spec.Post`.
- A `List<T>`, an array `T[]` or a collection behind an interface (`IReadOnlyList<T>`, `IList<T>`, `IEnumerable<T>`)
  of a method's type parameter is read and written in generic code as any is. It is one the method was given, made,
  or got from another generic method: a caller that knows the element type hands its view of the elements over at
  the call and takes it back after, so each side sees what the other did. A collection inside another value
  (`T[][]`, a tuple with a `T[]`, a `Func<T[], R>`) is handed over by no call, so no signature may have one.
- `ObjSet.Of(x)` of a type parameter's value is the object it is, and no object for an integer or a bool, so one
  `Spec.Reads` serves `Map(rows, r => { Spec.Reads(ObjSet.Of(r)); Spec.Requires(r.D > 0); ... })` and
  `Map(ints, x => x + 1)` alike.
- A method that calls its delegate and writes nothing else says so (`Spec.Modifies(ObjSet.Empty)`), or its callers
  know nothing of their objects after it: nothing is inferred of what a method changes through a delegate.
- A generic class reads and writes a collection of its own type parameter the same way: a `List<T>` field, a
  `T[]`, a collection behind an interface. Such a collection may be one that code which knows `T` holds too (a
  public field, an array handed to the constructor), and no call stands between the two. So both read one storage:

  ```csharp
  public sealed class Bag<T>
  {
      public readonly List<T> Items = new();
      public T Last()
      {
          Spec.Requires(Items.Count > 0);
          Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(Items[Items.Count - 1]));
          return Items[Items.Count - 1];
      }
  }

  var b = new Bag<int>();
  b.Add(3);
  b.Items[0] = 9;          // written by the code that knows T is int
  var x = b.Last();        // read by the class, of any T
  Spec.Assert(x == 9);
  ```

  `Ghost.Of(a) == Ghost.Of(b)` says two values of `T` are the same value, which `==` can't for a type parameter.
  Nothing is handed over at a call, so such a collection may sit inside other values.
- A `Stack<T>`, a `Queue<T>`, a `HashSet<T>` and a `Dictionary<K, V>` of type parameters (a class's or a
  method's, one or both of a dictionary's) are read and written in generic code too, and are the ones the code that
  knows the types holds. A set's member and a dictionary's key are compared as the type parameter's `Equals`
  compares them: an integer by its value, a string by its content, an object by reference, and an object of a class
  with its own `Equals` by that, of which nothing is known but that it is an equivalence.

  ```csharp
  public sealed class Seen<T>
  {
      public readonly HashSet<T> Set = new();
      public bool Mark(T x)
      {
          Spec.Modifies(ObjSet.Of(Set));
          Spec.Ensures(Set.Members() == Spec.Old(Set.Members()).Update(x, Ghost.Of(true)));
          return Set.Add(x);
      }
  }

  var s = new Seen<int>();
  s.Mark(3);
  s.Set.Add(5);            // written by the code that knows T is int
  Spec.Assert(s.Set.Contains(3) && s.Set.Contains(5));
  ```
- A variable given by `ref` or `out` to a parameter of a type parameter's type (`bool Find(K key, out V found)`
  called with an `int` variable) is given as its box and read back.

## Enabling `CSVERIFY_SPEC`

You normally **don't** define it. All `Spec` statements and `[Lemma]` methods are `[Conditional("CSVERIFY_SPEC")]`. In a build without the symbol, the C# compiler removes each call and the evaluation of its arguments, so specifications cost nothing at run time (`ErasureTests` checks this). The verifier defines the symbol itself when it compiles your code for analysis.

Do not define `CSVERIFY_SPEC` in a real build. The statements would then be kept, and ghost-only members (`Ghost<T>.Value`, `Spec.Result`, `Spec.Old`, `Spec.Forall`) throw `GhostException` when evaluated at run time.

Use CsVerify in a project:

```xml
<ItemGroup>
  <ProjectReference Include="path/to/src/CsVerify.Spec/CsVerify.Spec.csproj" />
  <!-- the NuGet package brings the analyzer automatically; with a project reference, add it explicitly: -->
  <ProjectReference Include="path/to/src/CsVerify.Analyzers/CsVerify.Analyzers.csproj"
                    OutputItemType="Analyzer" ReferenceOutputAssembly="false" />
</ItemGroup>
```

`dotnet pack src/CsVerify.Spec` produces a `CsVerify` package with the analyzer under `analyzers/dotnet/cs`.

## References

- H. Xi, *Applied Type System* (extended abstract), TYPES 2003.
- H. Xi, *Applied Type System: An Approach to Practical Programming with Theorem-Proving*, arXiv:1703.08683.
- D. Zhu, H. Xi, *Safe Programming with Pointers through Stateful Views*, PADL 2005.
- H. Xi, *Imperative Programming with Dependent Types* (Xanadu, ATS's C-like sibling, whose style CsVerify follows), LICS 2000.
- H. Xi, F. Pfenning, *Eliminating Array Bound Checking Through Dependent Types*, PLDI 1998.
- H. Xi, *Introduction to Programming in ATS*, https://ats-lang.github.io (INT2PROGINATS).
- K. R. M. Leino et al., Dafny tutorial and test suite, https://github.com/dafny-lang/dafny.
