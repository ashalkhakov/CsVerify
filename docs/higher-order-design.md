# Verifying higher-order code: LINQ, iterators, visitors

A design proposal, written against v0.6.0 (`2708e50`). [Step 1](#steps) is implemented; nothing else is. Members marked *new* don't exist yet.

1. [What works today](#what-works-today)
2. [False proofs found](#false-proofs-found)
3. [The principle](#the-principle)
4. [The design](#the-design): [LINQ](#linq), [iterators](#iterators), [callbacks with state](#callbacks-with-state), [visitors](#visitors)
5. [Lowering, and why it is sound](#lowering-and-why-it-is-sound)
6. [Across assemblies](#across-assemblies)
7. [Out of reach](#out-of-reach)
8. [Steps](#steps)
9. [What was checked, and what wasn't](#what-was-checked-and-what-wasnt)
10. [Research used](#research-used)

## What works today

Each row was run through the verifier.

| Case | Result | Why |
|---|---|---|
| **LINQ** | | |
| `Where`/`Select`/`OrderBy` chains over a `List`, then a fact about each result | proved | Read from LINQ's definitions |
| `GroupBy`, with a nested `foreach` over each group | proved | Groups are values |
| Deferred execution: the source or a captured variable changes before the query is enumerated | proved, and the wrong answers are refused | The query is read where it is enumerated |
| Deferred execution: the body of a `foreach` changes what its query has yet to read | the wrong answers were accepted when this was written; now refused | The query is run a step at each `MoveNext`, in the state the body left |
| A selector that divides by zero; the same after a `Where` that rules it out | reported; proved | Lambdas are checked on what they are applied to |
| A user's generic `Map(xs, f)` with a contract over `Spec.Post(f, ...)` | proved, and its caller gets each lambda's values | `Spec.Pre`, `Spec.Post` |
| `xs.All(...)`, `q.Count()` inside a specification | refused (CSV1902), or treated as unknown | No specification reads a query |
| `xs.Where(p)` where `p` is a parameter: every result satisfies `p` | not proved | The reader has no value for a delegate it can't see |
| `foreach` over a query of an `IEnumerable<T>` parameter, or over a `[Comprehensions]` operator | nothing known of the elements | Goes through an opaque enumerator |
| `xs.Any() ? xs.Max() : 0`, `xs` an `IEnumerable<int>` | false alarm (an `IReadOnlyList<int>` is fine) | Two enumerations are unrelated |
| **Lambdas that change state** | | |
| `Each(xs, x => c.Sum += x)`, then a fact about `c.Sum` | not proved | Nothing says how often, or with what, the delegate was called |
| The same through `List.ForEach`, or `Select(...).ToList()` | not proved | The same |
| **Iterators** | | |
| The body of a `yield return` method, with loop invariants | proved | The heap is forgotten at each `yield` |
| Any fact a consumer learns from an iterator | impossible | Postconditions of iterators aren't translated |
| A safety fact in a `foreach` over any `IEnumerable<T>`, stopping early, an infinite sequence | proved | The loop's own invariants |
| `finally`, `using` and disposal | checked on every way out (step 1) | Was unsound: below |
| `using var e = xs.GetEnumerator(); while (e.MoveNext())` | refused | Outside the subset |
| A class that implements `IEnumerator<T>` | refused | Outside the subset |
| **Visitors** | | |
| `switch` over a closed record hierarchy: evaluate, and simplify with the meaning preserved | proved (14 of 14 and 29 of 29 obligations; `Simplify` needs one helper assertion) | Data types |
| Classic `Accept(IVisitor v)` whose contract is a virtual `[Pure]` meaning | proved, a visitor that rebuilds the tree too (step 1) | Two facts, below |
| `Accept<R>(IVisitor<R> v)` | refused ("generic and virtual") | |
| A visitor with its own state, framed by `Spec.Modifies(ObjSet.Of(this))` | the frame is proved; what `Accept` did to the state isn't | `Accept` can't refer to what the visitor promises |
| A new visitor in another assembly | held to the library's contract: a wrong one is caught | Spec assemblies |
| That visitor reading a node's `readonly` field, or a new node class deriving from the library's | refused | |

So lambdas without state are in good shape, and closed records are the easy way to write a visitor. The gaps are state that
evolves over many calls, sequences, and double dispatch.

## False proofs found

Five, each confirmed against .NET. All are fixed: this was step 1. The results below are v0.6.0's
(`HigherOrderObjectsTests` has each program, now reported).

**1. The `finally` of an iterator isn't run when a loop stops early.** The `foreach` lowering leaves out the
enumerator's `Dispose` (`OpaqueForEach`, `_erased`).

```csharp
static IEnumerable<int> Fin(Cell c) { try { yield return 1; yield return 2; } finally { c.V = 9; } }
static int Ret(Cell c) { Spec.Ensures(c.V == 1); foreach (var x in Fin(c)) { c.V = 1; return x; } c.V = 1; return 0; }
```
Verified (11 of 11). In .NET, `c.V` is 9. A loop over a query of the iterator (`Fin(c).Where(...)`) was the same.

**2. An iterator's `finally` is checked only as if the iteration went on.** Disposal runs it from the `yield`.

```csharp
static IEnumerable<int> Early() { int i = 0; try { yield return 1; i = 1; } finally { int r = 10 / i; } }
```
Verified. `foreach (var x in Early()) break;` throws `DivideByZeroException`.

**3. A virtual `[Pure]` query may recurse without a measure.** The recursion goes through the base member, and the call
graph (`_reaches`) has no edge from a virtual member to its overrides. So CSV1011 isn't asked, and a cyclic object
makes the definition contradictory. The same query, not virtual, is reported.

```csharp
public abstract class Node { [Pure] public abstract bool Odd(); }
public sealed class Mut : Node { public Node? L; [Pure] public override bool Odd() => L == null ? false : !L.Odd(); }

static void Bad() { var m = new Mut(); m.L = m; int one = 1; Spec.Assert(m.Odd() == !m.L.Odd()); Spec.Assert(one == 2); }
```
Verified. In .NET, `Bad` returns normally with `one` equal to 1, as its assertions are erased.
This one matters most here: it is exactly how a visitor's "meaning" is written.

`base.V()` in a `[Pure]` override is the same mistake: `V() => base.V() + 1` defined `V` as one more than itself.

**4. `unchecked` inside a conditional loses its wrap-around in a `[Pure]` definition.** Not about higher-order code.

```csharp
[Pure] static int Inc(int x) => x > 0 ? unchecked(x + 1) : 0;
static int B() { Spec.Ensures<int>(r => r == 5); return Inc(int.MaxValue); }
```
Verified. .NET gives -2147483648. (Where `unchecked` is the whole body there is no definition at all: incomplete, but sound.)

## The principle

> A value that carries code (a delegate, a sequence, an object behind an interface) carries a **relation**: what one step of
> it may do, from the state before and the argument to the result and the state after. Whoever makes the value proves the relation
> from the code. Whoever is handed it uses the relation by name, and nothing else. Many steps are a **trace**: the list of
> what was given or taken so far. What a caller knows of them is an **invariant over the trace**.

CsVerify has the first half: `Spec.Pre`, `Spec.Post`, `Spec.Changes` and `Spec.Reads` are that relation for a delegate.
The design completes it:

| | One step | Many steps |
|---|---|---|
| Delegate | `Spec.Post(f, x, r)` today | the calls made to it: `Spec.Calls(f)` *new* |
| Sequence | an element: `Spec.YieldEnsures` *new* | the elements given: `Spec.Yielded`, `Spec.Before` *new* |
| Visitor | `Spec.Post(v.VisitAdd, a, r)`, of a method behind an interface | recursion, through the visitor's own postconditions |

Two consequences:

- **The trace is an ordinary `IReadOnlyList<T>`.** `Count`, indexing and all of LINQ already speak of it, so
  there is no second vocabulary for specifications.
- **Inlining is the baseline, and it stays for definitions** (LINQ, `[Comprehensions]`). It can't cover a delegate
  that is itself a parameter, recursion through `Accept`, or a library without sources. The relation covers all three.

## The design

All the C# below compiles against the current library, with stand-ins for the *new* members and one change to `Spec.Post`
(see [Visitors](#visitors)).

### LINQ

What changes for the user: a query may be written in a specification, and a parameter that is a sequence or a predicate
may appear in it.

```csharp
public static List<string> Names(IEnumerable<Person> people, Func<Person, bool> wanted)
{
    Spec.Requires(Spec.Total(wanted) && Spec.ChangesNothing(wanted));
    Spec.Ensures<List<string>>(r => r.SequenceEqual(people.Where(wanted).Select(p => p.Name)));
    return people.Where(wanted).Select(p => p.Name).ToList();
}
```

**When is "the elements of `people`" one thing?** An `IEnumerable<T>` may give something else each time. The rule is the one
delegates already have for steadiness: a method whose *contract* speaks of a sequence parameter's elements takes it to be
repeatable, and its callers prove that it is. Nothing is written for it. A `List`, an array, a query over them with
lambdas that read only what doesn't change meanwhile, and an iterator that calls nothing nondeterministic are repeatable;
otherwise the call is reported, and `ToList()` is the fix. A method that needs it only in its body says
`Spec.Requires(Spec.Repeats(xs))` *(new)*.

### Iterators

```csharp
public static IEnumerable<int> UpTo(int n)
{
    Spec.Requires(n >= 0);
    Spec.YieldEnsures<int>(x => x == Spec.Index(x) && x < n);      // of each element, when it is given
    Spec.Ensures<IEnumerable<int>>(r => r.Count() == n);           // of all of them, if it runs to its end
    for (int i = 0; i < n; i++)
    {
        Spec.Invariant(0 <= i && i <= n && Spec.Yielded<int>().Count == i);
        yield return i;
    }
}

public static IEnumerable<T> Keep<T>(this IEnumerable<T> xs, Func<T, bool> p)
{
    Spec.Requires(Spec.Total(p) && Spec.ChangesNothing(p));
    Spec.Ensures<IEnumerable<T>>(r => r.SequenceEqual(xs.Where(p)));
    foreach (var x in xs)
    {
        Spec.Invariant(Spec.Yielded<T>().SequenceEqual(Spec.Before(x).Where(p)));
        if (p(x)) yield return x;
    }
}
```

- `Spec.YieldEnsures` *(new)* is Dafny's `yield ensures`. A consumer that stops early, or reads an infinite sequence, still has it.
- `Spec.Ensures` speaks of the whole sequence, and is known only once `MoveNext` has returned false.
- `Spec.Yielded<T>()` *(new)*, in the iterator, is what it has given so far.
- `Spec.Before(x)` *(new)*, in a consumer, is what came before `x`. `Spec.Index(x)`, which exists, is its `Count`.
- Inside an iterator, the caller's code runs at each `yield`, so the heap is forgotten there, as now. `Spec.Reads(...)`
  on the iterator says what it relies on; a consumer whose loop writes that loses the facts.

A consumer writes nothing new:

```csharp
foreach (var x in UpTo(2000)) { if (x > limit) { Spec.Assert(x < 2000); return x; } }
```

### Callbacks with state

This is the case neither `Spec.Post` nor inlining reaches. The higher-order method says *which calls it makes*; the
lambda states an invariant, exactly as the body of a `foreach` would.

```csharp
public static void Each<T>(this List<T> xs, Action<T> act)
{
    Spec.Requires(Spec.Total(act));
    Spec.Modifies(Spec.ChangesOf(act));                      // new: the delegate's own frame
    Spec.Ensures(Spec.Calls(act).SequenceEqual(xs));         // new: called with each element, in order
    foreach (var x in xs)
    {
        Spec.Invariant(Spec.Calls(act).SequenceEqual(Spec.Before(x)));
        act(x);
    }
}

int n = 0;
words.Each(w =>
{
    Spec.Invariant(n == Spec.Before(w).Count(v => v.Length > 5));
    if (w.Length > 5) n++;
});
// here: n == words.Count(v => v.Length > 5)
```

`Spec.Modifies(Spec.ChangesOf(act))` is all the effect polymorphism needed: the method changes what its delegate
changes. `List.ForEach` and `Array.ForEach` get the same contract in their stubs.

### Visitors

**With an abstract meaning, nothing new is written.** This program should simply verify, and does once two missing facts are added:

```csharp
public abstract class Expr { [Pure] public abstract bool Pos(); public abstract bool Accept(IVisitor v); }
// contract class: Accept ensures r == Pos(); VisitNum ensures r == n.Pos(); VisitAdd ensures r == a.Pos()
```

1. **An instance of a sealed class is exactly of that class.** So in `Num`, `this.Pos()` through the base is `Num.Pos()`.
2. **A call that changes no existing object keeps the value of every query.** A query can only read objects that existed.

**For a generic visitor**, `Accept` says that it forwards, once per hierarchy:

```csharp
[ContractClassFor(typeof(Expr))]
internal abstract class ExprContract : Expr
{
    public override R Accept<R>(IVisitor<R> v)
    {
        Spec.Ensures<R>(r => this is Lit ? Spec.Post(v.VisitLit, (Lit)(Expr)this, r)
                                         : this is And && Spec.Post(v.VisitAnd, (And)(Expr)this, r));
        return default!;
    }
}
```

Then each visitor states only its own result, and no other visitor needs to be known:

```csharp
public sealed class Simplify : IVisitor<Expr>
{
    public Expr VisitLit(Lit l) { Spec.Ensures<Expr>(r => r.Value() == l.Value()); return l; }
    public Expr VisitAnd(And a)
    {
        Spec.Ensures<Expr>(r => r.Value() == a.Value());       // the meaning is preserved
        var l = a.L.Accept(this);
        var r = a.R.Accept(this);
        return l is Lit { B: true } ? r : r is Lit { B: true } ? l : new And(l, r);
    }
}
```

- `a.L.Accept(this)` gives `Spec.Post(this.VisitLit, ...)` or `Spec.Post(this.VisitAnd, ...)`; `this` is a `Simplify`, so
  both give `r.Value() == a.L.Value()`. This is the induction, and the solver does it without help.
- **A visitor with state** is the same with a two-state `Spec.Post`: `Accept` has `Spec.Modifies(ObjSet.Of(v))`, and
  `VisitAdd` ensures `N == Spec.Old(N) + a.Nums()`.
- **The measure** that false proof 3 is missing is inferred. A `readonly` field of an immutable class holds an object finished
  before its owner, provided no constructor of the hierarchy lets `this` out. So recursion through such fields is
  well-founded. Through a mutable field, `Spec.Decreases` is asked for.
- `Spec.Post(v.VisitLit, ...)` is ambiguous in C# today, between the `Func` and `Converter` overloads. One
  `[OverloadResolutionPriority(1)]` on the `Func` overload settles it (tried).
- **Open or closed.** `this is And && ...` closes the hierarchy: a new node class can't meet the contract. A
  hierarchy meant to be extended uses the abstract meaning instead, which new nodes and new visitors both meet.

**Recommendation to users:** for a hierarchy you own, a `switch` over closed records is still less to write. Visitors are for existing code.

## Lowering, and why it is sound

**Sequences.** Per element type, `$gives(s, st, n, at, done)`: an enumeration of `s` begun in state `st` may have given
`at[0..n)`, and `done`, have ended. It is `$post`'s counterpart.

| Fact assumed | Where | Justified by | `Why` |
|---|---|---|---|
| Each `at[i]` meets `YieldEnsures`; if `done`, `Ensures` | where the iterator is called | proved in its body at each `yield return`, and at each end | `Contract` |
| `$gives(s, st, n + 1, at, false)`, or `$gives(s, st, n, at, true)` | after each `MoveNext` | the definition of `$gives` | `Made` |
| `x == at[n]` | after each `MoveNext` | `at` is chosen once, before the loop, and each index is met once | `Made` |
| Two enumerations agree | where the sequence is repeatable | proved where it was made, or by the caller | `Proved` |

Choosing the whole trace up front (a prophecy variable) matters in practice. `Yielded` and `Before` then never change under a
running count, so `Before(x).Where(p)` grows by one step of LINQ's own definition, with no lemma about updated maps.

**Leaving a loop** calls `Dispose` on every way out: `break`, `return`, `goto` and an exception. It changes what the
iterator's `finally` blocks write. In the iterator, each `yield` inside a `try` with a `finally` also has an edge to that
`finally`, and then out. This fixes false proofs 1 and 2.

**Callbacks.** A lambda with `Spec.Invariant` isn't verified on its own. It is the body of a loop at the call it is handed to:
the invariant holds of the empty trace; a call with the next element of any trace the contract allows keeps it; so it holds of the whole
trace afterwards. The rule needs four things, each an obligation:

1. The lambda is handed directly to a method whose contract states `Spec.Calls` of that parameter. Anywhere else, it is an error.
2. That method only calls the delegate, or hands it on to one with such a contract. It doesn't store it.
3. Between calls, it writes nothing in `Spec.ChangesOf(act)` itself.
4. If the call throws, what the lambda writes is forgotten.

**Methods behind an interface.** `$post.M(v, st, x, r, st')` for each member `M` spoken of in a `Spec.Post`: "`v.M(x)` may do this".
A call gives it (`Made`: a definition). For a sealed class `C`, `dtype(v) == C` and `$post.M` imply `C.M`'s own postconditions
(`Contract`: proved of `C.M`'s body). This is Parkinson and Bierman's abstract predicate family: the definition is chosen by
the receiver's class. A class that isn't sealed gives the implication for its subclasses too, as overrides inherit postconditions.

**The two facts for plain visitors.** "Sealed means exactly" is `Typed`. "Queries survive a call that changes no existing
object" is `Unchanged`, and holds only of queries that read objects of the program's: not a mutable static field, nor what a
library keeps in its own objects (`FieldEffects.ReadsOutsideObjects` is false).

## Across assemblies

- **Works now:** an interface's contract holds a visitor in another assembly to its postconditions, and so does an
  abstract class's of what derives from it.
- **Iterators** are left out of spec assemblies today (CSV1038), so a caller of `UpTo` with a precondition isn't verified. With the
  contract above they become ordinary stubs: `Requires`, `YieldEnsures`, `Ensures`, and the `Dispose` frame in the header.
- **`Spec.Calls` and `Spec.Post` over members** are contract expressions over public names, so they are written as they are.
- **To add:** a public `readonly` field of a library class is readable (refused today). Needed for "new node type in another assembly".
- A closed hierarchy needs a root constructor that isn't accessible outside; the contract is what enforces it.

## Out of reach

These stay refused, or unknown, by choice:

- **Lazy LINQ with lambdas that write.** The order of effects across stages depends on .NET's buffering. CSV1037 stays; the
  message should suggest a `foreach`.
- **Sequences that differ each time** (random, input, a clock): only `YieldEnsures` facts, never "the elements of".
- **Delegates kept and called later** (events, fields): their relation is known, their trace isn't.
- **A lambda that calls back into the method it was handed to.** Reported by rule 2 or 3.
- **Whether an iterator ends**, unless it has `Spec.Decreases`.
- **Async streams**: the same trace would fit, but each step is also an `await`. Not designed here.

## Steps

Each is useful alone. Sizes are relative to each other.

| | Step | What the user gets | Size |
|---|---|---|---|
| 1 (done) | **Fix the false proofs; add the two visitor facts and the inferred measure** | Classic non-generic visitors with an abstract meaning verify as written, with no new members | small |
| 2 | **`Spec.Post` of members behind an interface, with before and after states; generic virtual `Accept<R>`** | `IVisitor<R>`, visitors with state, rewriters that preserve meaning | medium |
| 3 | **Queries in specifications; delegate parameters in queries; repeatable sequences** | Contracts written in LINQ; the `Any() ? Max()` false alarm has a fix | medium |
| 4 | **Iterator contracts: `YieldEnsures`, `Yielded`, `Before`, spec assemblies** | Facts from `yield return` methods; user-written operators | large |
| 5 | **`Spec.Calls`, `Spec.ChangesOf`, invariants in lambdas** | `ForEach` and user-written callbacks with captured state | medium |
| 6 | **`IEnumerator<T>` by hand**, used and implemented, over the same trace | `while (e.MoveNext())`, hand-written enumerators | medium |

Step 3 comes before 4 and 5, since both state their invariants with queries. Step 2 depends only on step 1.

## What was checked, and what wasn't

- **Against the real verifier:** the plain visitor's own generated Boogie, unchanged, fails 3 of its 8 procedures. With the first
  fact added by hand, 1; with both, none.
- **By small hand-written Boogie files, all under half a second:** iterator contracts and their consumer; `Keep` against
  LINQ's `Where`, with a wrong version refused; `Each` with a chain of states; the generic visitor with boxed results; the visitor with state.
  Each file has an `assert false` or a wrong version that fails, so they aren't vacuous.
- **Not checked:** these encodings inside a real translation, with its heap and its triggers. Speed there is the main risk, above all for
  two-state `Spec.Post` (each state is a tuple of all the maps) and for nested queries in invariants.
- **The callback rule** was proved for one invariant by induction over the chain of states, not in general.
- **The inferred measure** (now step 1's `$made`) is an argument, not a check. It needs the constructors' escape analysis to be exactly right.

## Research used

- **Denis and Jourdan, [Specifying and Verifying Higher-order Rust Iterators](https://link.springer.com/chapter/10.1007/978-3-031-30820-8_9)
  (TACAS 2023).** Iterators as state machines with `produces` and `completed`; a structural loop invariant for free. They
  also found that a stateful closure needs the elements so far as ghost data, to avoid a manual induction. That is
  `Spec.Before` in a lambda.
- **Bílý, Hansen, Müller and Summers, [Compositional Reasoning for Side-effectful Iterators and Iterator Adapters](https://arxiv.org/pdf/2210.09857).**
  `produced`, `completed`, a two-state `step`, and its closure `leadsto`. Here the user's invariant takes `leadsto`'s place, so there is no
  transitivity to prove.
- **Filliâtre and Pereira, [A Modular Way to Reason About Iteration](https://researchportal.ip-paris.fr/en/publications/a-modular-way-to-reason-about-iteration/)
  (2016).** The origin of the two predicates. Read through the two papers above and
  [Chirica and Pereira 2025](https://arxiv.org/html/2506.20310v1), not in full.
- **[Dafny's reference manual](https://dafny.org/dafny/DafnyRef/DafnyRef).** `yield ensures`, and function types with `requires` and `reads`.
- **Parkinson, [When separation logic met Java (by example)](https://www.cs.ru.nl/ftfjp/2006/paper01.pdf).** Predicates whose definition the
  receiver's class selects, applied to the visitor pattern. Introduction read, not the visitor proof.
- **[ATS's documentation](https://ats-lang.sourceforge.net/htdocs-old/TUTORIAL/contents/higher-order-functions.html).** Function types
  carry effects, from none to all. `Spec.Changes` is the finer version of that. Seen in search results only.
- **Abstracts only:** Wolff et al., [Modular Specification and Verification of Closures in Rust](https://www.cs.ubc.ca/~alexsumm/papers/WolffBilyMathejaMuellerSummers21.pdf);
  Nordio et al., [Reasoning about Function Objects](https://rd.springer.com/chapter/10.1007/978-3-642-13953-6_5).
- **Not reached:** Jacobs, Meijer, Piessens and Schulte, *Iterators revisited* (2005): not found online, and its 2006 follow-up didn't load.
  Krishnaswami et al., *Design Patterns in Separation Logic*: the search didn't show a visitor in it.
