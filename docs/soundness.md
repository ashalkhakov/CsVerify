# Soundness

What "verified" means, what it rests on, and why each part of the verifier keeps it.

1. [What "verified" means](#what-verified-means)
2. [What is trusted](#what-is-trusted) (A1 to A11)
3. [What the verifier assumes, and who proves it](#what-the-verifier-assumes-and-who-proves-it)
4. [Why each mechanism is sound](#why-each-mechanism-is-sound)
5. [What no published result covers](#what-no-published-result-covers) (N1 to N4)
6. [References](#references)

How all of this is tested is in [Testing the verifier](testing.md).

## What "verified" means

Let a method M be reported verified, with no errors. Then every run of M that starts in a state satisfying its
preconditions, under A1 to A11, has these properties:

1. **Safety.** No obligation is violated: no `Spec.Assert` fails; no index is out of range; no divisor is zero; no null
   is dereferenced, or passed where the type says not null; no run-time integer overflows outside `unchecked` (in
   `checked` code it throws); no callee is called outside its precondition; nothing is written without the permission,
   view or frame that allows it; no linear value is used twice or lost.
2. **Partial correctness.** If M returns, its postconditions hold; if it throws an `E`, its `EnsuresOnThrow<E>` hold.
3. **Total correctness of proofs.** A lemma, a `[Pure]` function or a `[GhostFunction]` terminates wherever its
   precondition holds, and doesn't throw. An ordinary method terminates where it gives `Spec.Decreases`.

It is modular: each callee is taken to meet its contract, which verifying the callee proves (of a library, A8 assumes
it). So verifying every method gives it for the program (Hoare's rule for recursive procedures).

**"Unknown" is never "proved".** An obligation the solver can't decide is an error, and so is a construct the verifier
doesn't translate (CSV1901, CSV1902). A false proof can therefore only come from something assumed.
Two tests look for that: the axioms every program gets have a [model](testing.md#the-axioms-have-a-model), and what is
assumed in code is [held against real runs](testing.md#runs-state-by-state).

**Out of scope:** running out of memory or stack, reflection, and whether ordinary methods without `Spec.Decreases`
terminate ([Limitations](limitations.md)).

## What is trusted

**The tools**
- **A1. The solver.** Boogie makes verification conditions as its papers say, and Z3 answers `unsat` only of
  unsatisfiable queries.
- **A2. The front end.** Roslyn's operation trees and flow graphs mean what C# means. Börger, Fruja, Gervasi and Stärk
  gave early C# a formal semantics; nothing published covers async, spans, records or patterns (N1).
- **A3. The analyzers.** The linearity, ghost, purity and array analyzers enforce their rules. A method with an analyzer
  error isn't verified.
- **A4. Erasure.** The erased program is the original without its ghost code, which can't write run-time state.
- **A5. The cache.** With `--cache`, a method proved before is proved while its key is unchanged: a hash of its
  procedure, what its proof reaches, the options and the builds ([Faster runs](running.md#faster-runs)). An axiom that
  names nothing the proof reaches isn't in the key: it could matter only if the axioms contradicted each other (they have a [model](testing.md#the-axioms-have-a-model)).

**The runtime**
- **A6. .NET runs the program as the C# and CLI specifications say.** `float` and `double` are IEEE 754 with
  round-to-nearest-even and no extended precision (ECMA-335 permits it; RyuJIT doesn't use it).
- **A7. Threads.** No other thread writes what a method uses while it runs
  ([Async and concurrency](semantics.md#async-and-concurrency)). For fields guarded by a lock this is checked. `[Atomic]`
  fields are proved for every interleaving of the others' steps, given one order of writes for each field, and nothing
  about the order of different fields.

**Libraries**
- **A8. Library contracts.** `[ContractsFor]` stubs, LINQ's definitions, nullability annotations, and the model of
  [Entity Framework Core](entity-framework.md) describe the library: tested against it, not proved (N3). Library code
  writes only what it is handed and runs user code only through what it is handed. (To Entity Framework an expression
  tree is data: `EF.CompileQuery` doesn't run it.) A collection without a model changes only by a method handed it.
  `Guid.NewGuid()` never repeats a value. A method is proved as if EF had detected the navigations changed before it is
  called; a caller that left one to detect forgets the navigations after the call ([What EF
  links](entity-framework.md)).
- **A9. Sequences from code that isn't verified.** Enumerating a sequence writes nothing. Of every sequence the
  program makes this is checked where it is made (CSV1037); of one from elsewhere it is assumed.

**What the user asserts**
- **A10. Explicit trust.** `[Trusted]` bodies, `Spec.Assume`, the `Ieee` lemmas, `[TakesOwnership]` and `Spec.HandOver`.
- **A11. Options.** `--no-overflow` makes run-time integers mathematical; a check profile (`--checks`) assumes the kinds of
  obligation it leaves out.

## What the verifier assumes, and who proves it

A verification condition assumes much that no annotation says: a new object is a fresh one, a field declared not null
isn't null, an invariant holds. Each is sound for one of two reasons: something else proves it, or it is one of A1 to A11.

**The rule: a fact is assumed only where the code that establishes it has run.** "Something proves it" isn't enough. A
fact proved at the end of a constructor doesn't hold in what the constructor calls before that. Most false proofs found
so far broke this rule, so the last column says what may run too early, and what is done about it.

Every assumption the verifier makes names its reason (`Why`, a required argument); a test keeps this table complete.

| `Why` | It holds because | Where it is proved | What can run before that |
|---|---|---|---|
| `Made` | It defines a value the translation has just made or havocked, and some value is so | Nowhere: a definition | Nothing: the value is new |
| `Path` | It is the condition of the path taken | The branch, or the check that throws where it fails | A filter runs before the `finally` blocks on the way to its handler, so it is asked in the state of the throw |
| `Proved` | An obligation proved it on every way there | The check before it | Nothing: the check is on the same path |
| `Invariant` | It was proved where the object was built, or its permission given up | The end of the initializer or constructor, or before `this` escapes it; at the return of each member (CSV1015) | What a constructor calls: it is given `this` only once the invariant is proved. A filter that relies on the state of a call only half done is reported (CSV1041) |
| `Contract` | A callee's postcondition, or the method's own precondition | The callee's body and every override; each caller | Nothing: assumed after the call, or at entry |
| `Stored` | Memory holds it of every value of its place: allocated, of its type, not null where that says so | Each store, and wherever a value or an array's elements are handed over (CSV1014); a constructor's end | An object's fields before its constructor sets them: `this` escapes only with them set. A static field's before its type is initialized: checked in the type's initialization (CSV1039). An array's elements and a struct's fields before anything sets them: of these nothing is assumed where they are read |
| `Typed` | The runtime keeps to C#'s types (A6) | Nowhere: the CLI | Nothing: true in every state. (An array's element type isn't what its static type says; CSV0040 checks it) |
| `Library` | The library's member does so (A8) | Nowhere: tested | Not asked |
| `Linear` | Permissions to one object add up to at most one (A3) | The linearity analyzer | Nothing: true in every state |
| `Trusted` | The program says so (A10) | Nowhere | Not asked |
| `Unchanged` | Nothing wrote it since | The one definition of what code writes (N1) | What a use runs without naming it: a type's static initialization is among what a call may write |

## Why each mechanism is sound

Each mechanism is an instance of a published technique, used in the conditions under which it was proved. Checking those
conditions is where the verifier's work is, so a change to a mechanism must keep its last column.

**Control flow and exceptions**

| Mechanism | Sound because | Condition kept |
|---|---|---|
| Verification conditions from the flow graph | Weakest preconditions of unstructured programs (Barnett & Leino 2005) | Every block and edge is translated, or the method is reported |
| Loops: havoc, then the invariant | Hoare 1969, as Boogie desugars it | The havoc covers all the loop may change |
| `goto` cycles | Natural loops of a reducible graph | An irreducible graph is rejected |
| Inferred loop facts | Houdini (Flanagan & Leino 2001) | A run assumes only candidates it also proves |
| Termination | Well-founded rankings (Floyd 1967) | Checked across mutual recursion |
| Exceptions | Exceptional postconditions, as in JML and Spec# | Any call may throw; only `EnsuresOnThrow` is known after |
| Filters and `finally` | The CLR's two passes (Fruja & Börger 2006): find the handler, then unwind | Filters run in the state of the throw; the pending `finally` blocks run before the handler. A `finally` that awaits is a catch and a new throw, as the compiler makes it |
| Merged raises | State merging (Scheurer, Hähnle & Bubel 2016) | A resource is kept only if every raise holds it |

**Calls and inheritance**

| Mechanism | Sound because | Condition kept |
|---|---|---|
| Modular calls | Hoare's procedure rule, as in Spec# and Dafny | Precondition proved, writes havocked, postcondition assumed |
| Virtual calls | Behavioural subtyping (Liskov & Wing 1994) by specification inheritance (Dhara & Leavens 1996) | Every implementation is held to its base's contract and frame |
| Guard clauses as preconditions | Hoare's rule: an inferred `Requires`, proved at each call | The guard stays; the body is proved without the precondition |

**Initialization**

| Mechanism | Sound because | Condition kept |
|---|---|---|
| Invariants of records and immutable classes | Data type induction (Liskov & Guttag 1986) | Proved wherever an object is finished, before `this` escapes; an unfinished object is no value of its class |
| Static fields: not null, one value for the run | Must-initialized analysis (Hubert & Pichardie 2009; Pereira et al. 2025) | Before each step of a type's initialization, all it may read, itself or through calls, is set (CSV1039); two types that use each other are followed through both |
| No null where a type says there is none, though `default(S)` and `new string[n]` hold nulls | A commit point, where a value's type starts to be true of it (Fähndrich & Leino 2003; Fähndrich & Xia 2007) | What the type says is proved wherever a value is handed over, stored or put in a collection, or an array becomes a sequence (CSV1014), and assumed only of what was. In generic code it is a predicate of the type argument, checked and assumed the same way |
| What a static constructor does | A call at the use, as the CLR runs it (Börger et al. 2005) | Its effects are applied at every use that may be the first, and count as the caller's; it may throw there |

**Heap and arrays**

| Mechanism | Sound because | Condition kept |
|---|---|---|
| One map per field; arrays as select and store | Burstall's component model (Bornat 2000); McCarthy 1962 | A write updates one map |
| Array covariance | A type qualifier: an array of static type `T[]` was made as one, unless a conversion says otherwise | A converted array is only read; it isn't stored, returned, or given to code that writes or keeps it (CSV0040) |
| `Spec.Modifies`, `Reads`, `Fresh` | Dynamic frames (Kassios 2006) | Writes are checked against the frame at entry |
| Rectangular arrays | An injection ℤ² → ℤ exists | Each index is checked against its dimension |

**Permissions and ownership**

| Mechanism | Sound because | Condition kept |
|---|---|---|
| `Spec.Acc`, cells, predicates | Implicit dynamic frames (Smans, Jacobs & Piessens 2009) with fractions (Boyland 2003), encoded as in Viper (Müller, Schwerhoff & Summers 2016); abstract predicates (Parkinson & Bierman 2005) | Permissions add up to at most one; predicate bodies frame themselves |
| Read shares | Counting permissions (Bornat et al. 2005) | A view is whole only with all its shares back |
| Views, `Own<T>`, trees, `Mem` | Stateful views (Zhu & Xi 2005); ownership (Clarke, Potter & Noble 1998) | Views are linear (A3) |

**Async and threads**

| Mechanism | Sound because | Condition kept |
|---|---|---|
| State across `await` | Framing in concurrent separation logic (O'Hearn 2004); confinement (Vitek & Bokowski 1999; Boyland 2001) | All that isn't held or confined is forgotten at each `await` |
| Locks | Resource invariants (O'Hearn 2004) | Proved at each release, before anyone can take the lock, and at each call that may take it again while it is held, a filter's too (CSV1024) |

**Pure functions and data**

| Mechanism | Sound because | Condition kept |
|---|---|---|
| `[Pure]`, `[GhostFunction]` | Definitional extension (Shoenfield 1967); fuel (Amin, Leino & Rompf 2014) | Proved total (CSV1011), free of effects (CSV0013), unfolded within its precondition (CSV1012) |
| A function in its own proof | Induction on the measure (Floyd 1967) | Any use of its recursion group, in code or in a specification, is at a smaller one, an override reached through the member it answers included; in its postcondition, itself is its result |
| Where a function's axioms hold | Functions underspecified outside their domain, as in Dafny (Leino 2010) | One guard (`Checks.Domain`, and its precondition; over a predicate, of the instance's snapshots) for its definition, postconditions and unfoldings ([boogie.md](boogie.md)) |
| The default measure of an object | Objects are built one after another, so "built before" is well-founded | A readonly field holds only what was built before its object: `this` doesn't escape before its fields are set (CSV1015) |
| A function keeps its value over a call that changes nothing there was | Framing by reachability: what was there refers only to what was | The call's frame keeps every map it writes; the function names no object it isn't given |
| Data records, tuples | Algebraic data types (Barrett, Shikanian & Tinelli 2007) | The hierarchy is closed (N4) |
| `Spec.Equal` where `Equals` is unknown | An uninterpreted relation | Fixed in one contract, fresh at each call |

**Numbers**

| Mechanism | Sound because | Condition kept |
|---|---|---|
| Bounded and mathematical integers | As in ACSL (Baudin et al.) | Each operation that can overflow is an obligation (CSV1010) |
| `float`, `double` | The SMT-LIB theory (Brain et al. 2015) | Rounding as .NET's (A6) |

**LINQ, collections and quantifiers**

| Mechanism | Sound because | Condition kept |
|---|---|---|
| Comprehensions | The list monad's laws (Wadler 1990, 1992; Cheney, Lindley & Wadler 2013) | Only rules valid for lists: not the union rule, which reorders |
| Counts, offsets, permutations, folds | Fresh symbols defined by recursion, or by a function that exists | Each axiom is guarded by where its sequence is defined |
| Ghost sequences, multisets, maps | Theories with models | Each axiom is true of the intended one |
| Triggers | Instantiating is sound whatever the trigger (Detlefs, Nelson & Saxe 2005) | `unknown` is a failure |

## What no published result covers

**N1. The translation from C#.**
- *Gap:* no semantics of today's C# exists to prove it against (A2).
- *Argument:* one per construct, where it is documented: `foreach` is the compiler's own lowering; operands are evaluated
  left to right, a place's once ([boogie.md](boogie.md#the-passes)); an argument by reference is copied in and out, the
  same without aliasing, which each call checks; a mutable struct is a value written back; a span is a base and an offset.
  What code *writes* has one definition, `Writes.cs`, held to the compiler's data-flow analysis form by form.
- *Stronger:* a small core with a semantics, to which the rest is desugared and tested against real implementations
  (Guha, Saftoiu & Krishnamurthi 2010), or a proof for each run (Parthasarathy et al. 2024; Lehner & Müller 2007).

**N2. The combination of styles.**
- *Gap:* views, dynamic frames, permissions, ownership trees and `Mem` share one heap; each is sound alone.
- *Argument:* all reduce to one permission mask. A write is allowed by a held permission, by the frame at entry, or because
  the method made the object ([One write rule](objects.md#mutable-objects)); every call transfers permissions as implicit
  dynamic frames do. Lending (`Spec.Modifies(Own.Tree(x))`) is the frame rule for one call.
- *Tested:* the end of every sample's methods is asked for a proof of `false`
  ([Runs, state by state](testing.md#runs-state-by-state)).
- *Stronger:* the mask written out as one calculus, with the styles derived.

**N3. The library.**
- *Gap:* contracts and LINQ's definitions are trusted (A8).
- *Argument:* conformance tests run each against the real member. A definition may be stronger than .NET where that only
  loses proofs, and a member that depends on when .NET runs a lambda isn't read at all.
- *Stronger:* verifying the library's own source.

**N4. Closed-world facts.**
- *Gap:* a record's closed hierarchy, a sealed override and "library code runs only what it is handed" are facts of the
  program as compiled.
- *Argument:* they hold in the compilation verified. Other code linked in could break them (a record derived in another
  assembly through its protected copy constructor).
- *Stronger:* checking them again where the program is linked.

## References

- Amin, Leino, Rompf. Computing with an SMT solver. TAP 2014.
- Barnett, Leino. Weakest-precondition of unstructured programs. PASTE 2005.
- Barrett, Shikanian, Tinelli. An abstract decision procedure for satisfiability in the theory of recursive data types. ENTCS 174(8), 2007.
- Baudin et al. ACSL: ANSI/ISO C Specification Language.
- Börger, Fruja, Gervasi, Stärk. A high-level modular definition of the semantics of C#. TCS 336, 2005.
- Bornat. Proving pointer programs in Hoare logic. MPC 2000.
- Bornat, Calcagno, O'Hearn, Parkinson. Permission accounting in separation logic. POPL 2005.
- Boyland. Alias burying: unique variables without destructive reads. Software: Practice and Experience 31(6), 2001.
- Boyland. Checking interference with fractional permissions. SAS 2003.
- Brain, Tinelli, Rümmer, Wahl. An automatable formal semantics for IEEE-754 floating-point arithmetic. ARITH 2015.
- Cheney, Lindley, Wadler. A practical theory of language-integrated query. ICFP 2013.
- Clarke, Potter, Noble. Ownership types for flexible alias protection. OOPSLA 1998.
- Detlefs, Nelson, Saxe. Simplify: a theorem prover for program checking. JACM 52(3), 2005.
- Dhara, Leavens. Forcing behavioral subtyping through specification inheritance. ICSE 1996.
- Fähndrich, Leino. Declaring and checking non-null types in an object-oriented language. OOPSLA 2003.
- Fähndrich, Xia. Establishing object invariants with delayed types. OOPSLA 2007.
- Flanagan, Leino. Houdini, an annotation assistant for ESC/Java. FME 2001.
- Floyd. Assigning meanings to programs. 1967.
- Fruja, Börger. Modeling the .NET CLR exception handling mechanism for a mathematical analysis. Journal of Object Technology 5(3), 2006.
- Guha, Saftoiu, Krishnamurthi. The essence of JavaScript. ECOOP 2010.
- Hoare. An axiomatic basis for computer programming. CACM 12(10), 1969.
- Hubert, Pichardie. Soundly handling static fields: issues, semantics and analysis. ByteCode 2009.
- Kassios. Dynamic frames: support for framing, dependencies and sharing without restrictions. FM 2006.
- Lehner, Müller. Formal translation of bytecode into BoogiePL. ByteCode 2007.
- Leino. Dafny: an automatic program verifier for functional correctness. LPAR 2010.
- Liskov, Guttag. Abstraction and specification in program development. MIT Press, 1986.
- Liskov, Wing. A behavioral notion of subtyping. TOPLAS 16(6), 1994.
- McCarthy. Towards a mathematical science of computation. IFIP 1962.
- Müller, Schwerhoff, Summers. Viper: a verification infrastructure for permission-based reasoning. VMCAI 2016.
- O'Hearn. Resources, concurrency and local reasoning. CONCUR 2004.
- Parkinson, Bierman. Separation logic and abstraction. POPL 2005.
- Parthasarathy et al. Towards trustworthy automated program verifiers: formally validating translations into an intermediate verification language. PLDI 2024.
- Pereira, van Bakel, Firlejczyk, Eilers, Müller. Modular reasoning about global variables and their initialization. OOPSLA 2025.
- Scheurer, Hähnle, Bubel. A general lattice model for merging symbolic execution branches. ICFEM 2016.
- Shoenfield. Mathematical logic. 1967.
- Smans, Jacobs, Piessens. Implicit dynamic frames: combining dynamic frames and separation logic. ECOOP 2009.
- Vitek, Bokowski. Confined types. OOPSLA 1999.
- Wadler. Comprehending monads. LFP 1990.
- Wadler. The essence of functional programming. POPL 1992.
- Zhu, Xi. Safe programming with pointers through stateful views. PADL 2005.
