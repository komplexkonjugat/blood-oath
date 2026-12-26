# Writing and checking mathematical proofs

Build [Blood Oath](../README.md#get-started) and put `build/bin` on `PATH`.
From the repository root, try:

```sh
blood-oath proof check math/foundations.proof
blood-oath proof check math/paths.proof
blood-oath proof bench math/sorting.proof --json
```

Each command checks a complete ordered collection of definitions and theorems.
Proofs concern the pure functions defined in these files. To connect a
proof to a Blood function, use the [linked verifier](BRIDGE.md). It uses
the same calculus. You can [attach derivations](#attaching-a-proof-to-a-blood-function)
for an inline contract or supply an [Oath](FROZEN.md), a specification
pinned outside the function, and a proof graph.
For an example shared by two algorithms, see the [prime library](../math/primes.proof)
and its use in [trial division and a sieve](PRIMES.md).

## A first theorem

Save this as `math/successor.proof`:

```text
import foundations

theorem next_right(n: Nat) -> n + 1 == Succ(n) {
    induction n {
        Zero => refl
        Succ(k, ih) => ?
    }
}
```

Run `blood-oath proof goals math/successor.proof --json`. A hole stops the
check. Look at `diagnostic.expected`, `diagnostic.assumptions` and
`diagnostic.at`. The induction hypothesis `ih` says `k + 1 == Succ(k)`.
The successor branch must establish `Succ(k) + 1 == Succ(Succ(k))`. Since
addition recurses on its first argument, the left side computes to
`Succ(k + 1)`. Apply `Succ` to both ends of `ih`:

```text
        Succ(k, ih) => cong(Succ, ih)
```

Run `blood-oath proof check math/successor.proof` after replacing the hole.
Alternatively the existing `add_succ` and `add_zero` give the whole proof
as `trans(add_succ(n,0), cong(Succ, add_zero(n)))`.

Theorems may refer to earlier checked theorems. Definitions are transparent:
their values participate in conversion. Theorem bodies stay opaque. There is
no axiom or unchecked recursive declaration.

### Read a failed conversion

Run `blood-oath proof check math/rejected/append_length.proof --json`.
This [deliberately incorrect append](../math/rejected/append_length.proof)
promises one extra element. It exits 1. In `diagnostic`:

- `file`, `at.line`, `at.column` and `declaration` point to `append`, line
  10, column 16. `conversion_site` is `induction base`.
- `assumptions` includes `ys : Vector<T, m>`. The goal requires
  `Vector<T, ((0 + m) + Succ(0))>` (`expected`); returning `ys` gives
  `Vector<T, m>` (`inferred`). Correct the length in the statement.
- `code` is `E_GOAL_MISMATCH`. `budget.cause` is `none`, with 1,999,332
  fuel and 65,169 arena nodes left. Increasing proof search cannot make
  the two lengths equal.

An exhausted elaboration budget reports `limit` instead. Check `budget.cause`
and the remaining fuel, arena space and, when exporting tables, node allowance.
For long terms the printer uses `…`. Source failures in linked attachments
also include `diagnostic` in JSON; the linked verdict is `UNKNOWN` (exit 2).
If a specification fails to elaborate, `claim --json` returns `reason`
and `diagnostic` without a candidate digest (exit 2).

## Reading the language

| Source | Meaning |
|---|---|
| `Type`, `Type(1)`, … | Predicative universes starting at level zero. `Type : Type(1)`. |
| `forall(x: A) -> B(x)` | Dependent function type. `A -> C` ignores the argument. |
| `fn(x) => body` | Lambda checked against a function type. Supply `fn(x: A)` to synthesize its type. |
| `f(a,b)` | Curried application, equivalent to `f(a)(b)`. Partial applications are useful with `cong`. |
| `Sigma(A, fn(x) => B(x))` | Dependent pair type. Write `pair(a,b)` in checking position and project with `fst` and `snd`. |
| `x == y` | Identity type for values of a common small type. `refl` checks by conversion; `refl(x)` synthesizes a path. |
| `symm(p)`, `trans(p,q,...)`, `cong(f,p)` | Reverse, compose, or apply a function with constant result type to a path. |
| `rewrite(p,B,d)` | Transport `d : B(x)` along `p : x == y` to `B(y)`. |
| `rw(p,q,...,d)` | Rewrite the goal left to right, then check `d`. Matches all syntactic occurrences under binders; use explicit transport for a different motive. |
| `let u = value; body` | Local abbreviation. An optional `: A` specifies a type. The value is checked even if unused. |
| `cases b { True(t) => ... False(f) => ... }` | Split on a Boolean expression. Each branch has an equation, `b == True` or `b == False`. |

`induction` expects a local variable and a goal. Its branches provide both
structural recursion and induction:

| Type | Base | Step and available data |
|---|---|---|
| `Nat` | `Zero` | `Succ(k, ih)` |
| `Vector<T,n>` | `Nil` | `Cons(k, x, tail, ih)` where `tail : Vector<T,k>` |
| `List<T>` | `Empty` | `Link(x, tail, ih)` |

`ih` is the recursive result for the predecessor or tail. To use it at
different values of another argument, put that argument in the result type:
`def le(a: Nat) -> Nat -> Bool` in [order.proof](../math/order.proof)
returns a function, so `ih` accepts any right operand. Vector induction
abstracts the length and vector together. Move assumptions depending on
them into the result with `forall` when the motive requires it.

`Nat` and `Vector` induction require the goal to inhabit `Type`. For
example, a goal of `Type` itself inhabits `Type(1)` and is too large.
Boolean cases and list induction can also produce small types. They use
the fixed `BoolElim1` and `ListElim1` signatures for this purpose. Adding
general level parameters would require specifying their instantiation,
conversion and encoding; see the [kernel scope](../kernel/RULES.md#intended-scope).

### Choosing a rewrite

For `p : x == y`, `rw(p, d)` changes **all** syntactic occurrences of `x`
in the current goal to `y`, including occurrences in binder domains and
bodies. Matching accounts for bound variables and performs neither
definition unfolding nor β-reduction. Given
`def zero -> Nat { 0 }`, a path starting at `zero` will miss a goal written
using only `0`. Conversion can still see that `zero` and `0` compute alike.
If `v : Vector<T,n>` stays fixed, changing its expected length alone can
make the abstracted goal ill-typed. Use `rewrite(p,B,d)` with an explicit
family or generalize `v` to make the transport precise.

`rw(p,q,d)` first applies `p`, then `q`, then checks `d` at the new goal.
The elaborator transports the proof back in reverse order. A chain adds
one motive and a constant number of `IdElim` applications per path. For
fixed-size goals and paths, the proof syntax grows linearly with the
number of rewrites. Work also depends on the successive goal sizes:
a replacement can itself introduce multiple matches. Export shares
identical subterms. Splitting large chains into named lemmas can reduce
conversion work.

### Files and names

An initial `import name` reads `name.proof` in the same directory. Imports
are visited depth first, once per resolved path. By default the checker
collects the files into a single ordered module with no forward references,
cycles or duplicate global names. Use [modular imports](#modular-imports)
to give each file its own scope.
Each file must contain complete declarations. `//` starts a line comment.
Identifiers use ASCII letters, underscores and digits, start with a letter
or underscore, and occupy at most 64 bytes. Local names can hide globals;
diagnostics in the default mode qualify hidden names with `global.`.
Reusing an active local name is an error. `infix + = add` binds an
operator to a previous declaration, with precedence `*`, then `+`/`-`,
then `==`, then `->`.
Numbers up to 64 abbreviate iterated `Succ`. This is the literal limit
in standalone files. Modular sources can use [binary notation](#large-naturals)
for larger numbers. The mathematical type `Nat` is unbounded.

Each import closure has limits of 32 files, 256 KiB of UTF-8 input and
32,768 tokens. Expression nesting and local contexts are limited to 48.
Line and column numbers start at one; columns and zero-based offsets count
bytes. In the default mode the [module limits](../kernel/RULES.md#ordered-modules)
apply to all imported declarations together.

### Modular imports

Add `--dag` to a `proof` command to check each file as a separate module.
For example, [combined.proof](../math/combined.proof) imports `examples`
and `bridge`. Both libraries use arithmetic. They also give different
meanings to `Run`, `Fits` and `done`. This declaration takes a sorted run
and constructs an execution result containing its length:

```text
import examples
import bridge

def count_rows(r: mergesort.Run(Record,field)) -> run.Run {
    returned(length(Record,fst(r)))
}
```

In this scope, bare `Run` is ambiguous. Use the defining file's stem to
qualify a name, including a transitive import. The rest of the example
uses `unsigned.Fits` and `midpoint.Fits` for two different bounds, and
`bridge.done` and `binary.done` for a correctness proof and an empty
search result. A bare global is available only when exactly one visible
declaration has that name. A later declaration in the importing file
cannot break a tie. Local binders still have priority over bare globals.

Every file must be named `name.proof` and contain at least one declaration.
Its scope consists of its direct and transitive imports and earlier local
declarations. Importing two siblings in a root gives neither sibling
access to the other. Put each direct import on its own line, once, in
the desired order. Shared dependencies are checked once. Conflicting
imported infix bindings are rejected. The source limits above still
apply to the whole closure. Each file has its own module limits and
the closure also has [graph limits](../kernel/RULES.md#graph-limits).

```sh
blood-oath proof check math/combined.proof --dag
blood-oath proof export math/combined.proof --dag --out build/combined.ogs
blood-oath proof certify math/combined.proof --dag --out build/combined.ogp
blood-oath proof replay math/combined.proof build/combined.ogp --dag
blood-oath proof replay build/combined.ogs build/combined.ogp --dag --json
blood-oath proof bench math/combined.proof --dag --json
```

With a `.proof` input, `proof replay` reconstructs all dependencies,
statements and transparent definitions. It skips balanced theorem bodies
in **every** file; you can also write `;` in their place.
Standalone Check needs the independently selected `.ogs` and the
matching `.ogp`. Both routes check the entire graph from
scratch. The default `.ocs`/`.ocp` mode and `--dag` are explicit choices;
there is no retry in another mode. Ordinary contract attachments use the
exact ordered suffix described below. Oath attachments can import
[private modules](FROZEN.md#writing-an-attachment).

In the JSON report, `subject` is the digest of the complete `.ogs`,
`graph.root` is the root module ID, and theorem names start with the
zero-based module index in dependency postorder. The graph contains no
file names. The example checks **365 declarations in 27 modules** with
33,502 serialized nodes, exceeding the single-module limit of 32,768.
See the [wire format](../kernel/RULES.md#graph-framing) and
[independent graph checking costs](../lean/README.md#graph-replay).

### Large naturals

Run this example with `--dag`:

```sh
blood-oath proof bench math/compute.proof --dag --json
blood-oath proof export math/compute.proof --dag --out build/compute.ogs
blood-oath proof certify math/compute.proof --dag --out build/compute.ogp
blood-oath proof replay build/compute.ogs build/compute.ogp --dag
```

The [computation](../math/compute.proof) proves that the sum of the first
million squares is `333333833333500000`. Expanding a million recursive
calls would exhaust the checker. Instead, [squares.proof](../math/squares.proof)
defines the sum by recursion and proves `6*squares(n) == n*(n+1)*(2*n+1)`
by induction. [Machine bounds](../math/machine_bounds.proof) evaluates
each factor and product at the endpoint and proves the numerator is
strictly below `capacity(63)`. Cancellation identifies the answer.

To try the arithmetic notation, save this as `math/large.proof` and run
`blood-oath proof check math/large.proof --dag`:

```text
import digits
import polynomial

theorem next -> 1000000+1 == 1000001 { num_add(1000000,1) }
theorem product_at_max -> 1000000*1000001 == 1000001000000 {
    num_mul(1000000,1000001)
}
theorem fits -> Lt(1000001000000,pow2(63)) { num_bound(1000001000000,63) }
theorem step(n: Nat) -> n*(n+1)+2*Succ(n) == Succ(n)*(Succ(n)+1) {
    by_poly
}
```

The [literal elaborator](../proof/numerals.blood) resolves the exact
module identity of [bits.proof](../math/bits.proof) in the import closure.
Renaming a different pair of definitions to `bit0` and `bit1` cannot
select it. For decimal literals from 65 through `18446744073709551615`,
start at zero and read the bits most significant first. Each digit applies
`bit0(x) = x+x` or `bit1(x) = Succ(bit0(x))`. The linked machine library
provides the same notation through its own pinned prefix.

| Proof expression | Statement produced |
|---|---|
| `num_add(a,b)` | `a+b == c`, where `c` is the literal sum |
| `num_mul(a,b)` | `a*b == c`, where `c` is the literal product |
| `num_lt(a,b)`, `num_le(a,b)` | `Lt(a,b)`, `Le(a,b)` |
| `num_bound(a,k)` | `Lt(a,pow2(k))` for `k ≤ 64` |
| `by_poly` | The expected equality of small natural-number polynomials |

The `num_` forms take two literals and build applications of the
[digit lemmas](../math/digits.proof). A false comparison or a result
outside the literal range is refused. The [polynomial normalizer](../proof/polynomial.blood)
distributes products, sorts factors and summands and uses repeated summands
for small coefficients. Large binary literals stay atomic. Use the digit
lemmas for closed arithmetic, then `rw` to substitute the results.
All these producers emit ordinary proof terms subject to the same bounds
and fresh checking as a handwritten derivation.

For a large division, prove `d*q+r == n`, `Lt(0,d)` and `Lt(r,d)` and
apply [divmod_unique](../math/euclidean.proof). It gives both
`quotient(n,d) == q` and `remainder(n,d) == r`. For a known exact
multiple, `div_exact` and `rem_exact` use just positivity and `d*q == n`.
This keeps the quotient and remainder symbolic throughout checking.

## Attaching a proof to a Blood function

This section covers ordinary contracts. For a proof against a separately
approved function and domain, see [Oath attachments](FROZEN.md#writing-an-attachment).
For a caller with read-only inputs, see [reuse a scalar proof](SLICES.md#reuse-a-scalar-proof)
and [compare two slices](SLICES.md#compare-two-slices). Both use the same
proof language and kernel.

For a named function, `--dump-obligations` prints the statements before
proof search. The output is a `.proof` template with a `?` for each body.
Exit 0 here means the complete template was printed. To see the goals
after a successful check, use `--dump` on `prove` or `replay`.

For example, save this as `build/id.blood`:

```rust
fn id(x: u8) -> u8 ensures { r => r == x } { x }
```

Run `blood-oath prove build/id.blood id --dump-obligations > build/id.proof`.
In the `entry_` body, replace `?` with:

```text
let P = fn(v: Nat) => Holds(same(v,x));
let eq = same_refl(x);
take_yes(True,P,same(x,x),returned(x),fault,eq,done(True,P,x,refl,eq))
```

`eq` establishes both the BIR branch condition and the written promise at
the returned `x`. In the `live_` body, use `pair(refl,refl)`: at zero the
domain and the normal-return test both reduce to `True`. Check the result
with `blood-oath prove build/id.blood id --proof build/id.proof --budget 0`.

### Short attachments

The verifier already knows the statements. For the `id` example the
entire attachment can be:

```text
attach entry := fn(x,_) =>
    let P = fn(v: Nat) => Holds(same(v,x));
    let eq = same_refl(x);
    take_yes(True,P,same(x,x),returned(x),fault,eq,done(True,P,x,refl,eq))

attach live := pair(refl,refl)
```

Save this as `build/id_short.proof` and run:

```sh
blood-oath prove build/id.blood id --budget 0 --proof build/id_short.proof \
  --out build/id.ocp --costs --json
blood-oath replay build/id.blood id build/id.ocp
```

`attach ROLE := TERM` supplies a **complete term**. Include lambdas for
the parameters in the printed signature: here `x` and its unused width
proof `_`. The consumer supplies the expected type, the canonical statement
and its subject-specific label. You can mix explicit and short forms in
the same file. Each role must occur exactly once, in template order.
In an ordinary contract, refer to the earlier theorem by the name you
wrote: `entry` after `attach entry`, or the full `entry_…` label after
an explicit signature.

| Request | Short roles in order | Other obligations |
|---|---|---|
| Contract or Oath proof | `entry`, `live` | Keep `theorem progress` for the Boolean scan or `theorem all_widths` for the published mean when printed. |
| Slice caller | `entry`, `live` | Keep explicit `theorem swap` for the left caller of a [substitution](SLICES.md#substitute-a-helper). |
| Wrong result under an Oath | `domain`, `expected` | Prove the requested input and answer. See the [point example](FROZEN.md#refute-a-wrong-result). |
| Trap under an Oath | `domain` | The evaluator must confirm the trap. |

Use the shorthand only in the attachment itself. For a graph this means
the final `goal` module. Its imports and earlier roles are in scope;
for example, [the short difference proof](../examples/slices/first_diff_short.proof)
uses `goal.entry` in `live`. A forward reference, a missing helper, an
extra role or an unproved body fails. Standalone `proof` commands,
specifications and imported helpers require ordinary declarations.
`--dump-obligations` always shows the explicit statements so you can
review the obligations before writing a proof.

### A compound precondition

```sh
blood-oath prove examples/remaining.blood demo.remaining --dump-obligations
```

The [Blood source](../examples/remaining.blood) subtracts two bytes from
60. The `entry_` theorem covers all pairs satisfying their width bounds.
On the `x + y ≤ 60` branch, show `x ≤ 60` and `y ≤ 60 - x`, then restore
both subtractions to prove `(result + x) + y = 60`. The other branch must
exclude the pair safely. The `live_` theorem uses the entry proof at
`(0,0)`. The [restricted version](../examples/restricted.blood) requires
`x ≥ 5` first; its admission witness is `(5,0)`.

For a new function, save the template, replace each `?` with a derivation
and pass the file to `--proof`. Four worked derivations
([original](../examples/remaining.proof), [restricted](../examples/restricted.proof),
[countdown](../examples/countdown.proof), [recede](../examples/recede.proof))
already contain the bodies. Their `entry_KEY` and `live_KEY` placeholders
stand for the two subject-specific names. Run this from the repository
root to copy the names from your build and check all four proofs:

```sh
(
  set -eu
  for stem in remaining restricted countdown recede; do
    target=demo.$stem
    if [ "$stem" = restricted ]; then target=restricted.remaining; fi
    src=examples/$stem.blood
    out=build/$stem
    blood-oath prove "$src" "$target" --dump-obligations > "$out.goals"
    entry=$(sed -n 's/^theorem \(entry_[0-9a-f]*\).*/\1/p' "$out.goals")
    live=$(sed -n 's/^theorem \(live_[0-9a-f]*\).*/\1/p' "$out.goals")
    sed "s/entry_KEY/$entry/g; s/live_KEY/$live/g" "examples/$stem.proof" > "$out.proof"
    blood-oath prove "$src" "$target" --proof "$out.proof" --budget 0 \
      --out "$out.ocp" --cache build/cache
    blood-oath replay "$src" "$target" "$out.ocp"
    blood-oath prove "$src" "$target" --cache build/cache --budget 0
  done
)
```

`--proof` takes one UTF-8 `.proof` file for one named `prove` target. It
bypasses cache reads and automatic proof and counterexample search. A missing,
unfinished or mismatched proof gives `UNKNOWN`. The verifier checks the
attachment against the linked program before caching the certificate.
`--proof` with `replay`, a marked batch or
`--dump-obligations` is a usage error (exit 2).

The [attachment elaborator](../proof/module.blood) starts with the
[pinned library](BRIDGE.md#what-replay-establishes) and any generated
definitions. Standalone `proof check` lacks this environment. A scan
template shows `visit` in a comment and asks for `progress`. A published
midpoint template asks for `all_widths`.
When the [machine prefix](../math/machine.proof) or its
[loop](../math/loops.proof) or [recursion](../math/recursion.proof) extension is selected, the
attachment also supports compact literals and arithmetic proof expressions.

For a [scalar loop](BRIDGE.md#scalar-loops), the comments identify
the header and the live slots. `entry` has an `Exact` goal; `live` asks
for an admission proof at some finite number of visits. In `countdown`,
the state is one natural, the invariant is `Unit` and the decreasing
measure is the state itself. A bound of 2 visits suffices at input 1:
one subtraction, then an exit test. The step must also satisfy the
linked `ensures` branch on exit. The separate [loop under an Oath](FROZEN.md#prove-a-loop)
uses a two-cell state and an imported proof of progress.

For [direct recursion](BRIDGE.md#direct-recursion), see
[recede](../examples/recede.proof) for a contract attachment and
[two implementations under one Oath](FROZEN.md#prove-a-recursive-function) for
modular proofs. Two optional libraries support divide-and-conquer proofs:
[parity](../math/parity.proof) proves strict decrease for `n/2` when
`n > 0` and reconstructs the even and odd indices using `n%2`.
[Recurrence](../math/recurrence.proof) proves monotonicity and both
doubling identities for any `f` satisfying `Series(f)`. Its even proof
first moves the subtracted square to the other side of the identity,
then proves the subtraction is defined and cancels the square.

For explicit theorems keep the exact name and statement. Binder names
can change. Matching compares de Bruijn syntax after sharing identical
subterms, without unfolding definitions. Use local `let` bindings for helper
proofs and explicit calls such as `add(x,y)`. Imports, infix declarations,
extra globals and holes are refused. The usual [source limits](#files-and-names)
apply. The printer checks that the template signatures round-trip and
refuses goals that cannot be printed in full.

Only the proof tables are taken from the attachment. The consumer builds
the entire `.ocs` and checks every proof in the `.ocp` from scratch, then
confirms the admission witness in Blood's evaluator. Keep the two files together for
source Replay. The `entry_` and `live_` labels each bind half the subject
digest, which covers the compiler image. Regenerate the template after
rebuilding or changing the program and review any statement changes before
reusing a derivation. For explicit signatures use the commands above
to instantiate `entry_KEY` and `live_KEY` again. Short attachments derive
the new names from the reconstructed statements. The distribution
includes explicit attachments with the labels for its bundled executable.

## Checking a standalone certificate

```sh
blood-oath proof certify math/sorting.proof --out build/sorting.ocp
blood-oath proof export math/sorting.proof --out build/sorting.ocs
blood-oath proof replay math/sorting.proof build/sorting.ocp
blood-oath proof replay build/sorting.ocs build/sorting.ocp --json
```

The consumer chooses the statements and definitions. Review the `.proof`
source and imports or obtain the `.ocs` specification from a trusted source.
Checking against `.proof` source skips theorem bodies; they can be replaced by `;`.
`check`, `export` and `certify` require actual bodies. Checking against `.ocs` uses
only that file, the certificate and the checker. A digest identifies the
exact ordered statement graphs, including names and definitions. A checksum
detects corruption. The [kernel](../kernel/RULES.md#ordered-modules) checks
every term even if both digests match.

For example, run `proof certify` on the completed `next_right` from the tutorial. Then
replace its entire body, including braces, with `;` to make a specification:

```text
import foundations
theorem next_right(n: Nat) -> n + 1 == Succ(n);
```

The induction proof and the proof using `add_succ` produce different
certificates for the same theorem. Both certificates check against this
file. `proof check` on the specification alone reports an open goal.
Changing `1` to `2` in the specification invalidates both certificates.

Use `--json` last. Exit `0` means success, `1` means a refused judgment,
malformed proof or open goal, and `2` means a usage or file error. A refusal
may indicate a resource limit; it does not prove a negation. `goals` stops
at the first unsolved obligation. `bench` checks the proof, encodes the
certificate and checks it again from scratch. It reports nanoseconds,
sizes and process memory. See the
[benchmark procedure and results](BENCHMARKS.md).

## Inspect proof costs

```sh
blood-oath proof check math/addition.proof --costs
blood-oath proof bench math/combined.proof --dag --costs --json > build/costs.json
```

Use `--costs` with `proof` commands, `claim`, `prove`, `replay` or `equiv`.
`--dump-obligations` only prints a template, so it cannot be combined with
`--costs`. With `--json`, the optional `costs` object has two parts:

- `checking` describes **one successful check of the final module or
  graph**. `modules[i].declarations[j]` uses zero-based indices in the
  checked tables. Each declaration includes its name and `statement_nodes`,
  `definition_nodes` and `proof_nodes`. For a successful `claim` the graph
  is the specification. An OCV1 violation has no proof tables to profile.
- `elaboration` is an array of passes. `source` includes bodies;
  `statements` skips theorem bodies in `.proof` sources. Standalone Check against
  `.ocs` or `.ogs` has an empty array. Linked checks label the passes
  they actually run: `specification`, `attachment`, `callee`, with `left `
  or `right ` prefixes for comparisons. Source Replay can still elaborate
  the specification. Source module names identify files or reserved roles
  such as `spec` and `goal`. Checked graph indices identify the final
  order after composition. Supplied prefixes use `reserved_nodes` without
  charging source fuel for their declarations.

Each pass, module and declaration has a `work` record. `fuel` is the sum
of `synthesis_fuel`, `conversion_fuel` (including reduction and substitution)
and `traversal_fuel` (source operations such as rewriting). `nodes` counts
table entries. `peak_nodes` measures the largest live arena, including
the prefix; take the maximum across declarations. `arena_nodes_remaining`
is the space above that peak. `fuel_remaining` and `nodes_remaining` are
balances after the row, within the module for a declaration. A module
starts with at most 2,000,000 ticks and 32,768 nodes, further bounded by
the graph balance. A graph has 16,000,000 ticks and 262,144 nodes. The
live arena holds 65,536 nodes.

The [observer](../proof/costs.blood) rechecks declarations in order after
ordinary verification and compares the totals with that check. The
numbers describe proof work, excluding linking, proof search, the evaluator
and the observer's own extra pass. Whole-process timings with `--costs`
include additional work. Reports stay out of statements, certificates, Oath hashes and caches.
See [three measured attachments](BENCHMARKS.md#attachment-size-and-cost).

## Following the sorting proof

1. [Sequences](../math/sequences.proof) defines a chain of nondecreasing
   keys. `Stable` requires *the entire ordered list of records* selected by
   every key to be preserved. Equal counts alone would allow ties to reverse.
2. [Merge](../math/merge.proof) uses two nested list inductions. When a
   right head moves before the left run, its key is strictly smaller, so
   that bucket is empty on the left. This proves `merge_bucket`.
3. [Insertion](../math/insertion.proof) defines insertion directly and
   proves a local refinement to merging a singleton. [Merge sort](../math/mergesort.proof)
   independently carries adjacent sorted runs through a [binary counter](../math/carry.proof).
   Sortedness is part of the type of each run. Each recursion consumes a
   list constructor; carries recurse on fewer slots.
4. [Uniqueness](../math/unique.proof) uses only the specification. A smaller
   head key on either side would give a nonempty bucket opposite an empty
   one. The equal head key identifies the complete first record. Cancel it
   and use induction. [Equivalence](../math/sorting.proof) follows pointwise.
5. [Permutation](../math/permutation.proof) proves that insertion respects
   every small relation closed under identity, cons, adjacent swap and
   composition. Instantiate with equality of lengths or sums of arbitrary
   weights. Transport the result to merge sort using equivalence. There is
   no assumption of decidable record equality.

[Ties](../math/ties.proof) checks distinct payloads at one key across a run
boundary. [Paths](../math/paths.proof) illustrates a separate use of the
language: a dependent motive that varies with both the endpoint and the
proof of equality, and congruence between different fibers.

## Reading the binary search and index proofs

For the linked Blood implementation, see [binary search on slices](SLICES.md).
The following proofs work directly on mathematical lists. The linked search
uses the same linear reference for its sorted-input guarantee.

```sh
blood-oath proof check math/search.proof
blood-oath proof check math/access.proof
blood-oath proof check math/probes.proof
blood-oath proof bench math/index.proof
blood-oath proof check math/examples.proof
```

For `lower_bound` the passing prefix has keys `< target`; for `upper_bound`
it has keys `<= target`. Both ranks are gaps, so `length(xs)` is a valid
answer. The [linear reference](../math/linear.proof) counts passing heads
until the first failure. The [binary program](../math/binary.proof) chooses
one pivot, compares once and continues on one of the two remaining lists.
It returns a rank together with the visited intervals and outcomes.

- [Midpoint](../math/midpoint.proof) walks a nonempty interval to its
  middle. The decomposition recovers the original interval. For `n+1`
  records, the left and right lengths sum to `n`, and the left is equal to
  the right or larger by one. Both children are strictly shorter.
- `Trace` requires each recorded focus to reconstruct the current interval,
  both decreases, the correct decision, the rank update, and an empty
  interval at the end. `binary_safe` proves it for the actual computation.
  [Access](../math/access.proof) proves the validity of the pivot offset,
  both ranks even without sortedness, and the two partition implications
  at every existing index of a sorted input.
- [Boundary](../math/boundary.proof) proves any valid trace for a downward
  closed test on a sorted list has the linear rank. [Search](../math/search.proof)
  applies this twice, with precise inequalities on each side.
- [Capacity](../math/capacity.proof) proves `capacity(h) + 1 = 2^h`.
  [Height](../math/height.proof) shows that `height(n)` is the least `h`
  with `n + 1 <= 2^h`. A nonempty interval
  fitting level `h+1` has both children fitting level `h`. This prevents
  premature termination and gives the exact upper bound **ceil(log₂(n+1))**.
  The always-left path attains it. `lower_sharp` uses target zero;
  `upper_sharp` uses a constant positive key and target zero.
- One comparison means one application of the pivot test. `comparisons`
  counts the actual trace, with one event per nonempty step. The two
  [tie examples](../math/probes.proof) cost two and one respectively.
  Computing lengths, walking linked lists, evaluating keys, unary arithmetic,
  materializing traces and extracting the slice are outside this metric.
  **The logarithmic bound applies only to comparisons.**
- [Slice](../math/slice.proof) uses only sortedness and the partitions to
  identify `[lower, upper)` with the equal-key bucket. [Index](../math/index.proof)
  stores the key and a sorted run. `lookup_build_index` and `lookup_insertion`
  compose this result with stability. Both return the exact filtered list
  of **original records**, including repeated keys in input order.
  `index_substitution` proves equality of lookup results for each query
  without comparing the proofs of sortedness inside the two dependent pairs.
  See the [worked example](../math/examples.proof) with two different payloads.

## Checking defective implementations

The three `counter_*.proof` files are valid modules. Each contains defective
code, checks what the code computes, and proves a specific requested law
would imply `Void`. A [separate test](../proofcli/counter_tests.blood)
then attempts to pass the observation off as a proof of that law. It
requires a source type error and a kernel type error even after rebuilding
the specification, certificate and both digests. A timeout, malformed file
or fuel refusal fails this test.

| Module | Examples and failed obligations |
|---|---|
| [Sorting](../math/counter_sorts.proof) | Coalescing `[1,1]` loses a copy. Strict insertion and right-first merging reverse distinct tied payloads. Fabricated zeroes preserve sortedness and length but change counts. Discarding a merge tail loses a record. |
| [Search](../math/counter_search.proof) | For `[1,1]` and query `1`, the correct ranks are `0` and `2`; swapped tie rules or an early hit get them wrong. Keeping a pivot can leave a singleton unchanged. Rank `1` is invalid on `[]`. Two probes exceed `ceil(log₂ 2)`; suppressing both events also invalidates the trace. |
| [Index](../math/counter_index.proof) | Subtracting one from the exclusive upper rank drops the last of two matching payloads. |

```sh
blood test proofcli --engine native --timeout 120
blood-oath proof check math/counter_index.proof
```

There are 14 constructive `refute_*` theorems for these 13 false
propositions: hiding the probes violates both `honest_count` and the execution
relation (`refute_hidden_trace`). The [Lean tests](../lean/Tests.lean)
also encode all 13 in valid frames and check for a conversion
mismatch with fuel left.

## Boundaries of the proof language

See the [intentional omissions](../kernel/RULES.md#intended-scope) for
universe levels, equality and inductive families. A `proof` command checks
the chosen mathematical definitions and statements. For a Blood function,
use `prove` or `replay` to [derive the statements from linked BIR](BRIDGE.md).
Both routes use the same `oath.core` rules. Giving two definitions the same
name cannot establish that they behave alike.
