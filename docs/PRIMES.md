# Counting primes with a mutable array

The [sieve](../examples/primes/sieve.blood) writes a byte for each
multiple it crosses out. Change `j += p` to `j += p + 1` and it still
terminates on input 6, with every access in bounds. It also reports four
primes: 2, 3, 5 **and 6**. To catch that error we need a specification
of the result.

## What counts as prime?

For each `t`, try every ordered pair of factors from 2 through `t`,
inclusive. The [frozen reference](../examples/primes/spec.proof) expresses
this search with two Boolean folds. A third fold counts the candidates
that are at least 2 and have no such factorization:

```text
Composite(t)  iff  ∃ a b, 2 ≤ a ≤ t ∧ 2 ≤ b ≤ t ∧ t = a*b
Prime(t)      iff  2 ≤ t ∧ ¬Composite(t)
π(0)          = 0
π(k+1)        = π(k) + (if Prime(k+1) then 1 else 0)
```

In the successor case `t = k+1`, the `k` indices `0..k−1` give exactly
the factors `2..t` after adding two. The reference mentions no remainder,
square cutoff, loop state or sieve. Both programs have the scalar
interface `i64 → i64`, with nonnegative inputs and results. The witness
is 6 in all three manifests.

| Program | Domain (inclusive) | Result |
|---|---|---|
| [Trial division](../examples/primes/trial.blood) | `0..10,000,000` | `PROVED`: returns `π(n)` |
| [Sieve of Eratosthenes](../examples/primes/sieve.blood) | `0..1,000,000` | `PROVED`: returns `π(n)` |
| [Sieve with a wrong stride](../examples/primes/stride.blood) | `0..1,000,000` | `REFUTED`: returns 4 at 6, expected 3 |

The [smaller specification](../examples/primes/million.proof) changes
only `D`. Index `n` needs a byte, so this sieve allocates 1,000,001
cells. Blood 0.0.23's evaluator allows at most 1,048,576 elements in a
fixed array repeat. One byte per integer through 10,000,000 would exceed
that limit. The proofs agree on the reference function, but `equiv`
requires identical Claims, including the domain.

## Prove and replay

Run these commands from the [source build](../README.md#get-started)
with `build/bin` on `PATH`. First review the definitions and the
[trial](../examples/primes/trial.oath), [sieve](../examples/primes/sieve.oath)
and [stride](../examples/primes/stride.oath) manifests. `claim` prints
a candidate digest. In use, [pin the reviewed value](FROZEN.md#review-the-claim)
independently of the submission.

```sh
p=examples/primes
full=50f2ff71d46ba4babba4d3de760abe4215d2a88dea2b18613197bac6ebc23430
million=78745bfe9442c28e1417a9d7f6e57cd5b08ee91e1b125de6bc498030ec08343b
blood-oath claim "$p/trial.oath" --json
blood-oath claim "$p/sieve.oath" --json
blood-oath prove "$p/trial.blood" demo.trial --frozen "$p/trial.oath" \
  --expect-claim "$full" --proof "$p/trial.proof" --budget 0 \
  --out build/trial.ogp --emit-bir
blood-oath prove "$p/sieve.blood" demo.sieve --frozen "$p/sieve.oath" \
  --expect-claim "$million" --proof "$p/sieve.proof" --budget 0 \
  --out build/sieve.ogp --emit-bir
blood-oath replay "$p/trial.blood" demo.trial build/trial.ogp \
  --frozen "$p/trial.oath" --expect-claim "$full"
blood-oath replay "$p/sieve.blood" demo.sieve build/sieve.ogp \
  --frozen "$p/sieve.oath" --expect-claim "$million"
```

Both positive proofs have an `entry` for the whole domain and a `live`
proof of admission at 6. Blood also executes that witness within a
[100,000-step limit](BRIDGE.md#scalar-loops). A small witness matters:
trial division already exceeds that limit at 859. The `entry` theorem
still covers every input through 10,000,000.

The verifier derives the guarded loops from the linked program. To see
the required statements before writing a proof:

```sh
blood-oath prove "$p/sieve.blood" demo.sieve --frozen "$p/sieve.oath" \
  --expect-claim "$million" --dump-obligations
```

The [attachment](../examples/primes/sieve.proof) imports `spec`, `loops`
and the private proof. It rewrites the initializer's length comparison
with `same_refl(1000001)`. This discharges the equality symbolically,
avoiding a million successor reductions during conversion. See the
[cost breakdown](BENCHMARKS.md#prime-counting) for the checking work
in the shared library, loop proofs and final attachments.

The private proofs [import siblings](PROOFS.md#files-and-names), and
Blood requires regular files in a package. The [build](../integration/build.blood)
checks that [the example's copy](../examples/primes/primes.proof) of
`primes.proof` matches [the library](../math/primes.proof) byte for byte.

## Why trial division can stop

The [mathematical library](../math/primes.proof) converts a successful
pair search into a sorted factorization `t = d*q` with `2 ≤ d ≤ q`.
Conversely, both factors in such a product are bounded by `t`, so the
search finds them. This gives `d*d ≤ t` even when `t` is a perfect square.

The [inner loop](../examples/primes/divisors.proof) has ruled out every
smaller factor below its current `d`. The proof establishes `d ≥ 2`
before every `%`, including the compiler's inferred `IntRemNonZero`.
If `t % d = 0` while `d*d ≤ t`, `exact_factor` supplies a valid cofactor.
If the square test fails first, any possible smaller factor would already
have been tried. The proof covers both ways out of `&&` and the repeated
square test after it.

The [outer loop](../examples/primes/candidates.proof) and the sieve's
final pass share [the same counting invariant](../examples/primes/counting.proof):
before testing `t`, `count = π(t−1)`. Its exit clause covers `n = 0`
and `n = 1`, when the initial `t = 2` already exceeds `n`. The library's
`prime_count` and the frozen `pi` are definitionally equal; `reference`
proves this with `refl`.

## What each byte means

Before testing `p`, the [outer invariant](../examples/primes/marks.proof)
says that for every `t ≤ n`, `marked[t]` is 1 exactly when

```text
Covered(p,t)  iff  ∃ d q, 2 ≤ d < p ∧ d ≤ q ∧ t = d*q.
```

All other cells through `n` are zero. This starts true at `p = 2`.
There are two cases:

- **Already marked.** Write `p = d*r` with `d < p` and `d ≤ r`. Every
  product `p*q` with `p ≤ q` is `d*(r*q)` with `d ≤ r*q`. An earlier
  row already covers it. `skip_composite` justifies skipping the entire
  marking loop when `marked[p] != 0`.
- **Unmarked.** The first possible product with smaller factor `p` is
  `p*p`. At the next write `j`, the [partial row](../examples/primes/crossing.proof)
  covers the old rows and the new products strictly below `j`. Equivalently,
  a mark means `Covered(p+1,t) ∧ (j ≤ t → Covered(p,t))`. Writing 1 makes
  this true for `t = j` at the new cursor `j+p`. At every other index
  the [array value is unchanged](BRIDGE.md#owned-byte-arrays), and
  `adjacent_multiples` excludes a missed product strictly between `j` and `j+p`.

When `j > n`, the [inner loop](../examples/primes/row.proof) passes the
completed array back to the outer loop. When `p*p > n`, every composite
through `n` has a smaller factor below `p`. The [final scan](../examples/primes/scan.proof)
can now count unmarked entries starting at 2.

Both proofs supply `n+2` visits per loop invocation. The
[decreasing measure](../examples/primes/bounds.proof) is the truncated
distance `max(n+1−i,0)` for cursor `i`, so an overshooting stride still
makes progress. The proofs also cover the last square test, every
increment, the potentially overshooting `j+p` and every subscript.
The [visit witness](BRIDGE.md#scalar-loops) is independent of checker fuel.

## The wrong stride

At `n = 6` the first row starts with `p = 2`, `j = 4`. The next write
should be 6. The buggy increment gives 7, so the loop exits with 6
unmarked. The [pointwise proof](../examples/primes/six.proof) establishes
the domain and reduces `pi(6)` to 3. Blood's evaluator must independently
return 4. Both commands below return `REFUTED` (exit 1).

```sh
blood-oath prove "$p/stride.blood" demo.stride --frozen "$p/stride.oath" \
  --expect-claim "$million" --counterexample 6:3 --proof "$p/six.proof" \
  --budget 0 --out build/stride.ocv --emit-bir
blood-oath replay "$p/stride.blood" demo.stride build/stride.ocv \
  --frozen "$p/stride.oath" --expect-claim "$million"
```

Changing the proposed answer to 2 fails the `expected` proof. Submitting
`6:3` against the correct sieve produces no disagreement. In both cases
the [verdict is `UNKNOWN`](../integration/prime_tests.blood).

The [Lean interpretation](../lean/Checks/PrimeSpec.lean) proves that the
two factor folds implement the bounded existential above. Compiled Lean
[checks the three linked examples](../lean/Checks/PrimeTests.lean) against
that interpretation, including the typed `OCV2` record and the failing
machine execution. See [certification coverage](../lean/README.md#certification-coverage)
for the distinction between those runs and the universal kernel theorems.
