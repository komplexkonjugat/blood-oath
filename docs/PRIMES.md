# Counting primes with one bit per odd number

The [packed sieve](../examples/primes/packed.blood) counts primes through
10,000,000 using 625,000 bytes. It agrees with [trial division](../examples/primes/trial.blood)
on all **10,000,001 inputs**. A [one-line change](../examples/primes/mask.blood)
keeps every access in bounds but counts 9 as a prime. Here is how to
check the substitution and reproduce the mistake.

## What counts as prime?

For each `t`, try every ordered pair of factors from 2 through `t`,
inclusive. The [Oath](../examples/primes/spec.proof), a specification
pinned outside the programs, expresses this search with two Boolean
folds. A third fold counts the candidates that are at least 2 and have
no such factorization:

```text
Composite(t)  iff  ∃ a b, 2 ≤ a ≤ t ∧ 2 ≤ b ≤ t ∧ t = a*b
Prime(t)      iff  2 ≤ t ∧ ¬Composite(t)
π(0)          = 0
π(k+1)        = π(k) + (if Prime(k+1) then 1 else 0)
```

In the successor case `t = k+1`, the `k` indices `0..k−1` give exactly
the factors `2..t` after adding two. The reference mentions no remainder,
square cutoff, loop state or sieve. All five programs have the scalar
interface `i64 → i64`, with nonnegative inputs and results. Each
Oath manifest selects 6 as the admission witness.

| Program | Domain (inclusive) | Result |
|---|---|---|
| [Trial division](../examples/primes/trial.blood) | `0..10,000,000` | `PROVED`: returns `π(n)` |
| [Odd-only packed sieve](../examples/primes/packed.blood) | `0..10,000,000` | `PROVED`: returns `π(n)` |
| [Sieve with a wrong mask](../examples/primes/mask.blood) | `0..10,000,000` | `REFUTED`: returns 5 at 9, expected 4 |
| [Byte sieve](../examples/primes/sieve.blood) | `0..1,000,000` | `PROVED`: returns `π(n)` |
| [Sieve with a wrong stride](../examples/primes/stride.blood) | `0..1,000,000` | `REFUTED`: returns 4 at 6, expected 3 |

The [restricted Oath](../examples/primes/million.proof) changes
only `D`. Index `n` needs a byte, so the byte sieve allocates 1,000,001
cells. Blood 0.0.23's evaluator allows at most 1,048,576 elements in a
fixed array repeat. One byte per integer through 10,000,000 would exceed
that limit. `equiv` requires the same Oath hash, including the domain.
The byte sieve cannot substitute for either full-domain solver.

## Prove and Replay

Run these commands from the [source build](../README.md#get-started)
with `build/bin` on `PATH`. First review the definitions and the
[trial](../examples/primes/trial.oath), [packed](../examples/primes/packed.oath),
[mask](../examples/primes/mask.oath), [sieve](../examples/primes/sieve.oath)
and [stride](../examples/primes/stride.oath) Oath manifests. `claim` prints
a candidate Oath hash. In use, [pin the reviewed value](FROZEN.md#review-the-oath)
independently of the submission.

```sh
p=examples/primes
full=50f2ff71d46ba4babba4d3de760abe4215d2a88dea2b18613197bac6ebc23430
million=78745bfe9442c28e1417a9d7f6e57cd5b08ee91e1b125de6bc498030ec08343b
blood-oath claim "$p/trial.oath" --json
blood-oath claim "$p/packed.oath" --json
blood-oath claim "$p/sieve.oath" --json
blood-oath prove "$p/trial.blood" demo.trial --frozen "$p/trial.oath" \
  --expect-claim "$full" --proof "$p/trial.proof" --budget 0 \
  --out build/trial.ogp --emit-bir
blood-oath prove "$p/packed.blood" demo.packed --frozen "$p/packed.oath" \
  --expect-claim "$full" --proof "$p/packed.proof" --budget 0 \
  --out build/packed.ogp --emit-bir
blood-oath prove "$p/sieve.blood" demo.sieve --frozen "$p/sieve.oath" \
  --expect-claim "$million" --proof "$p/sieve.proof" --budget 0 \
  --out build/sieve.ogp --emit-bir
blood-oath replay "$p/trial.blood" demo.trial build/trial.ogp \
  --frozen "$p/trial.oath" --expect-claim "$full"
blood-oath replay "$p/packed.blood" demo.packed build/packed.ogp \
  --frozen "$p/packed.oath" --expect-claim "$full"
blood-oath replay "$p/sieve.blood" demo.sieve build/sieve.ogp \
  --frozen "$p/sieve.oath" --expect-claim "$million"
```

Each positive proof has an `entry` for the whole domain and a `live`
proof of admission at 6. Blood also executes that input within a
[100,000-step limit](BRIDGE.md#scalar-loops). The choice matters:
trial division already exceeds that limit at 859. The `entry` theorem
still covers every input through 10,000,000.

The verifier derives the guarded loops from the linked program. To see
the obligations before writing a proof:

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
checks the example's copies of [primes](../examples/primes/primes.proof)
and [words](../examples/primes/words.proof) against the library byte for byte.

## Check the full-domain substitution

Use the two individual certificates above to make one ordered certificate:

```sh
blood-oath equiv "$p/trial.blood" demo.trial "$p/packed.blood" demo.packed \
  --frozen "$p/trial.oath" --right-frozen "$p/packed.oath" --expect-claim "$full" \
  --left-proof build/trial.ogp --right-proof build/packed.ogp \
  --budget 0 --out build/trial-packed.ogp
blood-oath equiv "$p/trial.blood" demo.trial "$p/packed.blood" demo.packed \
  --frozen "$p/trial.oath" --right-frozen "$p/packed.oath" --expect-claim "$full" \
  --replay build/trial-packed.ogp
```

Both commands return `PROVED`. Replay needs only the combined pair of
files, both programs and their Oath inputs. It reconstructs both loops
in each program, checks their proofs and the equality of the results,
and runs both programs at 6. Reversing the arguments changes the subject;
the same certificate then gives `UNKNOWN`.

## What each bit means

For `n < 2`, return zero. Otherwise count 2 once, then consider odd
`p` starting at 3. Each odd `t` has a unique address:

```text
byte = t / 16        bit = (t / 2) % 8        t = 16*byte + 2*bit + 1
```

The [coordinate proof](../examples/primes/coordinates.proof) uses integer
division with remainder twice. The largest odd candidate is 9,999,999,
at byte 624,999, bit 7. The even endpoint needs no storage. The
[word library](../math/words.proof) shows that `x & (1 << bit)` tests
exactly that bit and `x | (1 << bit)` sets it. The [update proof](../examples/primes/packed_bits.proof)
handles two ways another candidate can survive a write: a different byte,
or a different bit in the same byte.

Before testing `p`, an odd `t ≤ n` has its bit set exactly when it has
a factorization `t = d*q` with `2 ≤ d < p` and `d ≤ q`. That is the
[same rule](#what-each-byte-means) used by the byte sieve, restricted to
odd candidates. The [packed proof](../examples/primes/packed_rows.proof)
then treats an unmarked `p` as prime. It increments the count and
crosses out `p*p, p*p + 2*p, …` through `n`. The intermediate multiple
`m + p` is even, so advancing twice by `p` misses no odd multiple.

The [inner loop proof](../examples/primes/strike.proof) checks the shift
count and the index of the read. It checks the destination again, even
when the compiler marks the store `Proved`. The [outer loop](../examples/primes/odd_loop.proof)
tracks [the count](../examples/primes/odd_count.proof) through the last
candidate, including exits at even `n`. Each loop has a decreasing
distance to its exit. The proof covers the last increment and the square
even when `p*p > n` and the marking loop never writes.

## The wrong mask

At 9 the correct write sets bit `(9 / 2) % 8 = 4` in byte zero.
Writing bit `9 % 8 = 1` instead marks 3 after it was already counted.
When the program reaches 9 it reads bit 4, finds it clear and counts a
fifth prime. The [pointwise proof](../examples/primes/nine.proof) checks
that 9 is permitted and that the answer is 4. Blood's evaluator must
reproduce 5. Both commands return `REFUTED` (exit 1).

```sh
blood-oath prove "$p/mask.blood" demo.mask --frozen "$p/mask.oath" \
  --expect-claim "$full" --counterexample 9:4 --proof "$p/nine.proof" \
  --budget 0 --out build/mask.ocv --emit-bir
blood-oath replay "$p/mask.blood" demo.mask build/mask.ocv \
  --frozen "$p/mask.oath" --expect-claim "$full"
```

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
`prime_count` and the Oath's `pi` are definitionally equal; `reference`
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
The [visit bound](BRIDGE.md#scalar-loops) is independent of checker fuel.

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
[checks all five programs and the substitution](../lean/Checks/PrimeTests.lean)
against that interpretation, including both recorded counterexamples
and their failing machine executions. See [coverage](../lean/README.md#certification-coverage)
for the distinction between those runs and the universal kernel theorems.
