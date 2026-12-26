# Blood Oath offline checks

For Linux x86-64, verify the release archive against a checksum you trust
before extracting it:

```sh
archive=blood-oath-0.5.0-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz
sha256sum -c "$archive.sha256"
tar -xzf "$archive"
cd blood-oath
```

Run the following checks from that directory. Keep the executable with
`bin/std-store-oath` and unset `BLOOD_STD_STORE` so it uses the bundled
library. No network access, separate Blood installation or Lean installation
is required. `--version --json` should report Blood Oath `0.5.0`, Blood
`0.0.23` (revision `f3fc22cb0beab5bef698feaf274a7d472deb61af`) and BIR
version `31`. Regenerate linked certificates and caches when changing compiler images.

Replay checks a certificate against the Blood source or reproduces a
counterexample. Standalone Check (`proof replay` with a pair of binary
files) checks the supplied mathematics. For programs with an external
promise, the Oath, review the definition and Oath manifest first.
Keep the approved Oath hash independently of the program and proof.
The CLI spells these options `--frozen` and `--expect-claim`.

```sh
unset BLOOD_STD_STORE
sha256sum -c proofs/SHA256SUMS proofs/LINKED.sha256 proofs/GRAPHS.sha256
bin/blood-oath --version --json
bin/blood-oath replay examples example.midpoint proofs/midpoint.ocp --dump
bin/blood-oath replay examples example.midpoint_u32 proofs/midpoint_u32.ocp --dump
bin/blood-oath replay examples example.first proofs/first.ocp --dump
bin/blood-oath replay examples/remaining.blood demo.remaining proofs/remaining.ocp --dump
bin/blood-oath replay examples/countdown.blood demo.countdown proofs/countdown.ocp --dump
bin/blood-oath replay examples/recede.blood demo.recede proofs/recede.ocp --dump
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
bin/blood-oath replay examples/frozen/double.blood demo.double proofs/double.ogp \
  --frozen examples/frozen/double.oath --expect-claim "$approved" --dump
bin/blood-oath replay examples/frozen/repeated.blood demo.repeated proofs/repeated.ogp \
  --frozen examples/frozen/repeated.oath --expect-claim "$approved" --dump
bin/blood-oath equiv examples/frozen/repeated.blood demo.repeated examples/frozen/double.blood demo.double \
  --frozen examples/frozen/repeated.oath --right-frozen examples/frozen/double.oath \
  --expect-claim "$approved" --replay proofs/equiv.ogp --dump
for name in bisect split; do
  bin/blood-oath replay "examples/frozen/$name.blood" "demo.$name" "proofs/$name.ogp" \
    --frozen "examples/frozen/$name.oath" --expect-claim "$approved" --dump
done
bin/blood-oath equiv examples/frozen/bisect.blood demo.bisect examples/frozen/split.blood demo.split \
  --frozen examples/frozen/bisect.oath --right-frozen examples/frozen/split.oath \
  --expect-claim "$approved" --replay proofs/bisect-split.ogp --dump
bin/blood-oath proof check math/foundations.proof
bin/blood-oath proof replay math/index.proof proofs/index.ocp
bin/blood-oath proof replay proofs/index.ocs proofs/index.ocp --json
bin/blood-oath proof replay math/combined.proof proofs/combined.ogp --dag
bin/blood-oath proof replay proofs/combined.ogs proofs/combined.ogp --dag --json
bin/blood-oath proof replay proofs/compute.ogs proofs/compute.ogp --dag
bin/blood-oath proof replay proofs/transfer.ogs proofs/transfer.ogp --dag
bin/blood-oath proof replay proofs/views.ogs proofs/views.ogp --dag
bin/blood-oath proof replay proofs/primes.ogs proofs/primes.ogp --dag
bin/blood-oath proof replay proofs/words.ogs proofs/words.ogp --dag
bin/blood-oath proof replay proofs/equiv.ogs proofs/equiv.ogp --dag
```

The first six replays link the functions again and reconstruct their
obligations. Both midpoints admit exactly `lo < hi` and return the floor
average in `[lo, hi)`. The `u32` contract classifies all 2⁶⁴ input pairs.
`first` returns the first true position, or 8 if all flags are false.
`remaining` admits exactly the byte pairs with `x + y ≤ 60` and returns
`60 - x - y`. `countdown` returns zero for every positive byte and excludes
zero. The recursive `recede` returns one for every positive byte and
excludes zero. Contract attachments already have the labels for this build.
The dumps show all linked obligations after the indicated library prefix.
Use `--json` without `--dump` to reproduce the reports in `midpoint.json`,
`midpoint_u32.json`, `first.json`, `remaining.json`, `countdown.json`,
`recede.json`, `double.json`, `repeated.json`, `equiv.json`,
`bisect.json`, `split.json` and `bisect-split.json`.

The pinned Oath uses `examples/frozen/spec.proof`: for each natural
`x ≤ 1000000`, `double`, `repeated`, `bisect` and `split` must return
`2*x` normally using nonnegative `i64` values. Admission is checked
at 3 for `repeated` and at 5 for the other three. Behavior outside
the domain is unconstrained. `equiv --replay` relinks both functions,
checks both admissions and checks the equality proof in a single graph.
Only the combined pair is needed for this command.
`bin/blood-oath claim examples/frozen/double.oath --json` computes a
candidate Oath hash.

## Count primes

Review `examples/primes/spec.proof` and `million.proof` with the five
Oath manifests. Both definitions count primes from 2 through `n` by
checking all ordered pairs of factors in `2..t` for each candidate `t`.
Trial division and the packed sieve agree on **0..10,000,000**. The byte
sieve has 1,000,001 cells and covers **0..1,000,000**. Its Oath hash
cannot authorize the full-domain substitution.

```sh
p=examples/primes
full=50f2ff71d46ba4babba4d3de760abe4215d2a88dea2b18613197bac6ebc23430
million=78745bfe9442c28e1417a9d7f6e57cd5b08ee91e1b125de6bc498030ec08343b
bin/blood-oath replay "$p/trial.blood" demo.trial proofs/trial.ogp \
  --frozen "$p/trial.oath" --expect-claim "$full"
bin/blood-oath replay "$p/packed.blood" demo.packed proofs/packed.ogp \
  --frozen "$p/packed.oath" --expect-claim "$full"
bin/blood-oath equiv "$p/trial.blood" demo.trial "$p/packed.blood" demo.packed \
  --frozen "$p/trial.oath" --right-frozen "$p/packed.oath" \
  --expect-claim "$full" --replay proofs/trial-packed.ogp
bin/blood-oath replay "$p/sieve.blood" demo.sieve proofs/sieve.ogp \
  --frozen "$p/sieve.oath" --expect-claim "$million"
bin/blood-oath replay "$p/mask.blood" demo.mask proofs/mask.ocv \
  --frozen "$p/mask.oath" --expect-claim "$full" && exit 1
test "$?" -eq 1 || exit 1
bin/blood-oath replay "$p/stride.blood" demo.stride proofs/stride.ocv \
  --frozen "$p/stride.oath" --expect-claim "$million" && exit 1
test "$?" -eq 1 || exit 1
```

The first four commands return `PROVED`. The last two return `REFUTED`
(exit 1). At 9 the wrong mask sets bit 1 and reads bit 4. The count is 5
instead of 4. At 6 the wrong stride skips 6 after marking 4. The count
is 4 instead of 3. In both cases the proof establishes domain membership
and the expected answer; Blood's evaluator reproduces the wrong result.

Rebuild the packed sieve certificate and compare it with the archived files:

```sh
bin/blood-oath prove "$p/packed.blood" demo.packed --frozen "$p/packed.oath" \
  --expect-claim "$full" --proof "$p/packed.proof" --budget 0 \
  --out packed.ogp --emit-bir
for f in packed.ogs packed.ogp packed.bir; do cmp "$f" "proofs/$f" || exit 1; done
```

## Search and compare immutable slices

Review `examples/slices/search.proof` and `examples/slices/prefix.proof`.
The lower and upper searches return insertion positions: the length of
the prefix `< key` or `≤ key` respectively on sorted inputs. Both
terminate and return a position at most `xs.len` even on unsorted inputs,
through length `2³²−1`. The two `equiv` replays check that changing the
midpoint helper preserves the caller's result throughout that whole domain.
Each comparison needs only its combined `.ogs` and `.ogp` pair.

```sh
s=examples/slices
lower=5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a
upper=ccdd741c5fe3bc8eb9502088804d674dee189f2bcc99dec465a17ef1e39d7577
diff=a5df3ecd1c829b67dc0471a4427461602297671c116db162a6e53caca0abc10a
for side in lower upper; do
  if [ "$side" = lower ]; then target=binary_search; pin=$lower
  else target=upper_bound; pin=$upper; fi
  for suffix in '' _alt; do
    name=$side$suffix
    bin/blood-oath replay examples "example.$target$suffix" "proofs/$name.ogp" \
      --frozen "$s/$name.oath" --expect-claim "$pin" --json > "$name.check" || exit 1
    cmp "$name.check" "$name.json" || exit 1
  done
  bin/blood-oath equiv examples "example.$target" examples "example.${target}_alt" \
    --frozen "$s/$side.oath" --right-frozen "$s/${side}_alt.oath" \
    --expect-claim "$pin" --replay "proofs/${side}_swap.ogp" || exit 1
done
bin/blood-oath replay examples example.first_diff proofs/first_diff.ogp \
  --frozen "$s/first_diff.oath" --expect-claim "$diff"
```

`first_diff` returns the first unequal index, or the shorter length
when the two views agree that far. Only the shorter length must fit `u32`.
The following four replays should each print `REFUTED` and exit **1**:

```sh
refute() {
  bin/blood-oath replay examples "example.$1" "proofs/$2.ocv" \
    --frozen "$s/$2.oath" --expect-claim "$3" && return 1
  test "$?" -eq 1
}
refute upper_bound tie "$lower" || exit 1
refute missing_bounds bounds "$lower" || exit 1
refute binary_search_adjacent adjacent "$lower" || exit 1
refute first_diff_bug first_diff_bug "$diff" || exit 1
```

On `[1,1]`, key `1`, the upper search returns `2` where the lower
specification requires `0`. `missing_bounds` reads the empty slice.
`adjacent` rejects `(0,2)` inside the caller. The buggy comparison
returns `2` on `[1,3]` and `[1,2]`, whose first difference is at `1`.
To regenerate a search proof, supply the existing scalar certificate:

```sh
bin/blood-oath prove examples example.binary_search --frozen "$s/lower.oath" \
  --expect-claim "$lower" --proof "$s/lower.proof" --callee-proof proofs/midpoint_u32.ocp \
  --budget 0 --out lower.ogp --emit-bir
for f in lower.ogs lower.ogp lower.bir; do cmp "$f" "proofs/$f" || exit 1; done
```

## Try a short attachment

The verifier supplies the obligations for `attach entry := ...` and
`attach live := ...`. The short `first_diff` attachment reproduces both
packaged files. `--costs` reports fuel, conversion, table sizes and
remaining budgets for the whole graph, each module and each declaration.
It adds `costs.checking` and `costs.elaboration` to JSON reports.

```sh
s=examples/slices
diff=a5df3ecd1c829b67dc0471a4427461602297671c116db162a6e53caca0abc10a
bin/blood-oath prove examples example.first_diff --frozen "$s/first_diff.oath" \
  --expect-claim "$diff" --proof "$s/first_diff_short.proof" --budget 0 \
  --out first_diff.ogp --costs --json > first_diff.costs.json
for f in first_diff.ogs first_diff.ogp; do cmp "$f" "proofs/$f" || exit 1; done
```

The archive also includes a source exercise. Review `tally.proof`:
`count_lt` must count all words strictly below the key, in any order,
through length `2³²−1`. Generate its pair locally:

```sh
count=cc04f940b0e87f9d2578962b0c13e5157ead280836235a5e8912e34d66d271d8
bin/blood-oath prove "$s/count_lt.blood" audit.count_lt --frozen "$s/count_lt.oath" \
  --expect-claim "$count" --proof "$s/count_lt_short.proof" --budget 0 \
  --out count_lt.ogp --costs --json > count_lt.costs.json
bin/blood-oath replay "$s/count_lt.blood" audit.count_lt count_lt.ogp \
  --frozen "$s/count_lt.oath" --expect-claim "$count"
```

The `<=` variant returns 3 instead of 1. Its `attach domain` and
`attach expected` terms prove the pointwise premises. Both commands
below print `REFUTED` and exit 1.

```sh
bin/blood-oath prove "$s/count_lt.blood" audit.count_lt_bug --frozen "$s/count_lt_bug.oath" \
  --expect-claim "$count" --proof "$s/count_lt_bug.proof" --budget 0 \
  --counterexample '[[2,1,2],2]:1' --out count_lt_bug.ocv
bin/blood-oath replay "$s/count_lt.blood" audit.count_lt_bug count_lt_bug.ocv \
  --frozen "$s/count_lt_bug.oath" --expect-claim "$count"
```

## Regenerate the scalar examples

To rebuild the other eight scalar certificates with BIR companions and
compose both comparisons:

```sh
bin/blood-oath prove examples example.midpoint_u32 --out midpoint_u32.ocp --emit-bir
bin/blood-oath prove examples/remaining.blood demo.remaining \
  --proof examples/remaining.proof --budget 0 --out remaining.ocp --emit-bir
bin/blood-oath prove examples/countdown.blood demo.countdown \
  --proof examples/countdown.proof --budget 0 --out countdown.ocp --emit-bir
bin/blood-oath prove examples/recede.blood demo.recede \
  --proof examples/recede.proof --budget 0 --out recede.ocp --emit-bir
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
bin/blood-oath prove examples/frozen/double.blood demo.double \
  --frozen examples/frozen/double.oath --expect-claim "$approved" \
  --proof examples/frozen/double.proof --budget 0 --out double.ogp --emit-bir
bin/blood-oath prove examples/frozen/repeated.blood demo.repeated \
  --frozen examples/frozen/repeated.oath --expect-claim "$approved" \
  --proof examples/frozen/repeated.proof --budget 0 --out repeated.ogp --emit-bir
bin/blood-oath equiv examples/frozen/repeated.blood demo.repeated examples/frozen/double.blood demo.double \
  --frozen examples/frozen/repeated.oath --right-frozen examples/frozen/double.oath \
  --expect-claim "$approved" --left-proof repeated.ogp --right-proof double.ogp \
  --budget 0 --out equiv.ogp
for name in bisect split; do
  bin/blood-oath prove "examples/frozen/$name.blood" "demo.$name" \
    --frozen "examples/frozen/$name.oath" --expect-claim "$approved" \
    --proof "examples/frozen/$name.proof" --budget 0 --out "$name.ogp" --emit-bir
done
bin/blood-oath equiv examples/frozen/bisect.blood demo.bisect examples/frozen/split.blood demo.split \
  --frozen examples/frozen/bisect.oath --right-frozen examples/frozen/split.oath \
  --expect-claim "$approved" --left-proof bisect.ogp --right-proof split.ogp \
  --budget 0 --out bisect-split.ogp
for f in midpoint_u32.ocs midpoint_u32.ocp midpoint_u32.bir \
         remaining.ocs remaining.ocp remaining.bir countdown.ocs countdown.ocp countdown.bir \
         recede.ocs recede.ocp recede.bir bisect.ogs bisect.ogp bisect.bir \
         split.ogs split.ogp split.bir bisect-split.ogs bisect-split.ogp \
         double.ogs double.ogp double.bir repeated.ogs repeated.ogp repeated.bir equiv.ogs equiv.ogp; do
  cmp "$f" "proofs/$f" || exit 1
done
```

## Independent checks

`--emit-bir` writes the exact linked v31 envelope hashed for the JSON
`bir` field beside an `.ocp`, `.ogp` or pinned Oath's `.ocv`. Blood
relinks the source on Replay. The separate Lean project checks the 22
exported BIR files against independently selected specifications, including
five ordered comparisons, both prime errors and four slice refutations. Use the matching
source checkout and its pinned Lean toolchain. From `lean/`:

```sh
lean --run Verify.lean --external /path/to/blood-oath/proofs
```

This runs standalone Checks in compiled Lean and validates BIR. Lean and
`nanoda` check the independent soundness proofs, translator refusals and
small kernel examples.
Add `--full-artifacts` before the proof directory for the slower kernel
reductions of selected artifacts, including the eight scalar execution
proofs, the immutable library and eight literal bitwise controls. The
prime and slice programs receive compiled validation in both modes. File
identity, source lowering, the Blood kernel implementation, correspondence
of the model with Blood and native or WebAssembly code generation remain
separate assumptions.

## Counterexamples and mathematics

To see a counterexample, run the following commands separately. Both
should exit **1** and identify the overflowing addition in `example.naive`.
Exit **2** means the result is inconclusive or the invocation was invalid.

```sh
bin/blood-oath prove examples example.naive --out naive.ocv
bin/blood-oath replay examples example.naive naive.ocv
```

In `math/index.proof`, `lookup_build_index` states that a binary range
lookup on a stable sorted index recovers every matching original record
in input order. `lookup_insertion` uses the other sorting implementation.
For a concrete example see `math/examples.proof`. To inspect checking costs:

```sh
bin/blood-oath proof bench math/index.proof
```

`proofs/SHA256SUMS` covers the 18 mathematical specification (`.ocs`) and
certificate (`.ocp`) pairs, including the arithmetic and iteration libraries.
The three `counter_*` modules prove that specific defective implementations
fail their specifications. `math/rejected/append_length.proof` should
fail checking with exit 1. `proofs/LINKED.sha256` covers six contract
pairs, 17 linked graphs, six `.ocv` files and 22 `.bir` files. The linked certificates
bind this compiler image, store, sources and linked intermediate code.

`proofs/GRAPHS.sha256` covers ten mathematical graph pairs (`.ogs`, `.ogp`):
`unsigned`, `mergesort`, `index`, `examples`, `combined`, `compute`, `transfer`,
`views`, `primes` and `words`. Use `--dag`
for these pairs. The combined example imports both the search and execution
libraries, including two distinct declarations each named `Run`, `Fits`
and `done`. Check it with `bin/blood-oath proof bench math/combined.proof --dag`.
`math/compute.proof` checks the sum of the first million squares by
induction, binary arithmetic and exact division. `math/transfer.proof`
proves that transferring a counter one unit at a time terminates and
returns the same value as returning the input directly.
`math/words.proof` proves bounds for fixed-width operations and shows that
setting a bit leaves every other bit unchanged. Checking against `.proof`
source reconstructs the ordered imports, obligations and definitions.
Standalone Check needs an independently selected `.ogs`
and checks every reachable module once, starting from the fixed signature.

Review the definitions and theorems in the source you intend to rely on.
`proof replay` with source skips theorem bodies. With an independently
chosen `.ocs`, it needs just the executable, that file and the matching
`.ocp`. The checksum list detects changed files; it cannot establish that
the theorems match your intent or that the executable is trustworthy.

For example, `bin/blood-oath proof replay proofs/midpoint.ocs proofs/midpoint.ocp`
checks just the supplied core statements. Use `replay examples ...` above to
also establish their binding to the selected function. Both routes check
the whole module from scratch in `oath.core`. The same distinction applies
to standalone `proof replay proofs/double.ogs proofs/double.ogp --dag` and
Replay under a pinned Oath. The source guarantee relies on faithful compilation and
translation of the linked intermediate code. Native code generation remains
outside the proof.
