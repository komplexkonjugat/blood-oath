# Blood Oath 0.5.0: verification report

Blood Oath 0.5.0 targets [Blood 0.0.23](https://github.com/anomalyco/blood/tree/v0.0.23),
revision `f3fc22cb0beab5bef698feaf274a7d472deb61af`. The wire format remains
[BIR v31](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/bir/bir.blood#L1-L4)
and the verification model is `oath-bir-v4`.

**Regenerate linked certificates, counterexamples and evidence caches on upgrade.**
Linked subjects include the executable image and sealed standard library.
Existing Oath hashes and mathematical proof pins carry over from 0.4.2. See the
[cross-version replay results](#build-history-and-replay).

## What changed since 0.4.2

The [packed sieve](PRIMES.md) and trial division agree on every input
from 0 through 10,000,000. Both must meet the same [Oath](../examples/primes/spec.proof),
a specification pinned outside the programs. It counts primes through
`n`, inclusive, by testing all ordered pairs of factors from 2 through
each candidate. Neither implementation appears in that definition.
All five programs have type `i64 → i64`.

| Linked result | Guarantee or confirmed violation |
|---|---|
| [`trial`](../examples/primes/trial.blood) | `PROVED` through 10,000,000. Stop searching for a divisor when its square exceeds the candidate. |
| [`packed`](../examples/primes/packed.blood) | `PROVED` through 10,000,000. Count 2 separately and store one bit per odd number in `[u8; 625000]`. |
| [`trial-packed`](PRIMES.md#check-the-full-domain-substitution) | `PROVED` with `equiv`: both programs terminate normally and return the same `π(n)` on all 10,000,001 inputs. |
| [`mask`](../examples/primes/mask.blood) | `REFUTED` at 9. Setting bit `m % 8` marks 3 after counting it and misses 9. Expected **4**, observed **5**. |
| [`sieve`](../examples/primes/sieve.blood) | `PROVED` through 1,000,000 under the [restricted Oath](../examples/primes/million.proof). Store one byte per integer in `[u8; 1000001]`. |
| [`stride`](../examples/primes/stride.blood) | `REFUTED` at 6 under the restricted Oath. The wrong stride skips from 4 to 7. Expected **3**, observed **4**. |

Both Oath manifests for the full-domain substitution select 6 as the
admission witness. Replay reconstructs both programs, checks their
individual proofs and a separate equality theorem, and runs both at 6.
The [ordered certificate](BENCHMARKS.md#prime-counting) has 21 modules.
Reversing the arguments or substituting the byte sieve gives `UNKNOWN`.

- **[Fixed-width words](BRIDGE.md#fixed-width-words).** Narrowing keeps
  the low bits. Unsigned `&` and `|` combine corresponding bits. Both
  shifts require counts smaller than the width. Left shift discards
  high bits and right shift fills with zeros. An invalid checked count
  traps. An invalid compiler inference leaves a proof gap.
- **[Word library](../math/words.proof).** A fold on the width proves
  the bit laws for each position. The translator builds the operations
  from the existing machine definitions. All six pinned prefixes keep
  their prior bytes and slot numbers.
- **[Packed writes](PRIMES.md#what-each-bit-means).** Odd `t` maps to
  byte `t / 16` and bit `(t / 2) % 8`. The proof checks the read and
  the store independently, including a store marked `Proved`. It shows
  that a write preserves every other bit, even within the same byte.
  The loop crosses out odd multiples from `p*p` in steps of `2*p`.

All algorithm-specific invariants and measures live in the proof files.
The [Proof Kernel](../kernel/core/), checking limits, [49-line compiler
patch](../integration/blood-0.0.23.patch) and [module checksums](../integration/proofs.sha256)
are unchanged. The [graph checksums](../integration/graphs.sha256)
add one mathematical pair, `words`.

## Verified slice examples

The [binary search walkthrough](SLICES.md) starts with one scalar
certificate and uses it inside two loops over borrowed `[u32]` slices.
The [independent specification](../examples/slices/search.proof) asks
for bounds safety and termination on **every** input of the permitted
length. Only the exact insertion position depends on sortedness.

| Linked result | Guarantee or confirmed violation |
|---|---|
| [`binary_search` and `upper_bound`](../examples/binary_search.blood) | For every `u32` key and length `0..2³²−1`, return normally in `0..xs.len`. On nondecreasing input, count the initial elements `< key` or `≤ key`, respectively. |
| [Two midpoint substitutions](SLICES.md#substitute-a-helper) | Replacing `midpoint_u32` with `midpoint_alt` preserves each caller's result throughout the **whole** safety domain, including unordered inputs. |
| [Three failed searches](SLICES.md#refute-a-slice-implementation) | With key `1` in `[1,1]`, the upper search returns `2` under a lower-bound Oath requiring `0`. A missing length guard traps on `[]`. An adjacent-only helper denies the first call `(0,2)`. |
| [`first_diff`](../examples/first_diff.blood) | Return the first unequal index or the shorter length. Each length fits `u64`; only the shorter must fit `u32`. On `[1,3]` and `[1,2]`, a one-sided comparison misses the mismatch and returns `2` instead of `1`. |
| [`count_lt`](../examples/slices/count_lt.blood) | For any `u32` slice whose length fits `u32`, return the number of elements strictly below the key. The [reference](../examples/slices/tally.proof) counts by filtering, with no sortedness assumption. |

The [paired measurements](BENCHMARKS.md#attachment-size-and-cost) cover
`binary_search`, `first_diff` and the [counting loop](SLICES.md#count-matches-in-arbitrary-order).
Short `entry`/`live` attachments took 35 lines in total, down from 119.
For each pair the statement and certificate files were byte-identical.

The [independent soundness proofs](#formal-rules-proved-sound) cover the
formal rules. Compiled Lean checks each distributed certificate,
counterexample and BIR file. Additional [Lean kernel reductions](#proofs-for-individual-programs)
are available on demand.

## What accepts a proof

Every positive path starts with the [fixed signature](../kernel/core/signature.blood),
no globals and no user axioms. The consumer chooses the statements.
Automated tactics and supplied `.proof` files can propose terms for them.
Even a cache hit with `--budget 0` requires a fresh check.

| Route | What the consumer checks |
|---|---|
| Contract `prove` or `replay` | [Link the selected function](../oath/link.blood), translate its ordered clauses and execution, verify the library prefix, compare the **entire** reconstructed OCS and [check the module](../oath/replay.blood). Confirm a normal return on an admitted input. |
| `--frozen` | Require an independently approved [Oath hash](FROZEN.md#what-identifies-the-result). Reconstruct the specification, entry and admission, check every module including private lemmas, and confirm the admission witness in Blood's evaluator. |
| [Immutable `--frozen`](BRIDGE.md#immutable-library-entries) | Check the representation, safety domain, result bound, exactness condition and reference. The admission witness must meet both predicates. For a direct call, [relink the actual scalar definition](BRIDGE.md#from-a-scalar-proof-to-a-caller-proof) and check the relocated proof with the caller. |
| `equiv` | Bind one Oath to the ordered pair of implementations. [Check both roots and the equality theorem](../oath/equiv.blood) in a single graph, then confirm both admissions. A [slice comparison](../oath/view_equiv.blood) requires the same caller context and equality even where the Oath leaves the exact result open. |
| `proof replay` | Check an [ordered module](../kernel/core/module.blood) or [graph](../kernel/core/graph.blood) against mathematical source or the chosen statement file. Standalone Check establishes a mathematical judgment; the program binding requires source Replay. |

A [contract counterexample](BRIDGE.md#failure-and-trust) (`OCV1`) stores a
subject-bound input. A [scalar Oath counterexample](FROZEN.md#refute-a-wrong-result)
(`OCV2`) also proves domain membership and, for a wrong return, the expected
answer. [OCV3](../kernel/RULES.md#structured-counterexamples) preserves
typed arguments, including the lengths and order of multiple views.
A wrong value requires the exactness condition; a trap requires only the
safety domain. Blood's evaluator must reproduce the violation. An invalid proof,
a false inferred premise or an exhausted diagnostic budget leaves the
verdict `UNKNOWN`.

<a id="proved-in-lean"></a>

## Formal rules proved sound

Lean 4 checks the following independent soundness proofs. The external
checker `nanoda` rechecks the exported theorems and their dependencies.

- **Calculus and checkers.** The [formalization](../lean/README.md#what-is-proved)
  proves confluence, typed preservation, consistency after valid transparent
  and opaque extensions, and sound acceptance for `checkModule` and
  `checkGraph`. [Relocation](../lean/README.md#checked-imports-and-relocation)
  allows different modules to number shared dependencies in different orders.
- **BIR execution.** Given a checked proof, a successful independent
  binding to serialized BIR and the required specification interpretation,
  [adequacy](../lean/README.md#scalar-bir-adequacy) derives a finite
  execution with the promised result in the corresponding machine.
  The proofs cover [composed loops](../lean/README.md#structured-loops-and-substitution)
  and direct recursion, including substitutions. [Immutable execution](../lean/README.md#immutable-views-and-calls)
  covers reads, checked and inferred bounds, truncation, call and return,
  and denial at a call site. A bad `IndexMax` is a proof gap even if the
  same subscript is also out of range.
- **[Owned memory and prime counting](../lean/README.md#owned-arrays-and-prime-counting).**
  The machine has concrete repeat, load and store steps. Pointwise
  denotation gives both write laws without requiring equality of functions.
  The simulation covers checked and inferred bounds, variable remainder
  and transfer of the updated array across nested and sequential loops.
  The [prime interpretation](../lean/Checks/PrimeSpec.lean) connects the
  two factor folds to a bounded existential and proves the count recurrence.
- **[Word semantics](../lean/Oath/BIR/Words.lean).** The width-recursive
  fold agrees with the natural-number bit operations on represented
  operands. The symbolic run guards each shift count. The concrete
  machine distinguishes a checked shift trap, a failed inference and
  an exit from the nonnegative `i64` profile.
- **Substitution and counterexamples.** [Slice substitution](../lean/Oath/BIR/SliceEquiv.lean)
  requires both validated callers and a checked equality over all safe
  inputs. A validated [scalar](../lean/Oath/BIR/Counter.lean) or
  [slice](../lean/Oath/BIR/SliceCounter.lean) pointwise proof with
  a disagreeing machine execution excludes **any** positive graph
  passing both standalone Check and validation for those bytes and that Oath.
- **Translation faults.** [Twenty-two refusal theorems](../lean/Refusal.lean)
  quantify over candidate proofs. Twenty-one use an in-domain disagreement.
  One detects an omitted guard even though the overflow is outside
  the approved domain. Each of the [eight word cases](../lean/Checks/WordCases.lean)
  covers every byte string decoding to the specified program. The proof
  checks the real and altered computations and excludes every graph
  matching the altered entry.

The routine `nanoda` export includes these general results and bounded
examples. Checking that a **particular** proof and BIR file meet the
premises is a separate step. The routine workflow uses compiled Lean
for that step, including [independent meanings for search](../lean/Checks/Search.lean)
and [first difference](../lean/Checks/Difference.lean).

<a id="per-artifact-certification"></a>

### Proofs for individual programs

With `--full-artifacts --external`, Lean and `nanoda` additionally check
[kernel reductions](../lean/README.md#real-proofs-by-lean-kernel-reduction)
for 13 standalone modules, the `unsigned` graph, six scalar linked graphs
and the three segments of the immutable library. This includes concrete
execution proofs for `midpoint_u32`, `remaining`, `countdown`, `recede`,
`double`, `repeated`, `bisect` and `split`, the `equiv` and `bisect-split`
comparisons and six scalar fault controls. [WordReplay](../lean/WordReplay.lean)
also closes the eight word refusals on literal program bytes. The faulty
word graphs receive compiled checks. The `u8` midpoint and first-true scan have
checked derivations without independent BIR execution theorems.

The prime and slice programs, their comparisons and the OCV2 and OCV3
points receive compiled validation in both modes. The [resource measurements](BENCHMARKS.md#kernel-replay)
give the scope and limits of the optional reductions.

## Tested

These are **local** clean-checkout results on Linux x86-64 with Blood
0.0.23, Clang and LLD 21.1.8, and Lean 4.37.1. See [measurements](BENCHMARKS.md)
for source and artifact identities, timings and resource limits.

- **Blood.** The [verification driver](../integration/verify.blood) reported
  zero lint findings, **111/111 VM** and **318/318 native** tests. No cached,
  skipped, refused or omitted tests. All 56 proof benchmark samples and 56
  replay samples passed the work and size checks.
- **Standalone Check.** The [independent Lean reference checker](../lean/Verify.lean)
  accepted all 24 standalone modules and 27 graphs, refused each at zero
  fuel and rejected requests above the public limits. Both CLIs agreed
  on **1,877 pairs**, including 13 false mathematical propositions with
  fresh checksums. The [machine tests](../lean/Checks/Scalar.lean)
  checked all 65,536 inputs to `remaining` and all 256 inputs each to
  [`countdown`](../lean/Checks/Loops.lean) and [`recede`](../lean/Checks/Calls.lean).
- **BIR and controls.** Compiled Lean validated all 22 BIR files under
  the selected specifications, including six refutations. There are 21
  distinct envelopes: `tie.bir` uses the real `upper.bir` with the lower
  Oath. Each of five ordered substitutions uses two files. All
  [22 translator controls](BRIDGE.md#translator-faults) required standalone
  acceptance, a match to the intended faulty computation, independent
  validation failure and an observed disagreement. The [offline run](OFFLINE.md#independent-checks)
  without a Blood executable checked 1,851 pairs and the same 22 BIR files.
- **Words.** The [compiled tests](../lean/Checks/Words.lean) compared
  all 65,536 byte pairs for each of AND, OR and both modes of each shift,
  sampled wider words and rejected invalid type and opcode combinations.
  Linked tests proved a [shift and mask loop](../lean/Checks/words/turn.blood)
  on the singleton domain `{1}`, proved [low-bit preservation](../lean/Checks/words/flag.blood)
  on all nonnegative `i64` inputs, and reproduced a checked shift trap
  at 8. The inferred variant cannot support that trap counterexample.
- **Kernel checks.** Lean audited 7,820 declarations in the imported Oath
  modules and `Checks.PrimeSpec`. Nine nonzero checker reductions had a
  total allowance of 4,608 ticks. The [refusal suite](../lean/Refusal.lean)
  reserves 478 of 512 machine steps and 7,720 of 8,192 literal bytes.
  With only `Quot.sound`, `propext` and `Classical.choice` allowed,
  [the external checker](../lean/README.md#independent-kernel-check)
  `nanoda` checked **250 theorem roots / 7,809 declarations** by default
  and **337 theorem roots / 9,025 declarations** with `--full-artifacts`.
  Both runs required refusal without `Classical.choice`. All 20 metered
  units in the [full run](BENCHMARKS.md#kernel-replay) stayed below
  3.5 GiB peak RSS each.
- **Prime counters.** [Native tests](../integration/prime_tests.blood)
  exercised fresh proofs, Replay without attachments and `--budget 0` cache
  hits. Sixteen source edits included separate changes to the packed
  read and write indices, the stride, the mask and the shift direction.
  The original certificates failed on each changed program. The tests
  also refused altered references, wrong domains, reversed substitution
  and false expected counts. Stock runs gave `π(1,000,000) = 78,498`
  for all three algorithms and `π(10,000,000) = 664,579` for trial
  division and the packed sieve. [Compiled Lean](../lean/Checks/PrimeTests.lean)
  checked 16 machine inputs per solver, both domains, the substitution
  and both mismatches. It also checked the symbolic runs through 49
  on the sampled inputs, plus 100 for trial division and the byte sieve.
  The [graph suite](../lean/Checks/Graph.lean) replaced 41 selected
  prime proofs and eight word proofs with `Zero` and repaired the checksums.
  Both checkers rejected every replacement at the affected declaration.
- **Attachment checking.** [Contract](../integration/attachment_tests.blood),
  [scalar Oath](../integration/frozen_tests.blood) and [slice](../integration/slice_tests.blood)
  proofs produced identical files with explicit and short forms.
  In a separate check, we used shorthand for three contract proofs, four
  scalar Oath proofs, five slice proofs and four slice refutations.
  All 16 results and their four comparisons reproduced the packaged
  evidence byte for byte.
  Missing, duplicate or out-of-order roles, invalid references, false
  pointwise answers and an absent substitution theorem were refused.
  [Conversion failures](../proof/diagnostic_tests.blood) retain their local
  context. The [cost tests](../proof/cost_tests.blood) check a permuted
  import closure; the [boundary cases](../integration/graph_budget_tests.blood)
  exercise 2,000,000 ticks per module, 16,000,000 per graph, 32,768 and
  262,144 table nodes and a shared 65,536-node arena.
- **Counting loop.** The [authoring tests](../integration/authoring_tests.blood)
  compare both forms, cold Replay and zero-budget cache hits. Separate
  checks refused a changed implementation, specification or admission witness
  and identified a type error in an imported helper. In the [earlier stock
  Blood tests](https://github.com/komplexkonjugat/blood-oath/blob/v0.4.2/docs/PROGRESS.md#tested), VM and native
  runs compared both loops against counts computed by subtraction on
  1,364 cases each: all lengths 0–4 over `{0, 1, 2, 2³²−1}` and all four
  keys. Standalone Lean checked the mathematical graph. This source
  exercise has no independent Lean BIR validation and adds no files to
  the 130-file proof corpus.
- **Read-only inputs.** [Blood tests](../integration/slice_tests.blood)
  checked new, cold and zero-budget cached proofs and refutations for all
  eleven slice cases. In the earlier stock checks the compiler passed four tests each in VM and
  native modes after removing the `@oath` markers from the midpoint file.
  Removing the markers preserved the linked search BIR and invalidated
  the old scalar certificate. [Lean tests](../lean/Checks/SearchTests.lean)
  checked the exact scalar tables after relocation, 70 inputs per search
  variant, ordered comparisons, unsorted inputs and refusals. The
  [two-slice tests](../lean/Checks/DifferenceTests.lean) compared 121
  input pairs against the structural reference, checking success at the
  exact visit count and exhaustion one visit earlier.
- **Mathematical sources.** In a separate offline check we used each of
  the 54 top-level [library files](../math/) as a graph root, including
  the [word library](../math/words.proof). All 54 graphs passed
  Blood checks from source and bytes and the compiled Lean checker.
  The ten shipped mathematical graphs matched byte for byte. Across
  all 51 distributed pairs, `--costs` reproduced the checking totals;
  declaration fuel and node counts summed to the corresponding module totals.
  The [incorrect vector length](../math/rejected/append_length.proof) failed
  type checking as expected.
- **Compatibility.** The [CLI tests](../integration/cli_tests.blood)
  change a direct dependency, remove it, make it test-only and restore it
  in the same workspace. Both drivers accept the ordinary dot call only
  with the visible implementation. A separate transitive dependency also
  failed to make the method visible in the [0.3.3 compatibility checks](https://github.com/komplexkonjugat/blood-oath/blob/v0.3.3/docs/PROGRESS.md#tested).
  [Ingestion](../oath/compiler_tests.blood)
  accepts a marked declaration from external package `lib` under `lib` or
  `lib.child` and refuses `lib_extra` and `app`.
- **Contracts and execution.** [Nine midpoint variants](../oath/exhaustive_tests.blood)
  cover all 65,536 byte pairs each in the evaluator. Across both compilers
  and the development and release profiles, the [native tests](../integration/native_tests.blood)
  ran 1,928 midpoint cases and 1,024 scan cases. The stock
  versions omit only the `@oath` function markers. The overflow at `(2,254)`
  in `example.naive` replays at `midpoint.blood:16:5`, expression `(lo + hi)`.
- **Mutations.** Tests change [linked clauses and instructions](../oath/bridge_tests.blood),
  [loop state](../oath/loop_replay_tests.blood), [array ownership and bounds](../oath/bytes_tests.blood),
  [recursive results](../oath/recursion_replay_tests.blood),
  [approved definitions](../oath/claim_tests.blood), [ordered comparisons](../integration/equiv_tests.blood)
  and [imported proofs](../lean/Checks/Graph.lean). Fresh checksums alone
  cannot make a changed obligation match. The [scan tests](../oath/scan_tests.blood)
  also exercise invalid inferred bounds and disallowed writes. The
  [immutable cases](../oath/view_replay_tests.blood) and [OCV3 tests](../oath/view_counter_tests.blood)
  alter calls, bounds, representation, admission witnesses, proof dependencies
  and pointwise proofs.
- **Conversion.** The [Blood generator](../kernel/core/conversion_tests.blood)
  and [Lean tape](../lean/Checks/Conversion.lean) cover 1,833 draws
  at seed 27483, 65 equal and 63 unequal pairs.

## Still trusted

1. **The intended statement.** Review the source contract or the approved
   definitions and their interpretation. Hashes identify data. They cannot
   show that a specification expresses what its user intended.
2. **The Blood verifier.** The seven production files in [`kernel/core/`](../kernel/core/)
   contain 704 lines of code, excluding blanks and full-line comments. The
   [package](../kernel/package.blood) has no dependencies or capabilities.
   A linked verdict also relies on the frontend, evidence decoding, source
   lowering and linking, clause matching, BIR translation and Blood's
   evaluator. The formalized checkers and the Blood implementation have
   differential tests; their equivalence is unproved.
3. **Independent checks.** The independent decoder and validation proofs
   bypass the Blood translator for the BIR judgments they cover. They
   rely on the formal v31 semantics, identification of the inputs and the
   checking kernels. Compiled artifact checks additionally rely on the
   compiled Lean programs. Reification and export remain separate assumptions.
4. **Executables.** LLVM and WebAssembly code generation, runtime resource
   limits and hardware behavior lie outside these proofs. Termination in
   the model gives no guarantee that a native stack will suffice. See
   [trust boundaries](../DESIGN.md#trust-boundaries).

## Reproduction

Install the [native prerequisites](../README.md#get-started). Start from
a clean checkout. For a build without a download, put the pinned source
archive at `build/blood-0.0.23.tar.gz`. The [bootstrap](../integration/build.blood)
checks the SHA-256 before extraction and refuses to replace an edited or
incomplete upstream source tree.

```sh
export BLOOD_JOBS=6 BLOOD_THREADS=6 BLOOD_NO_VERDICT_CACHE=1
unset BLOOD_DB BLOOD_STD_STORE
export BLOOD_CACHE_DIR="$(mktemp -d /var/tmp/blood-cache.XXXXXXXX)"
blood run integration/verify.blood
```

Use the [same archive checks as CI](../.github/workflows/verify.yml):

```sh
(
  set -eu
  cd build
  archive=blood-oath-0.5.0-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz
  sha256sum -c "$archive.sha256"
  tar -xzf "$archive" blood-oath/proofs
  cd blood-oath
  diff -u ../../integration/proofs.sha256 proofs/SHA256SUMS
  diff -u ../../integration/graphs.sha256 proofs/GRAPHS.sha256
  diff -r ../bin/proofs proofs
  sha256sum -c proofs/SHA256SUMS proofs/LINKED.sha256 proofs/GRAPHS.sha256
)
```

With the [pinned Lean toolchain](../lean/lean-toolchain) and GNU `time`,
run the clean build, axiom audit, differential tests, compiled BIR checks,
small kernel examples and external check as in the [independent workflow](../.github/workflows/lean.yml):

```sh
(cd lean && lean --run Verify.lean --external ../build/blood-oath/proofs ../build/bin/blood-oath)
```

For the [individual program proofs](#proofs-for-individual-programs), add
`--full-artifacts` after `--external` or select `full_artifacts` on a
manual run of the workflow. The [offline guide](OFFLINE.md) covers
individual proofs, all five comparisons and the six refutations.
The three checksum lists cover 130 files without overlap:

| Checksum list under `proofs/` | Contents | Files | Bytes |
|---|---|---:|---:|
| [SHA256SUMS](../integration/proofs.sha256) | 18 mathematical OCS/OCP pairs | 36 | 761,728 |
| [GRAPHS.sha256](../integration/graphs.sha256) | 10 mathematical OGS/OGP pairs | 20 | 688,345 |
| `LINKED.sha256` | 6 contract pairs, 12 Oath pairs, 5 ordered comparisons, 2 OCV2 and 4 OCV3 records, 22 BIR files | 74 | 2,509,156 |

### Build history and Replay

Blood 0.0.23 raised the [minimum checkout pin](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/drive_core/toolchain/dispatch.blood#L33-L38)
to 0.0.23. When given a package or workspace, proof commands
[check its explicit pin](../oath/selection.blood#L90-L105) before proof reuse.
Changing it to 0.0.22 after populating the evidence cache gives `UNKNOWN`.
We also tested `equiv` between a package and a workspace. Changing either
pin blocked both explicit and cached Replay. Restoring 0.0.23 restored
the hit. A standalone `.blood` file gets its own temporary package.

There are three separate kinds of stored state:

- **Blood workspace database.** Blood puts a [workspace slot](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/drive_core/paths.blood#L1221-L1233)
  under `<cache>/v1/ws/<key>/f36/`. Removing `.blood/` no longer clears
  this state. For a fresh build, unset `BLOOD_DB` and point `BLOOD_CACHE_DIR`
  at a new directory outside the checkout. Use an [absolute path](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/host/cache_paths.blood#L112-L123)
  without `.` or `..` segments. On Linux, [use a directory you own](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/drive_core/paths.blood#L170-L182)
  with no group or other write permissions. Both drivers accept an explicit
  external `BLOOD_DB` and reject in-checkout stores.
  The executable's small [identity cache](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/emit/stage_ids.blood#L436-L463)
  can appear under `v1/bin-id` before the workspace check refuses a path.
- **Sealed standard library.** Keep `bin/blood-oath` and `bin/std-store-oath`
  together. [Opening the store](../oath/compiler.blood#L59-L74) requires
  the matching executable image. A valid store from the stock compiler
  yields `UNKNOWN` on source Replay.
- **Evidence cache.** Blood Oath stores certificates and counterexamples
  under `--cache`. Changing the Blood workspace cache and database paths
  leaves a valid entry usable. On a hit, the verifier reconstructs the
  obligations and checks all supplied proof terms. For a counterexample
  it also reproduces the violation in `blood.eval`.

We exchanged **all 26 shared linked results** between the local 0.4.2 and
0.5.0 builds: six contract pairs, 15 graph pairs, one OCV2 and four OCV3
records. All 20 shared BIR files, 18 mathematical module pairs and nine mathematical graph pairs
were byte-identical across builds. In the linked proofs we compared the
ordered imports, statement terms, definitions and proof terms, including
the five enclosed pointwise graphs. All matched. Subject labels and the
digests that depend on them changed.

Each verifier used its own source, Oath inputs and sealed store. Standalone
Check accepted the mathematics from both builds in Blood and Lean.
Source Replay refused each of the 26 foreign results explicitly and again
under the local cache keys with `--budget 0`. Restoring the local files
restored all 26 hits, including the five refutations. Each verifier also
rejected the other's `naive` counterexample and standard library.

We repeated the exchange with two [scalar Oath counterexamples](FROZEN.md#refute-a-wrong-result)
at input 5: a return of 6 instead of 10, and a failed `requires x < 5`.
Both Blood Oath versions and Lean accepted the enclosed mathematical graphs.
Each linked verifier refused the other build's records on explicit and
cached Replay, then reproduced both violations with its own records.
