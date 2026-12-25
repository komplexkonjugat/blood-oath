# Blood Oath 0.2.3: verification report

Blood Oath 0.2.3 [substitutes consecutive arguments together](../kernel/RULES.md#simultaneous-substitution)
in the Blood kernel, the mathematical elaborator and the certified Lean
checker. For `counter_index`, the most expensive distributed module,
checking consumed **53.8% less Blood fuel** and **52.6% less Lean fuel**
than in 0.2.2. Peak live Blood checker nodes fell from 27,062 to 15,163.
All 21 distributed modules passed both checkers at the existing limits.
See [measurements](BENCHMARKS.md) for timings, allocations and proof sizes.

The target remains Blood **0.0.22** (revision
`0d07ddcf89721ce27cff19f8a346029fc0f28937`) and
[BIR v31](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/bir/bir.blood#L1-L4).
The [compiler patch](../integration/blood-0.0.22.patch), mathematical
library and all 18 mathematical proof pairs are byte-identical to 0.2.2.
**Regenerate linked proofs and caches when upgrading.** All four marked
functions have the same BIR and proof terms. Their [subjects](../oath/link.blood#L3-L18)
also bind the release, compiler image and sealed standard library, all of
which changed.

For both [linked programs](BRIDGE.md) and [mathematical specifications](PROOFS.md),
`oath.core` checks an ordered list of proof terms (OCP) against the
statements and transparent definitions (OCS) chosen or reconstructed
by the consumer. Every check starts at the [fixed signature](../kernel/core/signature.blood),
with no globals and no user axioms.

The [u8](goals/midpoint.txt) and [u32](goals/midpoint_u32.txt) goals
come from the actual linked functions. The same derivation for `w ≥ 2`
proves that the admitted inputs are exactly `lo < hi`, every intermediate
operation on the chosen path is safe and the result is the floor average
in `[lo, hi)`. The u32 theorem covers 2⁶⁴ pairs. The separate
[singleton](goals/singleton.txt) admits just 255 adjacent pairs.
A [bounded scan](goals/first.txt) also has a proof of progress and first-true
position, with the length as the all-false result. See the [derivation,
exact input counts and limits](BRIDGE.md).

## What changed in 0.2.3

Consider a function `choose(A, x, f, p)` where `x : A`, `f : A → A`
and `p : f(x) = x`. Even if the function just returns `x`, the checker
must verify `p`. It now substitutes `A`, `x` and `f` into that last
domain together. Previously each application also traversed the entire
remaining function type. The [elaborator](../proof/elaborate.blood#L97-L109)
uses the same strategy with a separate fuel counter.

During [head reduction](../kernel/core/convert.blood#L131-L158), consecutive
lambdas similarly allow a single pass over the body. Under a caller's
binder, `((λ x. λ y. x) #0) z` must return the caller's `#0`.
The [rewrite](../kernel/core/convert.blood#L6-L60) lifts an argument past
local binders and never substitutes another argument into it. Each lift
costs fuel. A partial application, an intervening computation or the end
of the application forces the pending substitution.

No inferred type, conversion result or pending argument list survives a
check. [Arena rollback](../kernel/core/check.blood#L34-L37) preserves both
the fuel spent and the peak live node count. The calculus, signature,
OCS1/OCP1 encoding and [resource limits](../kernel/RULES.md#ordered-modules)
are unchanged.

## What accepts a proof

| Route | Consumer check |
|---|---|
| Named or marked `prove` | [Link the selected closure](../oath/link.blood), generate candidate evidence, then call [replay](../oath/replay.blood#L107-L132). |
| `replay` or a cache hit, even at `--budget 0` | [Read the evidence](../oath/main.blood#L106-L153) and use that same replay function with the newly linked program. |
| `proof check`, `goals`, `certify`, `export` | [Elaborate the source](../proofcli/main.blood#L94-L146), encode the proposed proof stream and [replay those bytes](../proof/module.blood#L146-L168) before reporting success. |
| `proof replay` | Reconstruct the consumer's `.proof` declarations without the theorem bodies, or decode the supplied `.ocs`. [Decode the OCP and check the module](../kernel/core/certificate.blood#L89-L118). |
| `proof bench` | Check the elaborated module, then encode and replay it in a fresh kernel. |

Linked replay validates the pinned library prefix, rebuilds the goal,
compares **all** OCS bytes, and calls
[`oath.core.check_module`](../kernel/core/module.blood#L87-L110) on
the whole module, including the library. It also checks the concrete
admission witness in Blood's evaluator. Only this path constructs a
positive program verdict. Counterexamples use a separate input-only
format (`OCV1`) and require a [matching evaluator trap](../oath/replay.blood#L76-L105).
For a callee's failed `requires`, Blood [attributes the fault to the
call site](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/eval/interp.blood#L2562-L2570).
Oath checks the kind, function and origin and also reports the failing clause.

The [kernel package](../kernel/package.blood) has no dependencies or
capabilities. The [verifier](../oath/package.blood) has no dependency on
`oath_prover`. The [package regression](../oath/main_tests.blood#L3-L20)
checks the manifests and parses the namespace of every kernel item.
The [optional decision diagram compiler](../prover/README.md) emits core
proof candidates for small Boolean circuits. Diagram search, the old
`OATH1` format and the old single-term `OCT` decoder have no authority.

## Proved relative to Lean

- The [Lean development](../lean/README.md#what-is-proved) fixes all 25
  primitive signatures, noncumulative universes and β/ι/transparent δ.
  It proves confluence, injectivity, typed preservation and consistency:
  no closed inhabitant of `Id Bool True False` exists in the empty
  environment or after any valid sequence of transparent definitions and
  opaque theorems. The semantic argument uses the checked witnesses;
  conversion cannot unfold an opaque theorem.
- [`checkModule_sound`](../lean/Oath/Module.lean#L115-L123) proves that a
  positive answer from the functional Lean checker on decoded tables
  entails an ordered derivation. [Every accepted prefix is consistent](../lean/Oath.lean#L18-L49).
  `checkModule_zero` proves refusal at zero fuel. Refusal in general carries
  no conclusion about the truth of a claim.
- [`action_replace` and `action_up`](../lean/Oath/Rewrite.lean#L52-L76)
  relate list lookup to substitution and lifting under a binder.
  [`Red.betaMany`](../lean/Oath/Weak.lean#L46-L51) and
  [`Ty.appMany`](../lean/Oath/Infer.lean#L16-L21) justify extending a batch
  with the ordinary β and application rules. Lean stores the newest argument
  first. Blood stores arguments in application order and indexes from the end.
- [Lean kernel reduction](../lean/KernelReplay.lean) proves acceptance
  and derivability of the literal tables for `paths`, `flags`, `halves`,
  `unsigned`, `execution`, `bridge`, `midpoint`, `midpoint_u32`, `iteration`
  and `first`. A [composition lemma](../lean/Oath/Segments.lean) accounts
  for the prefix, ordered proofs and exact gas across segments. The
  kernel also checks rejection of a wrong `flags` proof and
  [cases](../lean/Oath/Examples.lean) involving opacity, unused cycles,
  vector indices and an ill-typed unchosen branch.
- The [audit](../lean/Audit.lean) checked 1,254 declarations from the
  imported formalization, including private lemmas. The 43 formal and
  22 artifact reports used only `propext`, `Classical.choice` and
  `Quot.sound` from Lean. The audit fails on other axioms, including
  `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. No Mathlib or
  external Lean packages are required.

## Tested

We tested the code in `543fd6191dddc3b7ed423e716bb4e3ccb8dd4d16`
(tree `ef1a1a4ac330366c9ad7ac88876f578e9a8cbe9a`) on Linux
x86-64 with stock Blood 0.0.22, Clang and LLD 21.1.8 and Lean 4.37.1.
The [Blood driver](../integration/verify.blood) passed
**90/90 VM** and **187/187 native** tests. No tests were cached, omitted,
skipped or refused. Lint reported zero findings. The results here are
from local runs of the [Blood](../.github/workflows/verify.yml) and
[Lean](../.github/workflows/lean.yml) verification commands.

- **Substitution.** The [Blood tests](../kernel/core/spine_tests.blood)
  and [Lean cases](../lean/Checks/Computation.lean) cover arities 1, 2,
  6, 7, 8, 12, 16 and 17, open arguments, repeated lifts, partial and
  extra applications, computation between applications, exact fuel and
  opaque declarations. The [source tests](../proof/elaborate_tests.blood#L171-L211)
  check the dependent `choose` example, including a bad unused `let`,
  and keep global names in diagnostics. An ignored `walk(capacity(16))`
  stays unevaluated; an ill-typed argument in that position still fails.
  A separate generator built 916 OCS/OCP cases directly, varying which
  argument a function returns through arity 40 and which earlier argument
  a later domain uses through arity 32. Both CLIs on both releases accepted
  the 452 positive cases and rejected the other 464 during checking.
- **Compiler compatibility.** The [49-line patch](../integration/blood-0.0.22.patch)
  still changes just `cli_entry` and `oath_marked`. Both stock and patched
  compilers executed all [26 unmodified `pkg/core` native tests](../integration/cli_tests.blood#L194-L218)
  with no cached verdicts. Both rejected a field read from another
  package after its visibility changed from `pub` to `priv`, then
  accepted the same read after restoration.
- **Toolchain selection.** Blood's [minimum checkout pin](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/drive_core/toolchain/dispatch.blood#L27-L31)
  is 0.0.20. [Proof commands](../oath/selection.blood#L77-L92) require any
  explicit pin to match exactly. We populated a cache, then tested package
  and workspace pins of 0.0.19, 0.0.20, 0.0.21 and 0.0.23. Both explicit
  replay and `--budget 0` cache lookup returned `UNKNOWN` in every case.
  [Restoring 0.0.22](../oath/compiler_tests.blood#L212-L243) restored a hit
  for the original subject. A version query alone cannot test the pin:
  Blood can [report its own version](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/drive_core/toolchain/dispatch.blood#L249-L274)
  when the requested installation is unavailable.
- **Linked programs.** We inspected the [four linked graphs](BRIDGE.md#control-flow-and-arithmetic)
  including the unsigned extensions, inferred arithmetic guards,
  contract branches, scan back edge, indexed read, returns and traps.
  All four envelopes survived a byte-for-byte round trip. Truncation,
  trailing bytes and stale version tags failed decoding. Blood accepts
  integer narrowing in runtime contracts. Oath [refuses `IntTrunc`](../oath/bridge_tests.blood#L181-L194)
  in either clause during generation and replay. In a separate set of
  78 contract examples, fresh, explicit and cached checks each proved
  ten supported unsigned cases and returned `UNKNOWN` for 12 unsigned
  truncations and 56 signed cases.
- **Independent checks.** The compiled Lean CLI replayed all 21 pairs
  without a working `PATH`, including `index` and the three linked pairs.
  Its test suite checked exact fuel and one tick less. Both CLIs agreed
  on 1,256 cases, including all 13 false mathematical claims with fresh
  matching digests. The [case mapping](../lean/README.md#test-correspondence)
  covers the 128 seeded conversion pairs, malformed and noncanonical
  frames, opacity, scope, sharing and the exact aggregate proof budget
  and one node more. [nanoda](../lean/README.md#independent-kernel-check)
  checked 65 theorem roots and their dependencies (3,798 declarations)
  and rejected the same export with `Classical.choice` disallowed. The
  original 61 axiom reports match 0.2.2 exactly. The four additions are
  the substitution results above.
  We independently read the ten literal module pairs from the Lean
  export and re-encoded them. All 162,201 bytes matched the archive.
  A build from the Lean subtree alone checked 43 roots and 3,653
  declarations and produced the same `oath-replay` binary. System call
  traces of its 21 standalone replays showed only system and proof-pair
  files, with no child programs or network calls.
  An instrumented copy of the Blood conversion test recorded every
  [`Tape.pick`](https://github.com/anomalyco/blood/blob/v0.0.22/std/tape.blood#L149-L175)
  result. Both VM and native runs matched the
  [Lean tape](../lean/Checks/Conversion.lean#L81-L99):
  seed 27483, 1,833 draws, 65 equal and 63 unequal pairs, SHA-256
  `77647ecc4353f95f68d2d41bc91a711df1204e5da42f35f3021f86f7b9a2263a`.
- **Linked mutations.** The [contract and body tests](../oath/bridge_tests.blood#L120-L179)
  compile twelve programs per width. The native runner can schedule `midpoint`
  and `midpoint_u32` independently, each with a 240-second timeout. The
  [verification driver](../integration/verify.blood#L14-L25) rejects runs
  with [fewer than 187 native tests](../integration/verify_tests.blood#L6-L14).
  The linked tests change preconditions, promises, arithmetic, returned
  registers, operands, branch targets and traps at both widths. They
  recompute subjects and checksums after changing definitions, goals,
  proof order or witnesses. Even a derivable extra declaration fails
  the complete specification comparison.
  A genuine weakening of a promise can take a new proof. A change that
  excludes valid inputs fails the independent midpoint domain requirement.
  [Cache tests](../oath/main_tests.blood) and [independent process
  tests](../integration/cli_tests.blood) exercise both successful replay
  and refusal, including marked batches.
- **Every proof position.** In an additional local check, we replaced
  one theorem body at a time with `Zero`, retained the original OCS and
  recomputed the OCP checksum. Blood and Lean decoded and rejected all
  1,957 substitutions across the 21 distributed modules. This counts shared
  imports once per module. Blood identified the changed theorem each time.
  With the generation libraries removed, explicit source replay and
  `--budget 0` cache hits each rejected all 343 substitutions across the
  four marked functions at the exact altered slot. This includes all 261
  theorem positions in the three distributed linked modules. Restoring
  the original proofs restored successful replay.
- **Subject binding.** We flipped each of the 256 bits encoded by the
  `entry_` and `live_` labels, one at a time for each marked function,
  and repaired both digests. Both raw checkers accepted the 1,024
  variants: the terms still refer to the same declaration slots.
  The marked `--budget 0` cache check rejected every variant because the
  rebuilt OCS differed. In four mixed batches, only the altered function
  returned `UNKNOWN`. Explicit replay and named cache lookup with `--out`
  also refused all 1,024 changes. Failed checks left the cache intact,
  preserved 512 existing output pairs and created none of the other 512.
- **Concrete execution.** [Exhaustive enumeration](../oath/exhaustive_tests.blood)
  compares nine byte implementations and contracts with the evaluator on
  all 65,536 pairs each. Arithmetic tests check every byte pair separately.
  [Guard tests](../oath/guards_tests.blood) include all four inferred
  arithmetic premises. A [false inferred fact](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/eval/scalar.blood#L209-L253)
  gives an evaluator gap. A rejected proof or exhaustion of the
  100,000-step witness budget gives `UNKNOWN`.
  The overflowing addition in `example.naive` gives `REFUTED` at `(2,254)`,
  including on replay of the saved counterexample.
- **Loop.** [Scan tests](../oath/scan_tests.blood) cover all 256 arrays,
  lengths 1–8, wrong bounds and results, nondecreasing continuations, changed
  preheaders, extra state, array writes, ownership drops and changed
  projections. Stopping at seven meets the written bound on all inputs
  but fails `FirstHit`. Search can still find a fault after an earlier
  inconclusive visit. Blood 0.0.22 [checks `IndexMax`](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/eval/interp_place.blood#L177-L192)
  even for reads inside the array. In the [regression](../oath/scan_tests.blood#L248-L277),
  reading element 1 with a claimed maximum of 0 produces an evaluator
  gap. Oath refuses this projection for both proofs and counterexamples.
- **Native code.** The [binary comparison](../integration/native_tests.blood)
  uses the actual example files with the patched compiler and removes
  just the function markers for stock Blood. Both use `--dev` and
  `--release`. Per width and build, the seven boundary values give 49
  pairs, including the high-bit case. Seed `0xC0FFEE` supplies 64 pairs,
  their reversals and 64 adjacent pairs. The 149 admitted runs must print
  the widened floor average. The 92 others must exit 101 with the correct
  function and `requires_violation`. That gives **1,928** invocations plus
  **1,024** for the scan. Separate tests exercise ordinary projects
  and legitimate struct trait metadata.
- **Larger local binary comparison.** For each compiler and profile we
  also ran all 65,536 u8 pairs and 96,996 distinct u32 pairs. The u32 set
  crossed values within two of a power of two and their complements, then
  added 2,048 seeded pairs, adjacent pairs and reversals. The oracle used
  `(lo & hi) + ((lo ^ hi) >> 1)` and independently checked the interval and
  floor inequalities. Each build returned 32,640 u8 and 48,349 u32 results
  and raised 32,896 u8 and 48,647 u32 precondition traps. All **650,128**
  midpoint invocations agreed. All four example binaries matched 0.2.2
  byte for byte. Across the four builds we also ran all 256 scan inputs
  and every byte pair for `singleton` and `naive`. Per build, `singleton`
  returned normally 255 times. `naive` returned normally 16,384 times,
  failed its precondition 32,896 times and overflowed 16,256 times. This
  gives **1,175,440** calls in the supplementary comparison, separate from CI.

## Still trusted

1. **Formal statement and kernel.** The mathematical interpretation of
   the object rules, Lean's logic, the three dependencies above and the
   checking of Lean terms. Cross-checking an export also relies on the
   exporter and independent kernel. Reifying a different file would prove
   a theorem about different tables.
2. **Executable checkers.** The Blood implementation, arena indices and
   rollback, exact limits and accounting, framing, `bind.Pack`, file
   handling, SHA-256, compiled Lean decoder and both toolchains and runtimes.
   No theorem identifies these executable implementations with one another
   or proves completeness. Source mathematics also depends on correct
   import resolution and elaboration of the intended statements.
3. **Program claim.** Blood 0.0.22 lowering and linking, the selected
   closure, contract origins and clause matching, symbolic path and call
   coverage, term generation and the pinned definitions. In particular,
   the bridge must correctly represent unsigned values by guarded naturals,
   implement the two supported wrapping operations and enforce input bounds.
   The counts use the proved domain and a separately implemented cardinality
   calculation. Witness and counterexample checks depend on Blood's evaluator.
4. **Scan frame.** The preheader must build the array from the arguments
   in order and set the cursor to zero. The array must remain immutable
   and live, with no hidden loop-carried state. Each read must guard the
   actual index even for [`.Proved` bounds](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/eval/interp_place.blood#L177-L192).
   The BIR interpretation of ownership and projections and of all back
   edges and exits is trusted.
5. **Machine behavior.** Native lowering, optimization, ABI, linking,
   Clang/LLD, ownership, runtime, operating system and hardware. The
   differential tests cover a finite sample of these behaviors. General
   loops, mutable arrays, signed or bitwise arithmetic and wrapping
   multiplication lie outside the verified fragment.

## Code to review

The six production files under [`kernel/core/`](../kernel/core/) contain
**761 physical lines, 621 lines of code**, up 43/30 from 0.2.2. Changes
are confined to [synthesis](../kernel/core/check.blood), [conversion](../kernel/core/convert.blood)
and [module rollback](../kernel/core/module.blood). The mathematical
frontend grew by 15/14 lines and the certified Lean algorithm, including
its proofs, by 77/54. The signature, term representation, framing and
Lean theory are unchanged.

The **semantic translation is 743/670**, including the scan. This exceeds
the 500–600 physical line target by 143 lines at the upper end. The
four files cover instruction and frame validation, path and call tracking,
domain selection, the generated claims and the loop rule. The term builder,
linking, evidence handling, witness checks and reports are additional
review surfaces for a program verdict.

| Blood sources, excluding tests | Physical | Code |
|---|---:|---:|
| Core checking: `terms`, `signature`, `check`, `convert`, `module` | 643 | 527 |
| Core OCS/OCP framing: `certificate` | 118 | 94 |
| [Symbolic execution](../oath/trace.blood) | 356 | 326 |
| [Consumer policy](../oath/policy.blood) | 77 | 69 |
| [Goal construction](../oath/bridge.blood) | 201 | 179 |
| [Scan frame and step](../oath/scan.blood) | 109 | 96 |
| Term building and serialization: `terms` | 105 | 90 |
| Pinned prefixes, proof I/O and negative framing: `evidence` | 101 | 84 |
| Goal printing: `dump` | 85 | 78 |
| Capture, checkout, linking, contract sites and subjects: `selection`, `compiler`, `link` | 407 | 348 |
| Concrete observation, diagnostics and replay: `observe`, `replay` | 259 | 230 |
| CLI, cache, counting and reports: `main`, `version`, `report` | 431 | 389 |
| Untrusted proof production: `automation`, `scan_proof` | 368 | 341 |
| **All of `oath/`** (includes the four semantic files) | **2,499** | **2,230** |
| Mathematical frontend `proof/` | 1,441 | 1,282 |
| Mathematical CLI `proofcli/` | 284 | 261 |
| Optional producer `prover/` | 471 | 397 |
| Build, verification and benchmarks `integration/` | 732 | 657 |
| Example programs | 51 | 44 |

| Lean sources | Physical | Code |
|---|---:|---:|
| Syntax, theory, consistency and composition, including `Oath.lean` | 1,928 | 1,587 |
| Certified algorithm: `Rewrite`, `Weak`, `Equal`, `Infer`, `Module` | 523 | 420 |
| Byte reader, SHA-256 and executable: `Frame`, `SHA256`, `Main` | 204 | 174 |
| Kernel examples and artifact proofs: `Examples`, `KernelReplay` | 245 | 190 |
| Audits and drivers: `Audit`, `External`, `Verify` | 191 | 167 |
| Differential tests: `Tests` and `Checks/` | 730 | 645 |
| **All Lean** | **3,821** | **3,183** |

The 36 accepted [mathematical sources](../math/) contain **2,478/2,161**
lines, 206 definitions and 296 theorems. The eight-file `bridge` closure
uses 518/447 lines; `iteration` includes that closure and totals 621/538.
The rejected `append_length` fixture adds 13/11. The 34 Blood test files
total 4,763/4,353: kernel 1,047/958, linked verifier 1,706/1,569, mathematical
frontend 411/375, mathematical CLI 57/47, producer 683/607, integration
851/790 and examples 8/7.

**Counting method.** Count every physical line of tracked `.blood`,
`.proof` and `.lean` sources. For the code column, omit blank lines and
full-line comments (`//` in Blood and `.proof`, `--` and block comments
in Lean). Count lines with both code and comments. Separate Blood
`*_tests.blood`, Lean tests and tools as above. Exclude package/workspace
manifests, workflows, the 49-line patch, downloaded toolchains, generated
files and upstream Blood. These source sizes describe different review
tasks. A linked verdict also depends on the external systems listed above.

## Reproduction

Install the [native prerequisites](../README.md#get-started). To reproduce
the recorded build, start in a clean checkout with the same worker counts:

```sh
export BLOOD_JOBS=6 BLOOD_THREADS=6 BLOOD_NO_VERDICT_CACHE=1
blood run integration/verify.blood
```

The first build downloads the tagged Blood source and checks its SHA-256.
To build offline, supply that exact archive at `build/blood-0.0.22.tar.gz`.
The driver builds and unpacks a distribution, exercises all packaged pairs,
runs lint and both suites with verdict caching disabled, regenerates the
linked artifacts and [readable goals](goals/), checks zero-budget cache hits
and records [105 benchmark samples](BENCHMARKS.md). Run concurrent selections
in separate checkouts or with separate Blood databases.

For the same archive checks as CI:

```sh
(
  set -e
  cd build
  sha256sum -c blood-oath-*.tar.gz.sha256
  tar -xzf blood-oath-*.tar.gz blood-oath/proofs
  cd blood-oath
  diff -u ../../integration/proofs.sha256 proofs/SHA256SUMS
  diff -r ../bin/proofs proofs
  sha256sum -c proofs/SHA256SUMS proofs/LINKED.sha256
)
```

With the [pinned Lean toolchain](../lean/lean-toolchain), run the clean
independent build, audits, standalone checks, differential suite and two
kernel checks:

```sh
(cd lean && lean --run Verify.lean --external ../build/blood-oath/proofs ../build/bin/blood-oath)
```

See the [offline guide](OFFLINE.md) for individual replays. The
[mathematical manifest](../integration/proofs.sha256) covers 18 pairs
(761,728 bytes). The linked manifest covers three more pairs (74,014 bytes).
The latter bind the compiler image and standard store. Their digests can
change with the build even when the BIR and proof terms are unchanged.

The two clean builds of the code in `543fd61` used separate homes, empty build databases
and independent Blood installations. They produced the same executable,
sealed store, 42 proof files and compressed archive. Each executable accepted
the other build's three distributed linked pairs and the separately generated
`singleton` pair. All four goal dumps matched.

We also rebuilt the code in the parent `9540759`, which still ran the two widths in
a single test. Splitting that test and raising the minimum to 187 left the
Blood executable and all 134 distribution files byte-identical. All four
proof subjects and the `naive` counterexample subject matched. The Lean
CLI, all 28 `.olean` files, the exported proof records and the verification
results after compilation also matched.

The [archive builder](../integration/build.blood#L178-L187)
uses sorted entries, normalized modes, numeric owner and group zero,
epoch timestamps and `gzip -n` with GNU tar. The [regression](../integration/build_tests.blood#L23-L44)
changes source timestamps, compares archive bytes, checks the gzip header
and extracts the result. Other tar implementations use `-czf`; extraction
also passed with BusyBox tar.

### Worker settings

We repeated the full Blood verification with `BLOOD_JOBS` and
`BLOOD_THREADS` unset. Both the four-CPU and 32-CPU runs passed all
90 VM and 187 native tests. With CPU affinity limited to four CPUs, the
archive matched the six-worker build. With 32 CPUs, the archive had a
[different checksum](BENCHMARKS.md#release-build).

We timed the individual mutation cases on four CPUs in the full native
suite and in a separate run with only those cases selected:

| Selection | u8 `midpoint` | u32 `midpoint_u32` |
|---|---:|---:|
| All 187 native tests | 64.568 s | 63.048 s |
| Both mutation tests | 42.920 s | 42.879 s |

The old combined case in `9540759` took 96.948 seconds on the same CPUs
as the two-test run. It completed locally; the reported 240-second
timeout occurred on a hosted runner. Scheduling and contention vary.
To repeat the two-test run after building, select four available CPUs:

```sh
env -u BLOOD_JOBS -u BLOOD_THREADS BLOOD_NO_VERDICT_CACHE=1 \
  taskset -c 4-7 blood test oath --engine native -k 'contract or body rejects' \
  --timeout 240 --slowest 2 --all-errors --json
```

We [sealed the library](../integration/build.blood#L260-L265) 15 times
with the same executable and fresh output directories. Blood distinguishes
the [compiler job count](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/drive_core/host.blood#L364-L369)
from the runtime pool size. With `BLOOD_THREADS` set to 1, 6 or 29,
changing `BLOOD_JOBS` from 15 to 16 switched between two layouts. Blood's
[query batch size](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/query/wave.blood#L3052-L3058)
also changes at 16 jobs. Both runs with the variables unset and 32 CPUs
available produced the second layout.

Only `intern.pack`, `memo.pack`, `std.front` and `std.proof` under
`bin/std-store-oath/` changed. In the [summary table](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/query/cache/std_proofs.blood#L821-L844),
94,125 offsets changed. All 97,100 populated values matched by slot.
Packaging each layout with the same executable reproduced the corresponding
archive byte for byte.
The K2 manifest, `std_store` [row key](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/drive/std_sysroot/model.blood#L225-L232)
and every proof were identical. Raw and source replay succeeded in both
directions for all four functions. These observations apply to this host
and toolchain.

### Build history and replay

**Use a clean checkout for a release build.** The compiler database in
`.blood/` can change the executable and therefore the subject of a proof.
The [builder](../integration/build.blood#L42-L89) also refuses to overwrite
an older or edited compiler source tree. We checked this with the 0.0.21
sources and with separate edits to each of the six downloaded packages.

We copied the 6,471-file `.blood/` directory from a 0.2.2 development
checkout into an otherwise clean checkout of 0.2.3. We used the same
Blood 0.0.22 binary and source archives, six jobs and six runtime threads.
The [upgrade archive](BENCHMARKS.md#build-identities) differed from the
clean archive. An immediate rebuild reproduced the upgrade archive byte
for byte. The original database was untouched.

Blood exposes both a [compiler identity and an image digest](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/emit/stage_ids.blood#L477-L522).
[Oath uses the image](../oath/compiler.blood#L48-L65) to open the
[sealed store](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/drive/std_sysroot/model.blood#L209-L239).
The two 0.2.3 images have the same [store format vintage](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/drive_core/identity/stage_identity.blood#L124-L139).
Of the [eight stage digests](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/drive_core/identity/stage_record.blood#L95-L104),
only `body` changed. Both the image digest and the standard-library row
key changed. The cause inside the compiler remains open.

We compared three compiler images pairwise: clean 0.2.2, clean 0.2.3
and upgraded 0.2.3. The 36 mathematical proof files, all four
linked BIR envelopes and all four proof bodies matched. Only the two
subject labels in each linked OCS and the corresponding OCS digest and
checksum in its OCP changed. We exchanged evidence in both directions for
both midpoints, `first` and `singleton`:

| Check with the other image's data | Result |
|---|---|
| Raw replay of the supplied OCS/OCP | 24 `REPLAYED` |
| Source replay of the same proof | 24 `UNKNOWN` at statement comparison |
| Both files copied under the local cache key, budget zero | 24 `UNKNOWN` |
| `example.naive` counterexample, explicit and cached | 12 `UNKNOWN` |
| Standard-library directory swapped, `example.first` | 6 `UNKNOWN` |

Restoring each image's own store and evidence restored successful replay.
The raw checker accepts an ordered derivation relative to the supplied
statements. Only source replay connects it to the program being checked.

With the Git history available, compare the measured revision with its
parent `9540759`, which contains the substitution changes on `f58c023a`.
Only the mutation tests, verification driver and driver test changed.
The two reports were updated after measurement. Check all other paths,
including the [packaged offline guide](OFFLINE.md), and compare the
protected inputs with the base:

```sh
git log -1 --format='%H %T'
git diff --name-only 9540759 543fd61
git diff --exit-code 543fd61 HEAD -- . ':!docs/BENCHMARKS.md' ':!docs/PROGRESS.md'
git diff --exit-code f58c023a HEAD -- math integration/proofs.sha256 \
  integration/blood-0.0.22.patch kernel/core/terms.blood \
  kernel/core/signature.blood kernel/core/certificate.blood
```
