# Blood Oath 0.2.1: verification report

Blood Oath 0.2.1 targets Blood **0.0.21** (revision
`37743b769c9addf5c6ed0357caede6d6e8979992`) and
[BIR v31](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/bir/bir.blood#L1-L4).
All 12 files under `kernel/core/`, the mathematical library and the 18
mathematical proof pairs are byte-identical to 0.2.0 (`8b492c2`).
**Regenerate linked proofs and caches when upgrading.** The compiler
image, sealed standard library and linked BIR all enter the subject.

The [linked verifier](BRIDGE.md) and the [mathematical proof
language](PROOFS.md) use one positive judgment. A proof carries
an ordered list of terms (OCP). The consumer chooses or reconstructs
the statements and transparent definitions (OCS). Every check starts
at the [fixed signature](../kernel/core/signature.blood), with no globals
and no user axioms.

The [u8](goals/midpoint.txt) and [u32](goals/midpoint_u32.txt) goals
come from the actual linked functions. The same derivation for `w ≥ 2`
proves that the admitted inputs are exactly `lo < hi`, every intermediate
operation on the chosen path is safe and the result is the floor average
in `[lo, hi)`. The u32 theorem covers 2⁶⁴ pairs. The separate
[singleton](goals/singleton.txt) admits just 255 adjacent pairs.
A [bounded scan](goals/first.txt) also has a proof of progress and first-true
position, with the length as the all-false result. See the [derivation,
exact input counts and limits](BRIDGE.md) and [measured costs](BENCHMARKS.md).

## What accepts a proof

| Route | Consumer check |
|---|---|
| Named or marked `prove` | [Link the selected closure](../oath/link.blood), generate candidate evidence, then call [replay](../oath/replay.blood#L107-L132). |
| `replay` or a cache hit, even at `--budget 0` | [Read the evidence](../oath/main.blood#L97-L144) and use that same replay function with the newly linked program. |
| `proof check`, `goals`, `certify`, `export` | [Elaborate the source](../proofcli/main.blood#L94-L146), encode the proposed proof stream and [replay those bytes](../proof/module.blood#L96-L118) before reporting success. |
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
call site](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/eval/interp.blood#L2562-L2570).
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
  entails an ordered derivation. Every accepted prefix is consistent.
  `checkModule_zero` proves refusal at zero fuel. Refusal in general carries
  no conclusion about the truth of a claim.
- [Lean kernel reduction](../lean/KernelReplay.lean) proves acceptance
  and derivability of the literal tables for `paths`, `flags`, `halves`,
  `unsigned`, `execution`, `bridge`, `midpoint`, `midpoint_u32`, `iteration`
  and `first`. A [composition lemma](../lean/Oath/Segments.lean) accounts
  for the prefix, ordered proofs and exact gas across segments. The
  kernel also checks rejection of a wrong `flags` proof and
  [cases](../lean/Oath/Examples.lean) involving opacity, unused cycles,
  vector indices and an ill-typed unchosen branch.
- The [audit](../lean/Audit.lean) checked 1,187 declarations from the
  imported formalization, including private lemmas. The 39 formal and
  22 artifact reports used only `propext`, `Classical.choice` and
  `Quot.sound` from Lean. The audit fails on other axioms, including
  `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. No Mathlib or
  external Lean packages are required.

## Tested

We ran the 0.2.1 verification commands in two clean checkouts of
`a6be2e59ea3a7d39f1bc8d3735b211ab024a230c`
(tree `bad4ed1e2437b1dd28aec419c75b6a5f26d39ded`). We used Linux
x86-64, stock Blood 0.0.21, Clang and LLD 21.1.8 and Lean 4.37.1.
The [Blood driver](../integration/verify.blood) passed
**83/83 VM** and **178/178 native** tests. No tests were cached, omitted,
skipped or refused. Lint reported zero findings. These are local results.
Hosted runs of the [Blood job](../.github/workflows/verify.yml) and
separate [Lean job](../.github/workflows/lean.yml) remain unverified
for this branch.

- **Compiler compatibility.** The [49-line patch](../integration/blood-0.0.21.patch)
  still changes just `cli_entry` and `oath_marked`. Both stock and patched
  compilers executed all [26 unmodified `pkg/core` native tests](../integration/cli_tests.blood#L194-L218)
  with no cached verdicts. Blood's [minimum checkout pin](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/drive_core/toolchain/dispatch.blood#L27-L31)
  is 0.0.20. [Proof commands](../oath/selection.blood#L77-L92) require any
  explicit pin to match exactly. With a populated proof cache, both package
  and workspace tests gave `UNKNOWN` for 0.0.20 and 0.0.19. Restoring
  0.0.21 restored successful cache replay. A version query alone cannot
  test the pin: Blood can [report its own version](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/drive_core/toolchain/dispatch.blood#L249-L274)
  when the requested installation is unavailable.
- **Linked programs.** We inspected the [four linked graphs](BRIDGE.md#control-flow-and-arithmetic)
  including the unsigned extensions, inferred arithmetic guards,
  contract branches, scan back edge, indexed read, returns and traps.
  All four envelopes survived a byte-for-byte round trip. Truncation,
  trailing bytes and stale version tags failed decoding. Blood accepts
  integer narrowing in runtime contracts. Oath [refuses `IntTrunc`](../oath/bridge_tests.blood#L171-L184)
  in either clause during generation and replay.
- **Independent checks.** The compiled Lean CLI replayed all 21 pairs
  without a working `PATH`, including `index` and the three linked pairs.
  Its test suite checked exact fuel and one tick less. Both CLIs agreed
  on 1,218 cases, including all 13 false mathematical claims with fresh
  matching digests. The [case mapping](../lean/README.md#test-correspondence)
  covers the 128 seeded conversion pairs, malformed and noncanonical
  frames, opacity, scope, sharing and the exact aggregate proof budget
  and one node more. [nanoda](../lean/README.md#independent-kernel-check)
  checked 61 theorem roots and their dependencies (3,764 declarations)
  and rejected the same export with `Classical.choice` disallowed.
  We independently read the ten literal module pairs from the Lean
  export and re-encoded them. All 162,201 bytes matched the archive.
  A build from the Lean subtree alone produced the same `oath-replay`
  binary. System call traces of its 21 standalone replays showed only
  system and proof-pair files, with no child programs or network calls.
  An instrumented copy of the Blood conversion test recorded every
  [`Tape.pick`](https://github.com/anomalyco/blood/blob/v0.0.21/std/tape.blood#L149-L175)
  result. Both VM and native runs matched the
  [Lean tape](../lean/Checks/Conversion.lean#L81-L99):
  seed 27483, 1,833 draws, 65 equal and 63 unequal pairs, SHA-256
  `77647ecc4353f95f68d2d41bc91a711df1204e5da42f35f3021f86f7b9a2263a`.
- **Linked mutations.** [Tests at both widths](../oath/bridge_tests.blood)
  change preconditions, promises, arithmetic, returned registers, operands,
  branch targets and traps. They also recompute subjects and checksums
  after changing definitions, goals, proof order or witnesses. Even a
  derivable extra declaration fails the complete specification comparison.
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
  returned `UNKNOWN`.
- **Concrete execution.** [Exhaustive enumeration](../oath/exhaustive_tests.blood)
  compares nine byte implementations and contracts with the evaluator on
  all 65,536 pairs each. Arithmetic tests check every byte pair separately.
  [Guard tests](../oath/guards_tests.blood) include all four inferred
  arithmetic premises. A [false inferred fact](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/eval/scalar.blood#L207-L251)
  gives an evaluator gap. A rejected proof or exhaustion of the
  100,000-step witness budget gives `UNKNOWN`.
  The overflowing addition in `example.naive` gives `REFUTED` at `(2,254)`,
  including on replay of the saved counterexample.
- **Loop.** [Scan tests](../oath/scan_tests.blood) cover all 256 arrays,
  lengths 1–8, wrong bounds and results, nondecreasing continuations, changed
  preheaders, extra state, array writes, ownership drops and changed
  projections. Stopping at seven meets the written bound on all inputs
  but fails `FirstHit`. Search can still find a fault after an earlier
  inconclusive visit.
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
  invocations agreed. This supplementary run is separate from CI.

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
3. **Program claim.** Blood 0.0.21 lowering and linking, the selected
   closure, contract origins and clause matching, symbolic path and call
   coverage, term generation and the pinned definitions. In particular,
   the bridge must correctly represent unsigned values by guarded naturals,
   implement the two supported wrapping operations and enforce input bounds.
   The counts use the proved domain and a separately implemented cardinality
   calculation. Witness and counterexample checks depend on Blood's evaluator.
4. **Scan frame.** The preheader must build the array from the arguments
   in order and set the cursor to zero. The array must remain immutable
   and live, with no hidden loop-carried state. Each read must guard the
   actual index even for [`.Proved` bounds](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/eval/interp_place.blood#L173-L190).
   The BIR interpretation of ownership and projections and of all back
   edges and exits is trusted.
5. **Machine behavior.** Native lowering, optimization, ABI, linking,
   Clang/LLD, ownership, runtime, operating system and hardware. The
   differential tests cover a finite sample of these behaviors. General
   loops, mutable arrays, signed or bitwise arithmetic and wrapping
   multiplication lie outside the verified fragment.

## Code to review

The six production files under [`kernel/core/`](../kernel/core/) contain
**718 physical lines, 591 lines of code**. The [signature](../kernel/core/signature.blood),
[conversion rules](../kernel/core/convert.blood) and the other four
production files are unchanged since `8b492c2`. Single-term checking shares
`Kernel.declare` with ordered checking. The OCP decoder exposes untrusted
tables for reconstruction. The [limits](../kernel/RULES.md#ordered-modules)
are unchanged.

The **semantic translation is 743/670**, including the scan. This exceeds
the 500–600 physical line target by 143 lines at the upper end. The
four files cover instruction and frame validation, path and call tracking,
domain selection, the generated claims and the loop rule. The term builder,
linking, evidence handling, witness checks and reports are additional
review surfaces for a program verdict.

| Blood sources, excluding tests | Physical | Code |
|---|---:|---:|
| Core checking: `terms`, `signature`, `check`, `convert`, `module` | 600 | 497 |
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
| Mathematical frontend `proof/` | 1,426 | 1,268 |
| Mathematical CLI `proofcli/` | 284 | 261 |
| Optional producer `prover/` | 471 | 397 |
| Build, verification and benchmarks `integration/` | 732 | 657 |
| Example programs | 51 | 44 |

| Lean sources | Physical | Code |
|---|---:|---:|
| Syntax, theory, consistency and composition, including `Oath.lean` | 1,928 | 1,587 |
| Certified algorithm: `Rewrite`, `Weak`, `Equal`, `Infer`, `Module` | 446 | 366 |
| Byte reader, SHA-256 and executable: `Frame`, `SHA256`, `Main` | 204 | 174 |
| Kernel examples and artifact proofs: `Examples`, `KernelReplay` | 245 | 190 |
| Audits and drivers: `Audit`, `External`, `Verify` | 184 | 160 |
| Differential tests: `Tests` and `Checks/` | 646 | 575 |
| **All Lean** | **3,653** | **3,052** |

The 36 accepted [mathematical sources](../math/) contain **2,478/2,161**
lines, 206 definitions and 296 theorems. The eight-file `bridge` closure
uses 518/447 lines; `iteration` includes that closure and totals 621/538.
The rejected `append_length` fixture adds 13/11. The 33 Blood test files
total 4,549/4,161: kernel 936/860, linked verifier 1,658/1,527, mathematical
frontend 369/336, mathematical CLI 57/47, producer 683/607, integration
838/777 and examples 8/7.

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
To build offline, supply that exact archive at `build/blood-0.0.21.tar.gz`.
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

Both clean checkouts at `a6be2e5` used separate homes, empty build databases
and independent Blood installations. They produced the same executable,
sealed store, 42 proof files and compressed archive. Each executable accepted
the other build's three distributed linked pairs and the separately generated
`singleton` pair. All four goal dumps matched.
The [archive builder](../integration/build.blood#L178-L187)
uses sorted entries, normalized modes, numeric owner and group zero,
epoch timestamps and `gzip -n` with GNU tar. The [regression](../integration/build_tests.blood#L23-L44)
changes source timestamps, compares archive bytes, checks the gzip header
and extracts the result. Other tar implementations use `-czf`; extraction
also passed with BusyBox tar.

### Worker settings

We repeated the two workflow command sequences locally at `388866f` with
`BLOOD_JOBS` and `BLOOD_THREADS` unset. With CPU affinity limited to four
CPUs the archive matched the six-worker build. With 32 CPUs it had a
[different checksum](BENCHMARKS.md#release-build). Only `intern.pack`,
`memo.pack`, `std.front` and `std.proof` under `bin/std-store-oath/` changed.
These are Blood's standard-library query files. The executable, K2 manifest,
`std_store` [row key](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/drive/std_sysroot/model.blood#L225-L232)
and every Oath proof were identical. Raw and source replay succeeded in
both directions for all four functions.

We then [sealed the library](../integration/build.blood#L260-L265) 29 times
with the same executable and fresh output directories. With `BLOOD_THREADS`
set to 1, 6 or 29, changing `BLOOD_JOBS` from 15 to 16 switched between
the same two sets of files. Blood distinguishes the [compiler job count](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/drive_core/host.blood#L364-L369)
from the runtime pool size. Its [query batch size](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/query/wave.blood#L3033-L3039)
changes at 16 jobs. In the [summary table](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/query/cache/std_proofs.blood#L821-L844)
93,714 offsets changed, but all 96,735 populated values matched by slot.
These observations apply to this toolchain and host.

### Build history and replay

We rebuilt `a6be2e5` in two additional checkouts with populated `.blood/`
directories. In each we moved the old output aside and used the pinned
0.0.21 source. The upgrade also required setting aside the old generated
compiler packages. The [builder](../integration/build.blood#L42-L89)
refuses to overwrite a different source tree.

| First build | Second build compared with a clean `a6be2e5` |
|---|---|
| `0bb1163` (0.2.1, Blood 0.0.21) | Identical executable, sealed store, archive, BIR and subjects. |
| `8b492c2` (0.2.0, Blood 0.0.19) | Different executable, sealed store, archive and subjects. Same v31 BIR for all four functions. |

In the upgrade checkout we held the path, home directory, compiler and
sources fixed and set aside the build outputs before each run. An empty
`.blood/` reproduced the clean archive byte for byte. Restoring the
populated database reproduced the upgrade archive and passed the full
Blood driver again. **Use a clean checkout for release builds and
regenerate linked evidence with its own executable.**

We checked this explicitly because the linker now uses
[source-derived symbols for specializations](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/link/symbol.blood#L339-L365).
An [argument digest](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/link/symbol.blood#L625-L628)
can still fall back to a definition ID when a symbol is unavailable.
These rules alone give no guarantee of identical compiler images.

We also repeated the older packaging change on Blood 0.0.21 alone.
In a separate checkout we temporarily used the `d999de9` build script
with only its compiler pin and source hash updated. We then restored
`a6be2e5` and rebuilt with that database. The archive metadata changed;
all 134 extracted files matched the first build. This produced a third
image, distinct from both results above. The difference already existed
in the executable before archiving.

We isolated the two directories under `.blood/store-main/` in disposable
copies of both the upgrade and packaging experiments at `388866f`. Each
rebuild started with an empty home and the same project path. Retaining
only [`k2-cache`](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/drive/session/execute.blood#L635-L652)
reproduced the corresponding history-dependent image and archive, just
like retaining both directories. Retaining only
[`k2-objects`](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/drive/qv2/artifacts.blood#L632-L645)
or neither directory reproduced the clean build. The exact compiler
mechanism behind these differences remains open.

Blood exposes both a [compiler identity and an image digest](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/emit/stage_ids.blood#L472-L522).
[Oath uses the image](../oath/compiler.blood#L48-L65) to open the
[sealed store](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/drive/std_sysroot/model.blood#L209-L239).
All three executables reported the same [store format vintage](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/drive_core/identity/stage_identity.blood#L124-L139).
Each accepted its own store for `example.midpoint`. All six swaps
returned `UNKNOWN`. See the [build measurements](BENCHMARKS.md#release-build)
for the exact identities.

Across the three 0.2.1 images, all 36 mathematical files and all four
linked proof bodies matched. Only the two subject labels in each linked
OCS and the corresponding OCS digest and checksum in its OCP changed.
For each pair of distinct images, we exchanged evidence in both directions
for both midpoints, `first` and `singleton`. All 24 raw replays succeeded.
All 24 source replays returned `UNKNOWN` at the statement comparison.
We also compared clean builds of 0.2.0 and 0.2.1: v29 and v31 BIR digests
differed, proof bodies matched, and the eight cross-release replays
succeeded raw and refused against source.

With the Git history available, record the commit and tree under test.
The changes since `a6be2e5` update two reports with the results above.
Check every other tracked path against the measured commit, including the
packaged offline guide:

```sh
git log -1 --format='%H %T'
git diff --exit-code a6be2e5 HEAD -- . ':!docs/BENCHMARKS.md' ':!docs/PROGRESS.md'
git diff --exit-code 8b492c2 HEAD -- kernel/core math integration/proofs.sha256
git show 8b492c2:integration/blood-0.0.19.patch | cmp - integration/blood-0.0.21.patch
```
