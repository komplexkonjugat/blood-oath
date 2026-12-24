# Blood Oath 0.2.0: verification report

The [linked verifier](BRIDGE.md) and the [mathematical proof
language](PROOFS.md) now use one positive judgment. A proof carries
an ordered list of terms (OCP). The consumer chooses or reconstructs
the statements and transparent definitions (OCS). Every check starts
at the [fixed signature](../kernel/core/signature.blood), with no globals
and no user axioms.

The [u8](goals/midpoint.txt) and [u32](goals/midpoint_u32.txt) goals
come from the actual linked functions. The same derivation for `w ≥ 2`
proves that the admitted inputs are exactly `lo < hi`, every intermediate
operation on the chosen path is safe and the result is the floor average
in `[lo, hi)`. The u32 theorem covers 2⁶⁴ pairs. A [bounded
scan](goals/first.txt) also has a proof of progress and first-true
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
format (`OCV1`) and require a matching evaluator trap.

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

We ran the 0.2.0 verification commands in two clean checkouts of
`f2db02da8875d514b7375b6d57f0c65f66bd1d15`
(tree `877e03ebffc59c9ed04a33f8db8902e9dcfab180`). We used Linux
x86-64, stock Blood 0.0.19, the unchanged [49-line
patch](../integration/blood-0.0.19.patch), Clang and LLD 21.1.8 and
Lean 4.37.1. The [Blood driver](../integration/verify.blood) passed
**83/83 VM** and **177/177 native** tests. No tests were cached, omitted,
skipped or refused. Lint reported zero findings. These are local results.
Hosted runs of the [Blood job](../.github/workflows/verify.yml) and
separate [Lean job](../.github/workflows/lean.yml) remain unverified
for this branch.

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
- **Concrete execution.** [Exhaustive enumeration](../oath/exhaustive_tests.blood)
  compares nine byte implementations and contracts with the evaluator on
  all 65,536 pairs each. Arithmetic tests check every byte pair separately.
  [Guard tests](../oath/guards_tests.blood) include all four inferred
  arithmetic premises. A false inferred fact gives a gap. A rejected
  proof or exhaustion of the 100,000-step witness budget gives `UNKNOWN`.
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
  **1,024** for the scan. Separate tests exercise unmodified `blood_core`,
  ordinary projects and legitimate struct trait metadata.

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
3. **Program claim.** Blood 0.0.19 lowering and linking, the selected
   closure, contract origins and clause matching, symbolic path and call
   coverage, term generation and the pinned definitions. In particular,
   the bridge must correctly represent unsigned values by guarded naturals,
   implement the two supported wrapping operations and enforce input bounds.
   The counts use the proved domain and a separately implemented cardinality
   calculation. Witness and counterexample checks depend on Blood's evaluator.
4. **Scan frame.** The preheader must build the array from the arguments
   in order and set the cursor to zero. The array must remain immutable
   and live, with no hidden loop-carried state. Each read must guard the
   actual index even for `.Proved` bounds. The BIR interpretation of
   ownership and projections and of all back edges and exits is trusted.
5. **Machine behavior.** Native lowering, optimization, ABI, linking,
   Clang/LLD, ownership, runtime, operating system and hardware. The
   differential tests cover a finite sample of these behaviors. General
   loops, mutable arrays, signed or bitwise arithmetic and wrapping
   multiplication lie outside the verified fragment.

## Code to review

The six production files under [`kernel/core/`](../kernel/core/) contain
**718 physical lines, 591 lines of code**. At `cf6f34f0` they contained
744/614, and the whole production kernel including the separate diagram
checker contained 917/748. The [signature](../kernel/core/signature.blood),
[conversion rules](../kernel/core/convert.blood) and compiler patch are
byte-identical to that baseline. Single-term checking now shares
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
total 4,513/4,127: kernel 936/860, linked verifier 1,634/1,505, mathematical
frontend 369/336, mathematical CLI 57/47, producer 683/607, integration
826/765 and examples 8/7.

**Counting method.** Count every physical line of tracked `.blood`,
`.proof` and `.lean` sources. For the code column, omit blank lines and
full-line comments (`//` in Blood and `.proof`, `--` and block comments
in Lean). Count lines with both code and comments. Separate Blood
`*_tests.blood`, Lean tests and tools as above. Exclude package/workspace
manifests, workflows, the 49-line patch, downloaded toolchains, generated
files and upstream Blood. These source sizes describe different review
tasks. A linked verdict also depends on the external systems listed above.

## Reproduction

Install the [native prerequisites](../README.md#get-started). From a
clean checkout run:

```sh
blood run integration/verify.blood
```

The first build downloads the tagged Blood source and checks its SHA-256.
To build offline, supply that exact archive at `build/blood-0.0.19.tar.gz`.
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
(cd lean && lean --run Verify.lean --external ../build/bin/proofs ../build/bin/blood-oath)
```

See the [offline guide](OFFLINE.md) for individual replays. The
[mathematical manifest](../integration/proofs.sha256) covers 18 pairs
(761,728 bytes). Its first twelve pairs are byte-identical to those at
`cf6f34f0`. The linked manifest covers three more pairs (74,014 bytes).
The latter bind the compiler image and standard store. Their digests can
change with the build even when the BIR and proof terms are unchanged.

Both clean checkouts at `f2db02d` used separate homes, empty build databases
and independent Blood installations. They produced the same executable,
sealed store, 42 proof files and compressed archive. Each executable accepted
the other build's three linked pairs and produced identical goal dumps.
The [archive builder](../integration/build.blood#L178-L187)
uses sorted entries, normalized modes, numeric owner and group zero,
epoch timestamps and `gzip -n` with GNU tar. The [regression](../integration/build_tests.blood#L23-L44)
changes source timestamps, compares archive bytes, checks the gzip header
and extracts the result. Other tar implementations use `-czf`; extraction
also passed with BusyBox tar.

**Build history matters.** Starting at `8dd28ec` and switching to
`f2db02d` reproduced the clean archive. A separate checkout built `d999de9` first,
then switched to `f2db02d` and reused its Blood build database. The compiler
image and sealed store differed from the clean builds. All 18 mathematical
pairs, all three linked BIR digests and the actual proof bodies still
matched. The two subject labels in each linked OCS changed, as did the
OCS digest and checksum in its OCP. Both executables could replay the
other image's raw core statements. All six attempts to use those pairs
as source proofs across images failed the subject check. See the
[build measurements](BENCHMARKS.md#release-build) for both archive digests.

With the Git history available, record the commit and tree under test.
The commit following `f2db02d` updates two reports with the results above.
Check every other tracked path against the measured commit, including the
packaged offline guide:

```sh
git log -1 --format='%H %T'
git diff --exit-code f2db02d HEAD -- . ':!docs/BENCHMARKS.md' ':!docs/PROGRESS.md'
```
