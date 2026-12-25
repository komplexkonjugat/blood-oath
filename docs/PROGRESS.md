# Blood Oath 0.3.3: verification report

Blood Oath 0.3.3 targets [Blood 0.0.23](https://github.com/anomalyco/blood/tree/v0.0.23),
revision `f3fc22cb0beab5bef698feaf274a7d472deb61af`. The wire format remains
[BIR v31](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/bir/bir.blood#L1-L4)
and the verification model is `oath-bir-v4`.

**Regenerate linked proofs and proof caches on upgrade.** The eight exported
programs have the same BIR bytes as the preceding Blood 0.0.22 development
build. Every linked subject changed because the executable and its sealed
standard library changed. All 18 standalone mathematical pairs and seven
mathematical graph pairs still match their pinned files.

## What changed since 0.2.3

These are the development milestones included in 0.3.3. See the
[previous report](https://github.com/komplexkonjugat/blood-oath/blob/e2d33cdbc9d7e3e7e55072e9c86dea77a30a7adb/docs/PROGRESS.md)
for the earlier kernel optimization and compiler experiments.

| Milestone | What you can check |
|---|---|
| 0.2.4 | [Extract obligations and attach a proof](PROOFS.md#attaching-a-proof-to-a-blood-function) for a supported contract. `remaining` proves two subtractions safe from the compound precondition `x + y ≤ 60`. The proof establishes the exact domain even when the CLI reports its size as unavailable. |
| 0.2.5 | [Check a graph of imports](PROOFS.md#modular-imports) with independent local numbering and shared dependencies. `combined` uses 33,502 nodes across 27 modules, within the unchanged 32,768-node limit per module. |
| 0.2.6 | Use [compact arithmetic](PROOFS.md#large-naturals) and [frozen specifications](FROZEN.md). Approve a domain and function independently of the implementation, then check a proof or a specific wrong answer. |
| 0.3.0 | Export scalar BIR with `--emit-bir`. Check [structured scalar loops](BRIDGE.md#scalar-loops) and use [`equiv`](FROZEN.md#check-a-substitution) to prove that a loop and its replacement agree on the approved domain. |
| 0.3.1 | Independently derive [loop execution and substitution](../lean/README.md#structured-loops-and-substitution) from the program bytes and checked tables. `repeated` and `double` both return `2*x` on all 1,000,001 inputs. |
| 0.3.2 | Prove totality for [one directly recursive function](BRIDGE.md#direct-recursion), including sibling calls and a helper returning an ordered pair. Independently check the `recede` contract and the `bisect`/`split` comparison in Lean. |
| 0.3.3 | Build and replay with Blood 0.0.23. Check workspace cache placement, package visibility, toolchain selection, trap locations and the binding between executable, store and evidence. |

## What accepts a proof

Every positive path starts with the [fixed signature](../kernel/core/signature.blood),
no globals and no user axioms. The consumer chooses the statements.
Automated tactics and supplied `.proof` files can propose terms for them.
Even a cache hit with `--budget 0` requires a fresh check.

| Route | What the consumer checks |
|---|---|
| Contract `prove` or `replay` | [Link the selected function](../oath/link.blood), translate its ordered clauses and execution, verify the library prefix, compare the **entire** reconstructed OCS and [check the module](../oath/replay.blood). Confirm a normal return on an admitted input. |
| `--frozen` | Require an independently approved [Claim](FROZEN.md#what-identifies-the-result). Reconstruct the specification, entry and admission, check every module including private lemmas, and confirm the witness in Blood's evaluator. |
| `equiv` | Bind one Claim to the ordered pair of implementations. [Check both roots and the equality theorem](../oath/equiv.blood) in a single graph, then confirm both admissions. |
| `proof replay` | Check an [ordered module](../kernel/core/module.blood) or [graph](../kernel/core/graph.blood) against source or the chosen statement file. This establishes a mathematical judgment; the program binding requires linked replay. |

A [contract counterexample](BRIDGE.md#failure-and-trust) (`OCV1`) stores a
subject-bound input. A [frozen counterexample](FROZEN.md#refute-a-wrong-result)
(`OCV2`) also proves domain membership and, for a wrong return, the expected
answer. Blood's evaluator must reproduce the violation. An invalid proof,
a false inferred premise or an exhausted diagnostic budget leaves the
verdict `UNKNOWN`.

## Proved in Lean

- **Calculus and checkers.** The [formalization](../lean/README.md#what-is-proved)
  proves confluence, typed preservation, consistency after valid transparent
  and opaque extensions, and sound acceptance for `checkModule` and
  `checkGraph`. [Relocation](../lean/README.md#checked-imports-and-relocation)
  allows different modules to number shared dependencies in different orders.
- **Concrete derivations.** The [kernel reductions](../lean/README.md#real-proofs-by-lean-kernel-reduction)
  cover 13 literal standalone modules, the `unsigned` graph and all six
  linked graphs. A separate reversed diamond tests import order. The
  remaining distributed pairs receive compiled replay.
- **Program execution.** The [independent decoder and machine](../lean/README.md#scalar-bir-adequacy)
  derive finite, unique normal executions from the eight serialized programs.
  `midpoint_u32`, `remaining`, `countdown` and `recede` also deny exactly
  the excluded inputs. `double`, `repeated`, `bisect` and `split` return
  twice the input throughout the approved domain. Each comparison theorem
  uses two envelopes and one combined graph. The `u8` midpoint and the
  first-true scan have checked derivations but no independent BIR execution
  theorem in this release.
- **Translation faults.** [Six examples](BRIDGE.md#translator-faults) give
  valid proofs for incorrect translations. The independent check detects
  omitted guards, reversed branches, a stale loop variable and a wrong
  field of a returned pair. For example, the stale loop returns zero in
  the proposed model at input 1; the actual machine returns 2.

## Tested

These are **local** results for the code in `b7546a3373be948051b17aa6d1adb8156a568532`
(tree `7861ddef3b17600511e25d992bd3180182ef4946`), on Linux x86-64 with
Clang and LLD 21.1.8. See [measurements](BENCHMARKS.md) for the host, timings,
resource limits and artifact identities.

- **Blood.** The [verification driver](../integration/verify.blood) reported
  zero lint findings, **105/105 VM** and **272/272 native** tests. No cached,
  skipped, refused or omitted tests. All 49 proof benchmark samples and 56
  replay samples passed the work and size checks.
- **Independent replay.** The [compiled Lean checker](../lean/Verify.lean)
  accepted all 24 standalone modules and 13 graphs, refused each at zero
  fuel and rejected requests above the public limits. Both CLIs agreed
  on **1,717 pairs** (1,274 standalone, 443 graph), including 13 false
  mathematical claims with fresh checksums. The [machine tests](../lean/Checks/Scalar.lean)
  checked all 65,536 inputs to `remaining` and all 256 inputs each to
  [`countdown`](../lean/Checks/Loops.lean) and [`recede`](../lean/Checks/Calls.lean).
- **Kernel checks.** Lean audited 5,331 declarations in the imported Oath
  modules. All [14 replay units](../lean/README.md#real-proofs-by-lean-kernel-reduction)
  passed. The [external checker](../lean/README.md#independent-kernel-check)
  `nanoda` rejected the export when `Classical.choice` was withheld.
  Allowing only `Quot.sound`, `propext` and `Classical.choice`, it checked
  **238 theorem roots** and their dependencies, **7,482 declarations**
  in total, with no errors.
- **Mathematical sources.** In a separate offline check we used each of
  the 51 top-level [library files](../math/) as a graph root, including
  [parity](../math/parity.proof) and [recurrence](../math/recurrence.proof).
  All 51 graphs passed Blood replay from source and bytes and the compiled
  Lean checker. The seven shipped mathematical graphs matched byte for byte.
  The [incorrect vector length](../math/rejected/append_length.proof) failed
  type checking as expected.
- **Compatibility.** Both stock and embedded drivers ran all 26 native
  tests of Blood's unmodified `pkg/core`. The [CLI tests](../integration/cli_tests.blood)
  change a direct dependency, remove it, make it test-only and restore it
  in the same workspace. Both drivers accept the ordinary dot call only
  with the visible implementation. A separate transitive dependency also
  failed to make the method visible. [Ingestion](../oath/compiler_tests.blood)
  accepts a marked declaration from external package `lib` under `lib` or
  `lib.child` and refuses `lib_extra` and `app`. In a separate native run,
  both compilers passed the same 23 upstream tests: 21 for
  [external namespaces](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/ingest/external_ns_tests.blood)
  and two for [workspace](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/drive/read_tests.blood#L3866)
  and [method lookup](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/query/stage/method_history_tests.blood#L1455)
  visibility.
- **Contracts and execution.** [Nine midpoint variants](../oath/exhaustive_tests.blood)
  cover all 65,536 byte pairs each in the evaluator. Across both compilers
  and the development and release profiles, the [native tests](../integration/native_tests.blood)
  ran 1,928 midpoint cases and 1,024 scan cases. The stock
  versions omit only the `@oath` function markers. The overflow at `(2,254)`
  in `example.naive` replays at `midpoint.blood:16:5`, expression `(lo + hi)`.
  A separate cross-package test moved the call and failing `requires`
  clause by different numbers of lines. Explicit replay and a zero-budget
  cache hit both reported the new positions, including in a CRLF source file.
- **Mutations.** Tests change [linked clauses and instructions](../oath/bridge_tests.blood),
  [loop state](../oath/loop_replay_tests.blood), [recursive results](../oath/recursion_replay_tests.blood),
  [approved definitions](../oath/claim_tests.blood), [ordered comparisons](../integration/equiv_tests.blood)
  and [imported proofs](../lean/Checks/Graph.lean). Fresh checksums alone
  cannot make a changed obligation match. The [scan tests](../oath/scan_tests.blood)
  also exercise invalid inferred bounds and disallowed writes.
- **Conversion.** A separate instrumented copy of the
  [Blood generator](../kernel/core/conversion_tests.blood) matched the
  [Lean tape](../lean/Checks/Conversion.lean) in both engines: 1,833 draws
  at seed 27483, 65 equal and 63 unequal pairs.

## Still trusted

1. **The intended statement.** Review the source contract or the approved
   definitions and their interpretation. Hashes identify data. They cannot
   show that a specification expresses what its user intended.
2. **The Blood verifier.** The seven production files in [`kernel/core/`](../kernel/core/)
   total 862 lines, 704 excluding blanks and full-line comments. The
   [package](../kernel/package.blood) has no dependencies or capabilities.
   A linked verdict also relies on the frontend, evidence decoding, source
   lowering and linking, clause matching, BIR translation and Blood's
   evaluator. The formalized checkers and the Blood implementation have
   differential tests; their equivalence is unproved.
3. **Independent checks.** The eight execution proofs remove dependence on
   the Blood translator for those BIR judgments. They rely on the formal
   v31 semantics, identification of the inputs and the checking kernels.
   Reification, export and compiled execution have separate trust assumptions.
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
  archive=blood-oath-0.3.3-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz
  sha256sum -c "$archive.sha256"
  tar -xzf "$archive" blood-oath/proofs
  cd blood-oath
  diff -u ../../integration/proofs.sha256 proofs/SHA256SUMS
  diff -u ../../integration/graphs.sha256 proofs/GRAPHS.sha256
  diff -r ../bin/proofs proofs
  sha256sum -c proofs/SHA256SUMS proofs/LINKED.sha256 proofs/GRAPHS.sha256
)
```

With the [pinned Lean toolchain](../lean/lean-toolchain), run the clean
build, axiom audit, differential tests, kernel reductions and external
check as in the [independent workflow](../.github/workflows/lean.yml):

```sh
(cd lean && lean --run Verify.lean --external ../build/blood-oath/proofs ../build/bin/blood-oath)
```

The [offline guide](OFFLINE.md) covers individual proofs and both combined
graphs. The three manifests cover 82 files without overlap:

| Manifest under `proofs/` | Contents | Files | Bytes |
|---|---|---:|---:|
| [SHA256SUMS](../integration/proofs.sha256) | 18 mathematical OCS/OCP pairs | 36 | 761,728 |
| [GRAPHS.sha256](../integration/graphs.sha256) | 7 mathematical OGS/OGP pairs | 14 | 467,032 |
| `LINKED.sha256` | 6 contract pairs, 4 frozen pairs, 2 ordered comparisons and 8 BIR envelopes | 32 | 537,469 |

### Build history and replay

Blood 0.0.23 raised the [minimum checkout pin](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/drive_core/toolchain/dispatch.blood#L33-L38)
to 0.0.23. When given a package or workspace, proof commands
[check its explicit pin](../oath/selection.blood#L90-L105) before proof reuse.
Changing it to 0.0.22 after populating a proof cache gives `UNKNOWN`.
We also tested `equiv` between a package and a workspace. Changing either
pin blocked both explicit and cached replay. Restoring 0.0.23 restored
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
  together. [Opening the store](../oath/compiler.blood#L54-L69) requires
  the matching executable image. A valid store from the stock compiler
  yields `UNKNOWN` on linked replay.
- **Oath evidence.** Proof commands use a temporary compiler checkout.
  Changing the Blood cache and database paths leaves a valid `--cache`
  entry usable. Oath still reconstructs the obligations and checks all
  proof terms on every hit.

We exchanged the 12 linked pairs between the Blood 0.0.22 and 0.0.23 builds.
Their ordered imports, statement terms, definitions and proof terms were
identical. Only the `entry_`, `live_` and `equiv_` labels and the digests
that depend on them changed. Each verifier used its own source, manifest
and sealed store. Raw replay accepted all 12 pairs from the other build.
Linked replay refused all 12 explicitly and again under the local cache
keys with `--budget 0`. Restoring each verifier's own pairs restored all
12 hits. Each verifier also rejected the other's `naive` counterexample
and standard library.

We repeated the exchange with two [frozen counterexamples](FROZEN.md#refute-a-wrong-result)
at input 5: a return of 6 instead of 10, and a failed `requires x < 5`.
Both Blood versions and Lean accepted the enclosed mathematical graphs.
Each linked verifier refused the other build's records on explicit and
cached replay, then reproduced both violations with its own records.
