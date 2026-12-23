# 0.1.0-alpha.2 — Mathematical Foundations

The `mathematical-foundations` branch extends `afad82c`. This milestone
checks pure mathematical programs over arbitrary finite inputs. The separate
Blood verifier checks contracts over a finite fragment of linked BIR.
Neither judgment proves that native code implements a mathematical definition.
See the [proof guide](PROOFS.md), [formal rules](../kernel/RULES.md),
[trust boundaries](../DESIGN.md#trust-boundaries) and [benchmarks](BENCHMARKS.md).

## Plan and decisions

- [x] Inspect the existing dependent kernel, finite verifier and pinned build.
- [x] Check ordered modules with independently supplied statements and definitions.
- [x] Parse and elaborate named mathematical source. Report source goals with local types.
- [x] Add proof commands and independent, bounded certificate replay.
- [x] Prove the arithmetic and vector laws and demonstrate extension by another library.
- [x] Prove stable sorting by insertion and merging, uniqueness and equivalence.
- [x] Verify both binary search boundaries, linear reference agreement and comparison bounds.
- [x] Compose exact-key lookup from sorting and searching.
- [x] Refute [13 defective claims](PROOFS.md#checking-defective-implementations) and reject them independently in source and binary form.
- [x] Exercise malformed inputs, universe boundaries, capture avoidance and aggregate budgets.
- [x] Automate VM/native regressions, lint, packaging and proof budgets in [CI](../.github/workflows/verify.yml).
- [x] Package twelve mathematical specifications and their evidence for [offline replay](OFFLINE.md).
- [x] Compare proof bytes and hashes from independent clean builds.
- [x] Measure resource use and validate the documented procedure in a clean checkout.

## What changed

The proof language has a separate source entry point. This preserves Blood's grammar
and lets ordinary packages keep using identifiers such as `theorem`. The finite
contract verifier and its evidence format remain separate.

The core already supported Π, small Σ, Nat, Vector and based path induction.
The language uses their eliminators for structural recursion and induction.
Ordered global references avoid copying earlier proofs into later ones.
A definition's value belongs to the specification; a theorem's value lives
only in the evidence and stays opaque during conversion. No declaration
can refer to itself or a later declaration. Each checker invocation starts
from the fixed signature and rechecks every declaration in order.

[Foundations](../math/foundations.proof) proves the addition laws and uses
the type of `append` to establish its length. Equality of packed vectors
expresses right identity across the two indices `n + 0` and `n`. A universal
fold law plus reconstruction captures element order. [Paths](../math/paths.proof)
tests a different use of the same calculus: the motive of path induction can
depend on the equality witness as well as its endpoint.

The sequence library uses small lists and Booleans with structural eliminators.
The level-one eliminators allow type-valued predicates such as `Chain` and `All`.
The shared sorting specification in `math/sequences.proof` requires equality of
the entire ordered list of records for each key. `math/unique.proof` proves that
two sorted results satisfying this specification coincide. `math/sorting.proof`
uses that theorem to relate a fold of insertions to a binary carry schedule of
adjacent merges. A separate permutation argument works without element equality.

`math/search.proof` specializes a single comparison-traced binary routine to
both ranks. The left subtree contains `floor(n/2)` records. The proof of the
least sufficient height gives a tight comparison bound; accessing the pivot
in a linked list still takes traversal. `math/index.proof` combines the two
partition theorems with ordered buckets to recover the exact filtered rows.
Its closure has 282 declarations. This motivated allowing 512 declarations;
the aggregate core node budget stayed at 32,768.

The index currently uses 28,595 exported nodes and 1,801,226 of two million
kernel fuel units. Discarding temporary argument types after conversion
reduced the measured kernel peak from 60,672 to 27,062 live nodes with
unchanged fuel and evidence. `proof bench --json` exposes counters for
elaboration, fresh checking and replay. Tests cover a fully transparent
prefix and a single substitution that exceeds the arena. Resource
exhaustion always refuses the judgment.

## Clean validation

On Linux x86-64 at `76e0cbb`, a clean checkout passed **67/67 VM** tests,
**128/128 native** tests and lint with zero findings. No tests were skipped
or refused. The native integration suite runs ordinary Blood projects and
the pinned compiler's unmodified `blood_core` tests with both compilers.
An extracted distribution reproduced the midpoint verdict, checked the
index against both source and OCS and rejected the wrong append length.
The integration test also removes the extracted mathematical sources and
standard library before replaying the index from OCS and OCP alone.

We compared three fresh builds in separate clones with separate home
directories and Blood installations. One downloaded the upstream source;
the others used a local copy with the same pinned digest. The third used
four compiler workers with the object cache disabled. All 24 `.ocs` and `.ocp`
files (674,913 bytes) were byte-identical and matched the
[reviewed SHA-256 manifest](../integration/proofs.sha256). All twelve pairs
also replayed when we supplied specifications from one build and evidence
from the other. The reproducibility check covers the proof files. Tar
metadata, compiler stores and native executables have separate dependencies.

### Reproduction

Install [Blood 0.0.19 and the native tools](../README.md#get-started).
Run from the root of a fresh checkout:

```sh
set -e
export BLOOD_NO_VERDICT_CACHE=1
blood run integration/build.blood -- --dist
(
  cd build
  sha256sum -c blood-oath-*.tar.gz.sha256
  tar -xzf blood-oath-*.tar.gz blood-oath/proofs
  cd blood-oath
  diff -u ../../integration/proofs.sha256 proofs/SHA256SUMS
  sha256sum -c ../../integration/proofs.sha256
)
blood lint kernel proof proofcli prover oath integration --all-errors
blood test kernel proof prover --engine vm --timeout 120 --all-errors
blood test kernel proof proofcli prover oath integration --engine native --timeout 240 --all-errors
blood run integration/bench.blood
```

Run successive test selections serially or give each a separate `--db` directory.
Concurrent selections on one Blood database can supersede each other.
To repeat the byte comparison, run the build and extraction in two fresh
clones `a` and `b` of the same commit, then run
`diff -r a/build/blood-oath/proofs b/build/blood-oath/proofs` from their parent.

## Assessment and proposed alpha.3 work

- **Soundness.** Standalone replay checks the supplied claims in a fresh
  kernel. The fixed signature, typing, reduction, binary decoding and
  execution of the checker itself still require trust. The tests exercise
  these rules; they do not establish consistency or verify the compiler.
  The current language has a fixed collection of inductive families and
  [explicit universe restrictions](../kernel/RULES.md#intended-scope).
- **Scale.** Every root rechecks its full import closure. Even the small
  `counter_index` extension takes 1,934,331 of two million checking fuel
  units. The next step is to design reusable checked prefixes with dependency
  identities, aggregate limits and cold replay from scratch. A caller must
  never be able to assert that a prefix has already passed.
- **Validation.** Expand the [conversion comparisons](../kernel/core/conversion_tests.blood)
  to more generated dependent contexts and independently specified reduction
  cases. Profile substitution, imports and replay before changing resource limits.
- **Executable programs.** Try a first [BIR refinement](BRIDGE.md) for
  `example.midpoint` with explicit byte representation, overflow behavior,
  trap conditions and path coverage. Ownership, effects, concurrency and
  verified compilation remain longer-term projects.
