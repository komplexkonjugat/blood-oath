# 0.1.0-alpha.2 — Mathematical Foundations

Branch: `mathematical-foundations`. Started at `dc6155b` and incorporated
the quickstart change through `afad82c` before publication.
See the [proof guide](PROOFS.md) and [formal rules](../kernel/RULES.md).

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
- [ ] Automate VM/native regressions, lint and packaging in CI.
- [ ] Measure resource use and validate the documented procedure in a clean checkout.

The proof language has a separate source entry point. This preserves Blood's grammar
and lets ordinary packages keep using identifiers such as `theorem`. The finite
contract verifier and its evidence format remain separate.

The existing core already has Π, small Σ, Nat, Vector and based path induction.
Use these eliminators for structural recursion, including proofs. Add ordered
references to checked declarations to avoid copying earlier proofs into later
ones. A definition's value belongs to the specification; a theorem's value lives
only in the evidence and stays opaque during conversion. Never admit a reference
to the current or a later declaration. Each checker invocation starts from the
fixed signature and rechecks every declaration in order.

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

The index currently uses 28,595 source nodes and 1,801,226 of two million
kernel fuel units. Discarding temporary argument types after conversion
reduced the measured kernel peak from 60,672 to 27,062 live nodes with
unchanged fuel and evidence. `proof bench --json` exposes counters for
elaboration, fresh checking and replay. Tests cover a fully transparent
prefix and a single substitution that exceeds the arena. Resource
exhaustion always refuses the judgment.

## Reproduction

The build requires Blood 0.0.19 and native build tools on `PATH`. From the project root:

```sh
blood run integration/build.blood
blood test kernel proof prover --engine vm --timeout 120
blood test kernel proof prover --engine native --timeout 120
blood test oath proofcli integration --engine native --timeout 240
blood lint kernel proof proofcli prover oath integration --all-errors
build/bin/blood-oath proof bench math/sorting.proof
build/bin/blood-oath proof bench math/access.proof
build/bin/blood-oath proof bench math/index.proof
```

Run successive test selections serially or give each a separate `--db` directory.
Concurrent selections on one Blood database can supersede each other.

## Limits

This milestone concerns pure logic. It does not connect dependent proofs to the
semantics of arbitrary Blood functions, effects, ownership or compiled executables.
