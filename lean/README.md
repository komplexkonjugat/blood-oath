# Independent soundness proofs for `oath.core` and BIR execution

This standalone project uses Lean 4.37.1 and its standard library. The
[toolchain](lean-toolchain) and [CI archive](../.github/workflows/lean.yml)
are pinned. There are no package dependencies. The ordinary Blood Oath
build, tests and verifier work without Lean.

From `lean/`, run the clean build, axiom audit and standalone tests:

```sh
lean --run Verify.lean
```

For just the executable and a standalone certificate Check:

```sh
lake build
.lake/build/bin/oath-replay /path/to/midpoint_u32.ocs /path/to/midpoint_u32.ocp
.lake/build/bin/oath-replay --dag /path/to/combined.ogs /path/to/combined.ogp
```

The verifier takes an independently selected statement file and a certificate.
Exit 0 means the decoded module passed `checkModule` or the decoded graph
passed `checkGraph`; 1 means rejection; 2 means a usage or file error.
`--fuel N` after the two paths can lower the budget of 2,000,000 for a
module or 16,000,000 for a graph. The 2,000,000 limit on each module
inside a graph still applies. Zero always refuses. The executable needs
neither Blood nor an external hash program or proof server. `oath-replay`
checks only the supplied mathematics. The verification driver below also
validates serialized [scalar](#scalar-bir-adequacy) and [immutable](#immutable-views-and-calls)
programs against the statements in the checked proofs.

<a id="certification-coverage"></a>

## What the independent checks cover

To derive a machine execution we need an accepted proof, a validated
binding to BIR and an interpretation of the specification. For example,
[`Slice.Spec.checkGraph_adequate`](Oath/BIR/SliceAdequacy.lean) quantifies
over the bytes, checked graph and request. To apply it to a particular
binary search, we must still establish all three premises.

| Check | Routine verification with `--external`, proofs and Blood |
|---|---|
| Universal proofs | Lean and `nanoda` check the core calculus, checker soundness, graph relocation, BIR adequacy, substitution, pointwise refutation and [translator refusals](#fault-controls). |
| Individual certificates and counterexamples | Compiled `oath-replay` checks 24 modules and 27 graphs. Compiled tests use independent specifications and decoders on 22 BIR files, five ordered comparisons, two OCV2 and four OCV3 records. Both CLIs also check genuine and mutated pairs. |
| Kernel examples | Nine nonzero checker reductions at 512 ticks each, including refusals. Twenty-two short BIR observations share a separate allowance. |

`--full-artifacts` adds per-artifact kernel proofs and, with `--external`,
their `nanoda` checks. It covers the [selected standalone modules and graphs](#real-proofs-by-lean-kernel-reduction),
[eight scalar execution proofs and two comparisons](#scalar-bir-adequacy),
six scalar fault controls, eight literal word decoder equations and
the three-segment immutable library. The
prime and slice programs and their counterexamples use compiled validation in both modes.
The universal proofs do not depend on reducing the large example tables.

## Reproduce the full comparison

After `blood run integration/verify.blood` at the repository root, run
from `lean/`:

```sh
lean --run Verify.lean --external ../build/bin/proofs ../build/bin/blood-oath
```

For a distribution unpacked as `/path/to/blood-oath`, the equivalent is:

```sh
lean --run Verify.lean --external /path/to/blood-oath/proofs /path/to/blood-oath/bin/blood-oath
```

For the optional per-artifact proofs, run:

```sh
lean --run Verify.lean --external --full-artifacts ../build/bin/proofs ../build/bin/blood-oath
```

The manual [workflow](../.github/workflows/lean.yml) exposes this option
as `full_artifacts`. Omit the executable path to run without Blood;
this also skips CLI comparisons and fresh Blood links. Omit `--external`
to skip `nanoda`. Both modes need GNU `/usr/bin/time` for the
resident-memory gate. The [driver](Verify.lean)
starts each standalone Check with an empty inherited environment and an
unusable program search path. It checks 24 standalone and 27 graph
pairs, repeats them at zero fuel and refuses requests over the budget.
Only the optional last argument starts a separate Blood checker
for each differential test. The [workflow](../.github/workflows/lean.yml)
uses Blood 0.0.23 to generate the 0.5.0 corpus, verifies the archive, compares
the mathematical pairs to the [standalone](../integration/proofs.sha256)
and [graph](../integration/graphs.sha256) pins and checks the
compiler-specific `proofs/LINKED.sha256` checksum list.

The local run compared **1,877** pairs, including 13 false mathematical
propositions with matching digests and repaired certificates for damaged
imports. With the packaged inputs alone, Lean checked 1,851 pairs.
The audit covered **7,820** declarations in the imported Oath
modules and [the prime specification](Checks/PrimeSpec.lean). The [external audit](#independent-kernel-check)
also checks the selected execution, substitution and refusal theorems.
Lean reported only `propext`, `Classical.choice` and `Quot.sound` as axioms.
The Oath modules themselves contain no axiom declaration.

## What is proved

- [Syntax](Oath/Syntax.lean) fixes the 25 signatures. Local indices are
  relative to binders and global slots absolute. Universes are indexed by
  naturals; the wire format permits explicit levels 0–31, so `U 31 : U 32`.
  `signature_formed` checks formation of each primitive's actual type by
  kernel reduction of `declare` in the empty environment.
- [Reduction](Oath/Reduction.lean) and [conversion](Oath/Conversion.lean)
  give parallel β/ι/δ a diamond and prove confluence, separation of rigid
  heads and injectivity. There is no η or equality reflection.
- [Typing](Oath/Typing.lean) takes the synthesized type modulo conversion.
  A declaration additionally checks formation of the specified type.
  [Preservation](Oath/Preservation.lean) recovers the parameters and
  indices omitted by the reducer via typed inversion, including the
  dependent second projection and based path induction.
- [Consistency](Oath/Consistency.lean) uses a unary logical relation on
  syntax. [Codes](Oath/Universe.lean) interpret each universe using only
  earlier levels. [Primitive realizability](Oath/Primitives.lean) covers
  the entire fixed signature. Each semantic extension can interpret even
  an opaque theorem by its checked witness; syntactic conversion can
  unfold only definitions. No derivable prefix has a closed inhabitant of
  `Id Bool True False`.
- [Checking](Oath/Module.lean) expands bounded acyclic tables, checks each
  occurrence in context, starts with an empty environment and consumes
  exactly one proof per opaque declaration (`Derives.counts` also proves
  the resulting slot and proof counts). Successful operations carry
  erased derivations. `checkModule_sound fuel m proofs` proves that a
  `true` result implies `ModuleDerivable m proofs`. [The corollary](Oath.lean)
  supplies a consistent environment for the exact module and every prefix.
  `Derives.no_contradiction` excludes even a declaration whose type converts
  to the contradictory identity. `Red.opaqueSlot` shows that an opaque global
  stays stuck; `opaque_ne_rigid` separates it from rigid heads.

[Audit.lean](Audit.lean) prints the headline dependencies and checks every
declaration of the imported Oath formalization and `Checks.PrimeSpec`, including private lemmas.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The audit
fails on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` or any other
axiom. [Examples](Oath/Examples.lean) include kernel-computed acceptance,
opaque unfolding refusal, an unused cyclic edge, a wrong vector index and
an ill-typed unchosen Boolean branch. The audit sums the literal allowances
in named checker equations, with a cap of 4,608 ticks. Separately,
[`Refusal.budget`](Refusal.lean) caps the BIR observations at 512 steps
and 8,192 literal bytes. The 22 observations allow 478 steps:
`2 × 3 + 3 × 40 + 3 × 32 + 5 × 21 + 60 + 91`. The ten literal envelopes
total 7,720 bytes. The last 91 steps use eight typed word programs;
their refusal theorems quantify over any matching byte sequence.
These limits apply to the small kernel examples only.

### Checked imports and relocation

The [graph checker](Oath/Graph.lean) starts at `Valid.start`. Its input
consists solely of local tables, witnesses and ordered edges. `history`
builds the transitive import list of each module in depth-first postorder,
keeping the first occurrence of shared dependencies. `layout` derives
an array of imported slots and the base address for new declarations.
The [graph rules](../kernel/RULES.md#checked-imports) give a worked example.

- [Visibility](Oath/Visibility.lean) proves that the root reaches all
  other modules and that the imported slots are exactly the declarations
  of reachable dependencies (`root_reaches`, `imported_iff`). `imported_at`
  identifies the physical address for a given module and declaration index.
  `slot_injective` covers both imported slots and the local suffix.
- [Relocation](Oath/Relocation.lean) commutes with local renaming,
  substitution and instantiation. An `Embedding` requires each source
  binding at its translated address, with relocated type and body and
  the same transparency. The address map need not be monotone. Reduction,
  conversion, typing and `Derives` transport along such an embedding;
  for new declarations the map must append the suffix in order.
  `Segments.chainRelocated` composes that result with a derived prefix.
- `Block.bounds` and `table_reloc` give an equivalence at each declaration
  boundary: table expansion succeeds before relocation exactly when it
  succeeds afterwards, with the translated result. `table_bound` covers
  globals even in unused nodes. `LocalTables.counts` gives the exact
  witness count per module.
- `checkGraph_sound` yields `GraphDerivable`: graph admissibility,
  successful local tables in each module's original numbering, and
  ordinary `Derives` from the empty prefix to a valid environment for
  the relocated statements and proofs. [Corollaries](Oath.lean) identify
  each checked binding's type, transparency and transparent body, establish
  consistency of every prefix and keep opaque slots stuck in reduction.
  This conclusion concerns the decoded syntax. The [graph decoder](Oath/GraphFrame.lean)
  and the association between module IDs and that syntax are tested separately.

### Simultaneous substitution

The [rewrite algorithm](Oath/Rewrite.lean) keeps a term and its pending
arguments in `Batch P`. Its erased proof establishes `P` for the term
after substitution. `pushMany` specifies the mapping from de Bruijn
indices to terms, newest argument first. `action_replace` proves the
mapping at cutoff zero, and `action_up` proves its behavior under a
binder. The executable uses `pick` on this depth-bounded list and
`rewrite` on the term. It charges each visit, including the lifts of
open replacements. `Batch.finish` realizes the substitution on the
shared fuel counter. With no pending arguments it returns immediately.

- In [weak-head reduction](Oath/Weak.lean), `Red.betaMany` uses ordinary
  β and `inst_up` to justify one more application. Only a visible lambda
  can be passed back to a callee's caller with arguments pending.
- In [synthesis](Oath/Infer.lean), `Ty.appMany` uses `Ty.app` after the
  next domain has been instantiated and the argument checked. A syntactic
  Π can expose that domain immediately. Other heads require `finish`
  before reduction. Checks of arguments and eliminator scrutinees start
  separate traversals and spend fuel from the same run.

Neither lemma adds a reduction or typing rule. Both feed the existing
`checkModule_sound` derivation and are exported for independent checking.

## Real proofs by Lean kernel reduction

The following larger reductions run only with `--full-artifacts`.
The verification driver enforces both Lean's `-M 4096` memory limit and
a measured peak RSS **below 3,670,016 KiB** for each replay unit. A
failure of either gate fails the run.

[KernelReplay](KernelReplay.lean) uses [Replay](Replay.lean) to reify
the decoded tables as literals. For each of
`paths`, `flags`, `halves`, `unsigned`, `execution`, `bridge`, `midpoint`,
`midpoint_u32`, `remaining`, `iteration` and `first` (named `scan` here) it proves
`checkModule … = true` and applies
`checkModule_sound` to obtain `ModuleDerivable`. It also proves rejection
of a bad reference in `flags`. [LoopReplay](LoopReplay.lean) checks a
twelfth standalone module, `countdown`, and [CallContract](CallContract.lean)
checks the thirteenth, `recede`. Each set of theorems has its
own axiom audit. To inspect the reductions individually after a default
run (the driver also meters each process):

```sh
export OATH_PROOFS=/path/to/blood-oath/proofs
for unit in Replay ChunkReplay LinkReplay MachineReplay KernelReplay ScalarReplay \
            LoopReplay LoopSemantics FaultReplay CallContract CallReplay PairReplay \
            CallSemantics CallFaults ViewPrefix ViewTrace ViewAccess ViewReplay WordReplay; do
  lake env lean -DwarningAsError=true -s 131072 -j 1 -M 4096 \
    -o ".lake/build/lib/lean/$unit.olean" "$unit.lean" || exit 1
done
```

An earlier unsegmented reduction of the u8 pair exceeded 8 GiB. [Segments](Oath/Segments.lean)
proves that two consecutive runs compose, with the exact prefix environment
and remaining fuel. Each `decide +kernel` checks a segment, and a final proof
requires the bounds for the whole module. This also lets Lean share the
first 126 declarations and their witnesses between the two widths by
definitional equality. The scan shares the first 125, then checks the
iteration rule, the linked `visit` definition, progress for an arbitrary
flag array, the entry theorem and an admission witness. The loop bound and the
decreasing measure are part of the decoded object terms. None of these
steps uses `native_decide`. The declaration boundaries and fuel values
are checked claims in the proof
script. If the corpus changes, examine the change before updating them.

`remaining` shares the first 125 declarations, then checks the entry and
admission theorems. Expanding the 574-node entry proof with `Array.push`
can retain every array prefix during kernel reduction. `Segments.table_stack`
proves that a stack of expanded terms gives exactly the same result for
every input, including a forward reference in an unused node or an oversized
table. `Segments.extend_bindings` proves that building the prefix in slot
order gives the same environment, including opaque witnesses. `chainBindings`
then resumes the original checker with that prefix and the exact fuel left.

For the largest declarations in `remaining`, `midpoint`, `first` and the
relocated `double` graph, `Segments.theoremStep` lets the kernel check each
reified statement and proof against its table in separate reductions before
running `declare`. The declaration tick, aggregate bounds and checker are
unchanged. The `remaining` proof leaves 1,784,292 of 2,000,000 ticks.

For larger proofs, [ChunkReplay](ChunkReplay.lean) proposes two kinds
of intermediate results. The Lean kernel checks each by reduction:

- `readPart` passes the complete stack of expanded terms between groups
  of table nodes. The partition depends on lookup distances. `afterPart`
  and `finishParts` recover the original `table` result, including the
  size limit and checks on nodes unreachable from the root.
- [Chunks](Oath/Chunks.lean) can split synthesis at a lambda or
  application. Each cut fixes the environment, local context, recursion
  depth, head term, pending substitutions and exact fuel before and after.
  `Restricts` proves that every successful segmented run gives the same
  result and fuel in the original checker. The ordinary declaration
  comparison still runs. This machinery is confined to the reduction
  proofs; the standalone CLI takes no hints or cached judgments.

[MachineReplay](MachineReplay.lean) checks the first 202 declarations of
the supplied `equiv` graph. To reuse a prefix in a different artifact,
both its statements (including definitions) and its proof stream must
match. The [verification driver](Verify.lean) runs each replay unit in
a fresh process with the flags above. See [measurements](../docs/BENCHMARKS.md#reproduce-the-measurements)
for local elapsed times and peak resident memory.

The [small reversed diamond](Oath/Examples.lean) reduces by `decide +kernel`.
It checks the imported map `[0,2,1]`, a valid derivation, and refusals for
an unused sibling reference, an invalid dependency proof and an import
permutation that changes a citation's type.

The real `unsigned` graph has six modules. `capacity` and `halves`
both import `order`. `unsigned_edges` checks the literal edge lists.
After relocation, the six prefixes agree by definitional equality with
the midpoint reduction at declarations 6, 21, 45, 50, 55 and 82, including
every witness. `Segments.resume` and `Segments.afterBlock` recover
the individual runs at those exact fuel boundaries. `unsigned_graph_run`
proves that 1,881,624 of 2,000,000 ticks remain. The full graph also
passes the admissibility check. Replacing the first shared addition
proof by `Zero` preserves admissibility and fails `checkGraph`.

The [`double` graph under a pinned Oath](../docs/FROZEN.md) checks four modules:
the flattened machine library (202 declarations), the two specification
definitions, four private lemmas and the two bound root theorems. The
first 125 declarations and their proofs agree with `bridge` after
relocation. The rest are checked in segments through declaration 210.
`double_graph_run` leaves 1,666,005 of 2,000,000 ticks. With the
admissibility check, `double_graph_derivable` establishes derivability
of these actual tables. Blood separately checks their binding to the
selected function, specification and admission input.

`countdown` checks the flattened loop library followed by both entry
and admission, leaving 1,681,012 ticks. The six-module `repeated` and
eight-module `equiv` graphs leave 1,597,246 and 1,582,379 ticks. Each
graph proof checks admissibility and recovers the original run at every
module boundary, including the per-module allowance.

[ViewPrefix](ViewPrefix.lean), [ViewTrace](ViewTrace.lean) and
[ViewAccess](ViewAccess.lean) continue from the checked 219-declaration
loop prefix through declaration 394. [ViewReplay](ViewReplay.lean)
proves `checkGraph 2000000 viewPrefix = true`, with 1,076,825 ticks
left. This graph groups the `views` declarations into the three segments
used by linked callers: 202, 17 and 175 declarations. The compiled suite
also checks the original 25-module DAG and mutations of each of the five
proofs in its final module.

## Scalar BIR adequacy

With `--full-artifacts`, [ScalarReplay](ScalarReplay.lean), [LoopSemantics](LoopSemantics.lean)
and [CallSemantics](CallSemantics.lean) read eight complete `.bir` files
in `OATH_PROOFS` as literal lists of
octets. The kernel reduces the independent decoder and validator on those
bytes and the checked statement tables. The consumer supplies the
[specifications](Checks/Claims.lean), including the exact domain,
postcondition, interface and admission input. No instructions, successor
lists or guard sites come from the certificate.

| Theorem | Guarantee for the decoded entry | Admission witness |
|---|---|---|
| `remaining_semantics` | For `x,y < 256`, return `60-x-y` if `x+y ≤ 60`; deny exactly when `x+y > 60`. | `(0,0) → 60` |
| `midpoint_semantics` | For `lo,hi < 2^32`, return `⌊(lo+hi)/2⌋` satisfying all five `Mean` conjuncts if `lo < hi`; deny exactly when `hi ≤ lo`. | `(0,1) → 0` |
| `double_semantics` | For every natural `x ≤ 1000000`, `x` is representable and the nonnegative `i64` entry returns `2*x`. | `5 → 10` |
| `countdown_semantics` | For `x < 256`, return `0` when `x > 0`; deny exactly when `x = 0`. | `1 → 0` |
| `repeated_semantics` | For every natural `x ≤ 1000000`, the loop finishes normally with `2*x`. | `3 → 6` |
| `equiv_semantics` | `repeated` and `double` both finish normally with the same result `2*x` throughout the domain. | `3 → 6`, `5 → 10` |
| `recede_semantics` | For `x < 256`, return `1` when `x > 0`; deny exactly when `x = 0`. | `1 → 1` |
| `bisect_semantics` | For `x ≤ 1000000`, two recursive calls reconstruct `x` and the entry returns `2*x`. | `5 → 10` |
| `split_semantics` | For `x ≤ 1000000`, return `2*x` by projecting the second field of a recursive result. | `5 → 10` |
| `recursive_equiv_semantics` | Both recursive programs terminate with the same `2*x` throughout the domain. | Both `5 → 10` |

These closed theorems establish that an execution exists and that the
checked proof applies to the decoded program. The reusable argument has
four parts:

1. [Decode](Oath/BIR/Decode.lean) accepts a bounded v31 `Report` envelope
   with scalar types, ordered `i64` pairs or owned byte arrays. It checks frame
   boundaries, minimal integers, type and operand indices, register
   definitions (including uniqueness across all blocks), slot initialization
   and control flow. It visits both successors and checks each incoming
   environment at joins, including
   infeasible edges. Backward-numbered jumps in the midpoint are acyclic.
   Origin numbers refer to external source maps. The machine retains
   them for diagnostics on arithmetic faults and explicit traps.
2. The [machine](Oath/BIR/Machine.lean) steps through registers and slots.
   A failed checked instruction produces `trap`; a violated inference
   produces `proofGap`. A negative signed difference produces
   `outsideProfile` even with the inferred opcode. An invalid read or
   program counter can get `stuck`.
   Only a `RequiresViolation` terminator at depth zero in contract mode
   produces `denied`. The [symbolic walk](Oath/BIR/Symbolic.lean) creates
   a guard even for `NoWrap`, `NonZero` and `InRange`. [Simulation](Oath/BIR/Simulation.lean)
   proves that a reconstructed acyclic tree gives a finite execution on
   every assignment, with the same normal value, denial or fault. Loops
   and recursion need a successful finite witness. The mathematical
   `Run` combines the different faults; the machine preserves their kinds
   and instruction origins.
3. `checkModule_sound` or `checkGraph_sound` supplies an ordered derivation
   from the empty prefix. [Library](Oath/BIR/Library.lean) uses the actual
   bindings and `Model.sound` to interpret each checked root. The validator
   compares the expanded transparent bodies it needs at their relocated
   slots and the expanded statements of each implementation's two roots.
   Labels and private proof strategies play no part in those comparisons.
   [Canonical forms](Oath/BIR/Canonical.lean) interpret numbers, bits,
   pairs and identity paths. The [arithmetic](Oath/BIR/Arithmetic.lean),
   [signed](Oath/BIR/Signed.lean) and [denotation](Oath/BIR/Denotation.lean)
   lemmas give the meanings of quoted expressions, guards and runs.
   Multiplication uses the transparent product body, pinned at slot 127
   in the compact and signed libraries. For division by a positive literal
   and remainder by a positive expression the proof reads `advance`, `divmod`, `quotient` and
   `remainder` at slots 76–79, and
   uses `Nat.div_mod_unique` to identify the quotient and remainder.
   The unsigned division-by-two encoding keeps its `half` proof. The
   [contract and Oath lemmas](Oath/BIR/Claims.lean) recover `Correct`, `Total`,
   `Admitted`, `Mean` and `OnDomain` from their checked inhabitants.
4. [Contract.checkModule_adequate](Oath/BIR/Contract.lean) combines standalone
   acceptance and validation to give a normal return satisfying the
   postcondition inside the domain, exact denial outside it and concrete
   admission. [Frozen.checkGraph_adequate](Oath/BIR/Frozen.lean) also
   takes a proof of the meanings of the chosen transparent domain and
   result definitions (`double_interprets` for this graph). It requires
   representability and normal return throughout the domain and at the
   admission witness. Outside the domain it imposes no requirement. In both results
   [Completes](Oath/BIR/Adequacy.lean) includes a finite execution, absence
   of divergence and uniqueness against every competing execution.
   `Finishes.progress` applies to every reachable intermediate frame.

### Structured loops and substitution

The [decoder](Oath/BIR/Decode.lean) checks slot ownership on every
incoming edge, including any edge returning to an active ancestor.
[CFG validation](Oath/BIR/CFG.lean) assigns each such edge a distinct
non-entry header. Its unique preheader and single latch must jump to
that header. Removing all latch edges must leave an acyclic graph.
Each header must reach its latch and a return, and every path from
entry to the latch must pass through the header.

The backwards analysis collects reads before writes, including reads
after an exit. For several loops it propagates live slots across back
edges to a fixed point. An indexed store reads the old array to preserve
the other elements. Unmodified live parameters are captured. In ascending
slot order the remaining cells form a [typed state](Oath/BIR/State.lean)
of numbers, bits and byte functions. Multiple fields form a right-nested
product; the empty state uses zero. Only captures and live cells are
available at the header. Each transfer checks the field order and sorts
and evaluates every component in the same old state.

The [loop library interpretation](Oath/BIR/LoopLibrary.lean) pins the
relocated definitions from [loops.proof](../math/loops.proof). They start
at slot 202 in a contract and 204 after the Oath definitions. On an
admitted input the checked `Terminates` proof gives

```text
Σ k : Nat, Holds(normal(run(k))) ∧ P(value(run(k)))
```

`Model.sound` and canonical forms recover a natural `k` even from an
opaque proof. With zero visits left, the mathematical run yields `fault`
at the header. With `k+1`, the next visit can resume with `k`. Induction
on this count proves the
[denotation](Oath/BIR/Loop.lean) and [simulation](Oath/BIR/Simulation.lean)
of a successful run. `Exact` also requires denial of excluded inputs at
zero visits, before entering the header. The [common interface](Oath/BIR/Computation.lean)
recovers `Completes` without any gas parameter in the machine. Neither
the checker budget nor a producer's invariant or measure appears in this
execution guarantee.

For one scalar loop, `Loop.recover` still walks the entry and one
abstract visit separately. For several loops or an owned array,
[`Structured.recover`](Oath/BIR/Structured.lean) builds a `Path`.
An `enter` node starts a new iteration with the original `k`, a new
state and a continuation indexed by the loop plan and field types.
A `back` node can resume that visit or an enclosing one. Each resumption
uses the smaller count of its own loop. For instance, each candidate
in trial division gets a fresh allowance for its divisor loop.

[`Path.render_denotes`](Oath/BIR/StructuredDenotation.lean) relates
the nested `visits` terms to this computation, shifting the outer
continuations under both binders at each entry. The independent
[simulation](Oath/BIR/StructuredSimulation.lean) shows that each
installed continuation resumes at the corresponding machine header.
`Structured.executes` gives finite execution on a successful run.
This proof makes no assumption about the number of loop iterations
that a concrete evaluator can afford.

[Equiv.checkGraph_adequate](Oath/BIR/Equiv.lean) takes the meaning of the
consumer's `(D,S)`, acceptance of **one** combined graph and validation
of the two ordered envelopes against that graph. It checks both pairs of
relocated `entry` and `live` statements and the final `EqualRuns`. The
two visit counts are independent; a straight-line run is constant in
its count. The conclusion includes both decodes, both admissions and:

```text
∀ x, D(x) = true → x < 2^63 ∧ ∃ r,
  Completes left  .frozen (inputs x 0) (.normal r) ∧
  Completes right .frozen (inputs x 0) (.normal r) ∧ r = S(x)
```

The [concrete comparison](LoopSemantics.lean) uses `equiv.ogs` and
`equiv.ogp`. It needs no separate acceptance premise for `repeated.ogp`
or `double.ogp`. The final equality supplies both successful runs;
determinism identifies their common result with the specified value.

### Fixed-width operations

The [decoder](Oath/BIR/Decode.lean) distinguishes unsigned AND and OR,
checked shifts and shifts carrying `InRange`. Both counts must be less
than the operand width. The [machine](Oath/BIR/Machine.lean) uses `Nat`
bit operations, truncates a left shift to its result width, and reports
`shiftOutOfBounds` for an invalid checked count and `proofGap` for an
invalid inferred count. `IntTrunc` has a strictly narrower unsigned
destination. A `u64` bitcast back to `i64` leaves the profile if bit 63
is set.

[Words](Oath/BIR/Words.lean) constructs the transparent arithmetic terms
over the existing library. `power_denotes` and `narrow_denotes` recover
the power of two and reduction modulo that power. `fold_denotes` proves
that a `NatElim` taking one low bit from each operand per step denotes
the machine's AND or OR, for arbitrary widths and operands. `mask_test`
relates a zero test to `Nat.testBit`. `store_bit` computes the bit at
any byte and position after an OR update, including the other seven
positions in the modified byte. [Expression denotation](Oath/BIR/Denotation.lean)
and the simulation proofs use these interpretations with the independent
guards. The checker signature and library pins stay unchanged.

### Owned arrays and prime counting

The [machine](Oath/BIR/Machine.lean) represents `[u8; N]` by its length
and a function `a : Nat → Nat`. Repetition creates a constant function.
A write at `i` replaces only that observation: `load_store_same` gives
the new byte at `i` and `load_store_other` gives the old byte at every
`j ≠ i`. Both laws pass `#print axioms` with no dependencies on axioms.
The [loop proof](Oath/BIR/StructuredDenotation.lean) uses Lean's `funext`
for substitutions on environments of syntax terms. Array updates and
framing require only the two pointwise laws.

- [`Structured.index_sound` and `memory_sound`](Oath/BIR/Memory.lean)
  connect a successful guard to a concrete load or store. The machine
  distinguishes a checked bounds trap from a failed inference. For
  `IndexMax m` it checks `i ≤ m` before testing `i < N`.
- [`ReadsBytes`](Oath/BIR/State.lean) relates a quoted array `z` to
  `a` by the denotation of `z i` for each natural `i`. The
  [denotation proof](Oath/BIR/Denotation.lean) handles `get`, `fill`
  and `put` together with scalar expressions. A write renders as
  `λ j. Choose Nat (same j i) v (z j)`. Large array sizes use transparent
  binary numerals.
- A variable remainder contributes the guard `0 < d` for both
  `IntRemChecked` and `IntRemNonZero`. The quoted remainder has a
  total interpretation even at zero. The guard prevents that case
  from yielding a successful run. On the machine, zero gives a trap
  for the checked instruction and a proof gap for the inferred one.

[`Checks.Primes`](Checks/PrimeSpec.lean) specifies a composite by an
ordered pair of factors in `2..t`. `pairs_iff` identifies the bounded
search with this existential. `recurrence` and `count_denotes` relate
the transparent count to the number of primes through `n`. With
`interprets`, `adequate` specializes the universal Oath theorem to
any target and inclusive upper bound using those definitions.

The [compiled checks](Checks/PrimeTests.lean) supply the remaining
premises on the actual tables and bytes. They recover headers `1,5`
for [trial division](../examples/primes/trial.blood) through 10,000,000
and `15,1,8` for the [sieve](../examples/primes/sieve.blood) through
1,000,000. All three byte-sieve headers carry the 1,000,001-byte array.
The [packed sieve](../examples/primes/packed.blood) has headers `5,12`,
both carrying the 625,000-byte array, count and candidate. Only the
inner loop carries the multiple. Block 14 loads through register 48
with a checked bound, combines the byte with a mask and stores through
register 44 with its own inferred bound. `Checks.Primes.substitution`
specializes the ordered comparison to the full domain. Tests reject
reversed programs, exchanged domains, altered admission witnesses and
changed definitions. For each solver the machine agrees with the
reference on 16 inputs through 100. The symbolic checks use the same
inputs except for 100 on the packed solver: recomputing prior reads
in nested updates makes that observation expensive.

[`Frozen.checkGraph_refutes`](Oath/BIR/Counter.lean) combines a checked
pointwise graph, the specification interpretation and a validated
machine observation. A trap needs an in-domain input; a wrong return
also needs a proof of the expected answer. `Checks.Primes.refuted` and
`mask_refuted` specialize this to the wrong stride at 6 (3 expected,
4 observed) and wrong mask at 9 (4 expected, 5 observed). No positive
graph accepted by the checker can validate for those bytes under
the respective Oath. The [OCV2 tests](Checks/Counter.lean)
check the typed record, the proof and the observation separately.

### Direct calls and recursion

The [decoder](Oath/BIR/Decode.lean) resolves destinations and arguments
against all signatures in the envelope. It checks the ordered direct
callee rows, function reachability and acyclicity after deleting at most
one direct self edge. Tuple construction has two `i64` inputs. Projection
must agree with the ownership record on the slot, destination, field
number and type. Ownership joins with a `Maybe` slot are recomputed
from predecessors; reads require definite initialization.

The [machine](Oath/BIR/Machine.lean) pushes a caller's function ID, frame
and destination at a call. A return writes a word or ordered pair into
that destination and advances the caller. A `RequiresViolation` at
positive stack depth always traps. The only possible exclusion is at
the outer contract entry. The step relation has no depth allowance.

[Calls](Oath/BIR/Calls.lean) walks the entry and the recursive definition
independently. Other calls execute symbolically in fresh frames. At a
call to the recursive definition, its continuation gains two indices for
the result (one unused for a word). Earlier inputs and saved sibling
results move up by two. [Simulation](Oath/BIR/CallSimulation.lean) proves
that this walk is valid with an arbitrary suffix of suspended callers.
Induction on a successful depth supplies a finite machine execution.
Both siblings may use the same smaller allowance; the first must return
before the second runs.

[CallLibrary](Oath/BIR/CallLibrary.lean) checks the operational definitions
in the relocated `recursion` module. [CallDenotation](Oath/BIR/CallDenotation.lean)
proves substitution under each result binder and identifies the quoted
family at every natural depth. The existential witness from `entry`
or `live` therefore applies to the actual call stack. The invariant,
relation and decreasing measure used by a producer are absent from this
argument.

[CallReplay](CallReplay.lean) and [PairReplay](PairReplay.lean) check the
two individual graphs and the combined graph with shared prefixes.
[LinkReplay](LinkReplay.lean) splits validation into the two `linkRun`
equalities, ordered dependencies, library checks, root pairs and final
equality. The kernel checks the proposed program and paths against the
literal bytes. `recursive_equiv_semantics` depends on the combined
graph alone for its proof tables.

### Supported scalar subset

The decoder bounds envelopes at 65,536 bytes, registers at 256, slots
and blocks at 64 each, instructions per block at 128 and expanded block
visits at 256. Reconstruction permits 128 steps per path within each
walk and arithmetic expression depth up to 10. Exhaustion refuses
validation. The [decoder](Oath/BIR/Decode.lean#L638-L642) permits literals
above 64 for programs returning `i64`, using owned arrays or containing
word operations. These literals use compact binary terms. The profile
includes copies, unprojected loads, stores and takes, unsigned widening,
narrowing to unsigned words, guarded `i64`/`u64`
bitcasts, addition, subtraction, multiplication, division by a positive
literal, guarded remainder, unsigned AND, OR and shifts, equality and order tests.
Internal values include unit and Boolean. A contract entry takes one or
two equal-width unsigned words (`u8` through `u64`, at most 64 input bits
total) and returns that width. Scalar Oath entries use one nonnegative `i64`
input and an `i64` result. Admission witness literals are at most 64. The validator
supports acyclic scalar control flow, up to eight structured loop headers
or one directly recursive function with unary word arguments and acyclic helpers.
The call profile permits at most 32 functions and 2,048 leaves per walk.
The owned profile permits one function, fixed `[u8; N]` locals with
`N ≤ 1,048,576`, a repeat initializer installed at most once per register
and a single `u64` index per access. Array arguments and returns,
whole-array copies, mutual recursion, mixing loops with calls, wrapping
arithmetic, negative results and general ownership effects lie outside this profile.

### Immutable views and calls

[SliceDecode](Oath/BIR/SliceDecode.lean) reads a separate v31 `Library`
envelope. A definition ID selects a scalar body; the list of physical
frames need not be in ID order. The selected entry is 0. The decoder
checks the covered definitions, reference and name tables, ordinary
ownership, signatures, projected loads, call operands and frame boundaries.
Only read-only `[u32]` and `[u32;N]` parameters, `u32` and `u64` words
and local scalar state are available to the caller. A positive proof
can include one direct `(u32,u32) → u32` scalar leaf.

The [machine](Oath/BIR/Slice.lean) keeps a list of words for each view
parameter, separate from the numeric register and slot maps. The list
starts at the caller's offset. There is no operation on a view address.
`load_word` characterizes a successful lookup. `maximum_first` checks
`IndexMax` before length. An invalid maximum or missing element under
`Proved` yields `proofGap`; a failed ordinary bounds check traps.
`narrow_iff` proves that truncation modulo `2^32` preserves a natural
exactly when it fits. A scalar call suspends the caller and runs the
selected body on the contract machine. `return_to_caller` installs a
normal result; `denial_blames_caller` converts a denial to a trap at
the call site.

The main steps in the proof are:

1. [Symbolic reconstruction](Oath/BIR/SliceSymbolic.lean) binds a read
   or invocation before its continuation, including when the result
   is unused. [Simulation](Oath/BIR/SliceSimulation.lean) relates this
   computation to the unfueled machine. A visit bound suffices for a
   finite execution; exhaustion never supplies a successful run.
2. [Library interpretation](Oath/BIR/SliceLibrary.lean) and
   [denotation](Oath/BIR/SliceDenotation.lean) connect the checked terms
   to represented arguments, reads, casts and control flow.
   [Callee validation](Oath/BIR/SliceLeaf.lean) reconstructs the scalar
   run and checks the relocated `entry`, `live` and transparent `leafCode`.
   `Callee.covered` obtains the actual `Mean` guarantee for any represented
   pair with `lo < hi`.
3. [Spec.Interprets](Oath/BIR/SliceSpec.lean) gives independent meanings
   to the four chosen transparent observations. With that premise,
   `checkGraph` and `validate`, [adequacy](Oath/BIR/SliceAdequacy.lean)
   gives a decode, the verified leaf if present, a normal return for
   every represented input in the safety domain and an admission witness
   satisfying the exactness condition. Every result meets its bound;
   exactness is conditional.
4. [Substitution](Oath/BIR/SliceEquiv.lean) checks both closed roots
   in the same graph, the caller contexts modulo leaf ID and the final
   ordered `EqualRuns`. Its conclusion includes a common return on
   **every** safe input. [Refutation](Oath/BIR/SliceCounter.lean) instead
   uses `validateCounter`, the pointwise graph and an actual machine
   observation. `checkGraph_refutes` rules out any accepted positive
   graph validating for those bytes and that specification.

The [search interpretation](Checks/Search.lean) proves that the sortedness
test expresses `List.Pairwise (· ≤ ·)` starting at zero. It interprets
the linear reference as the length of `takeWhile` with `< key` or `≤ key`.
The [consumer tests](Checks/SearchTests.lean) check each actual caller,
the original `midpoint_u32` proof tables after relocation, both substitutions
and three refutations. They include unsorted inputs where the linear and
binary answers differ.

The [first-difference interpretation](Checks/Difference.lean) proves that
the common-prefix length is the first unequal index or the shorter length.
Only that shorter length must fit `u32`. The [tests](Checks/DifferenceTests.lean)
check the two concrete programs, the OCV3 mismatch, and 121 pairs of
lists, including exhaustion one visit before the correct result. These
example-specific theorems are conditional on checker and validator success.
The tests discharge those conditions by compiled execution. They are
separate from the universal `nanoda` export.

### Applying the bridge to another program

For a contract in this subset, supply a `Contract`
with the linked entry name, word type, domain, optional source-definedness
test, postcondition, admission witness, library encoding and arity. In the domain
and definedness tests, input indices start at `0`. In a predicate
postcondition, `0` denotes the result and input indices start at `1`.
The two premises of
`Contract.checkModule_adequate` are `checkModule fuel m ps = true` and
`c.validate bytes m = true` for that same statement table `m`. The first
checks the proofs; the second ties the statements to the consumer's choice
and to the machine. The concrete examples in [ScalarReplay](ScalarReplay.lean)
discharge both premises by kernel reduction.

For a verified substitution, keep the example-specific files in the
consumer project. The current [graph layout](Oath/BIR/Frozen.lean)
requires the 202-declaration `machine` module, a `spec` module with
exactly the domain and function definitions, then the 17-declaration
`loops` module. If either side recurses, the 21-declaration `recursion`
module follows. Each implementation root contains only `entry` and `live`;
put private lemmas in imports.

1. Use [`--emit-bir`](../docs/BRIDGE.md#independent-scalar-validation)
   for each implementation. Create the [ordered comparison](../docs/FROZEN.md#check-a-substitution)
   as `equiv.ogs` and `equiv.ogp`. Point `OATH_PROOFS` at the directory
   containing these files and the two envelopes.
2. With the built `Oath` library on `LEAN_PATH`, compile `Replay`,
   `ChunkReplay` and `MachineReplay` into the consumer's build directory.
   The last unit reads the machine library from this comparison.
3. Use `oathGraph% "equiv"` and `oathBir% "name"` in the consumer's
   Lean modules. Prove `checkGraph` for the whole graph. The
   [comparison replay](LoopReplay.lean) illustrates how to split the
   computation into declarations and recover every module boundary.
4. Choose `Oath.BIR.Equiv` independently, including both names and
   admission witnesses. Prove `claim.left.Interprets D S` for the shared
   mathematical specification and reduce `claim.validate left right graph`
   to `true`. Apply `claim.checkGraph_adequate` as in
   [equiv_adequate](LoopSemantics.lean). A changed proof may need new
   reduction boundaries and fuel counts even when the specification
   and programs stay fixed.

### Fault controls

The [scalar](../oath/translation_tests.blood), [owned](../oath/owned_fault_tests.blood),
[word](../oath/word_fault_tests.blood) and [immutable](../oath/view_fault_tests.blood)
tests exercise [22 deliberately incorrect translations](../docs/BRIDGE.md#translator-faults).
For each, compiled tests require standalone acceptance, a positive match for
the intended corruption, independent validation failure and a concrete
disagreement. [Refusal](Refusal.lean) proves the corresponding refusals
universally in the candidate proof. It uses short machine observations
and the general adequacy results, independently of any large reduction
showing acceptance of a particular faulty proof.

The optional scalar reductions go further for six concrete controls.
The omitted guard case keeps the actual `double` graph dependencies and
replaces just the root tables. The native test checks the [fixture](Checks/guard-fault.hex)
with normalized labels. [Lean](Checks/Translator.lean) restores the
labels from the current graph and the [test writer](Checks/Graph.lean)
recomputes the identities and checksums for both standalone CLIs.
`guard_fault_refused` proves standalone acceptance, the missing guard, independent
rejection and the differing computation at `2^62`. That overflow lies
outside the pinned domain. `branch_fault_refused` proves that swapping
the entry successors denies the midpoint admission witness and rules out
validation of **any** accepted module for the altered envelope.

Four more proofs in [FaultReplay](FaultReplay.lean) and
[CallFaults](CallFaults.lean) demonstrate disagreements inside their
selected domains. All four test graphs pass standalone Check with
fresh integrity fields. Lean checks the exact altered roots and proves
that **every** accepted graph must fail validation for the given
specification and envelope:

- `mul_fault_refused`: repack the checked addition as multiplication and
  drop its product guard. At `2^32` the altered run returns `2^64`, while
  the machine traps on overflow at origin 0.
- `back_fault_refused`: keep both guards in `repeated` and pass the old
  accumulator to the continuation. At 1 the altered run returns 0 after
  two visits. The actual machine returns 2.
- `rise_fault_refused`: omit the guard on addition to a recursive result.
  At `2^63-1` the faulty run gives `2^63`; the machine traps at origin 8.
- `field_fault_refused`: switch the projected component of a returned
  pair. At 5 the faulty run gives 1; the machine returns 2.

The two [immutable controls](Checks/Immutable.lean) erase a discarded
load and substitute a different verified helper. On an empty input the
real load traps at origin 1. On `[0]` the real caller returns 0. Both
faulty computations predict 1 and both agree with the program at the
admission witness. `Refusal.read_refused` and `Refusal.call_refused`
exclude all accepted graphs for the respective bad bindings.

The [six owned controls](Checks/Owned.lean) share two envelopes.
For `cells`, removing the remainder, store or load guard hides a trap
at 0, 4 or 2 respectively. Changing the write index at 1 predicts 1
where the machine returns 0. Reading the old state at 3 predicts 0
where it returns 1. For `nest`, resetting the array on inner-loop exit
predicts 0 at 1, while the machine returns 1. The kernel checks these
observations and universal refusals in both modes. Compiled tests also
exercise the inferred opcodes and refuse to interpret an inferred gap
as a checked trap.

For the [eight word cases](Checks/WordCases.lean), `Refusal.WordRefusal`
includes reconstruction of the actual run, the machine outcome, both
symbolic observations, their disagreement and two universal refusals.
Every envelope decoding to that program rules out validation of any
accepted graph for the selected point. Every `faultMatches` success also
implies validation failure by the changed entry. The [compiled suite](Checks/Words.lean)
decodes the literal fixtures, checks the faulty pairs, tests one step
short and exercises all 65,536 byte pairs at each opcode and shift mode.
It also tests wider words, malformed type tags and guards at the first
invalid count. [WordReplay](WordReplay.lean) adds kernel proofs of the
eight literal decoder equations. The faulty graph checks stay compiled.

[Executable controls](Checks/Scalar.lean) check every truncated prefix of
each envelope, malformed ownership and CFGs, changed specifications and
definitions, checked traps versus inference gaps, and all 65,536 byte
pairs for `remaining` (1,891 admitted). [Loop tests](Checks/Loops.lean)
cover all 256 `countdown` inputs, malformed cuts, simultaneous mixed
transfers, stale state, nonprogress, and standalone-accepted substitutions with
unrelated admissions, a different equality or β-expanded library bodies.
[Call tests](Checks/Calls.lean) cover every `recede` input, nested
preconditions, signed differences, sibling values, tuple ownership,
remainder, depth exhaustion, library bodies and substitution roles.
These tests supplement the universal theorems.

## Independent kernel check

The Linux release of Lean 4.37.1 includes `leanexport` and the Rust
checker [nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.31. CI pins
both binaries by SHA-256 inside the pinned toolchain. `--external` runs
[External.lean](External.lean) after a clean build. It exports the 221
theorems named in `Audit.lean` and 29 from `Refusal.lean`.
`--full-artifacts` adds the 32 from
`KernelReplay.lean`, 12 from `ScalarReplay.lean`, five from `LoopReplay.lean`,
nine from `LoopSemantics.lean`, four from `FaultReplay.lean`, 16 from
the five recursion units, `views_graph_checked` from `ViewReplay.lean`
and eight byte-level checks from `WordReplay.lean`. The export
includes their types, proof bodies and transitive dependencies, including those
from Lean's library. The checker starts without the project's imported
environment.

The driver requires `nanoda` to find every named theorem. In the
[local 0.5.0 run](../docs/PROGRESS.md#tested), withholding `Classical.choice`
produced the required rejection. With only `propext`, `Classical.choice`
and `Quot.sound` allowed, `nanoda` checked **250 theorem roots** and their
dependencies (7,809 declarations) by default. The [full run](../docs/PROGRESS.md#tested)
checked **337 theorem roots** and their dependencies (9,025 declarations).
See the [kernel replay measurements](../docs/BENCHMARKS.md#kernel-replay)
for the resource limits and observed peaks.

Supplying a proof directory enables compiled artifact checks without
changing the default export. This cross-check still depends on the
exporter identifying the right terms and on the checking binaries.
It adds no dependencies to the standalone replayer.

## Test correspondence

The [rules](../kernel/RULES.md) and the two implementations use the
following conventions. The links point to the parts to compare when
changing a rule.

| Blood | Lean | Agreement to check |
| --- | --- | --- |
| [terms](../kernel/core/terms.blood), [signature](../kernel/core/signature.blood) | [Syntax](Oath/Syntax.lean), [Module](Oath/Module.lean) | Tags in wire order, `True`/`False` called `yes`/`no` in Lean. Motives for Nat, Vector and based Id target `U 0`; Bool and List have separate `U 0` and `U 1` constants. `Second` depends on `First`. |
| [load and infer](../kernel/core/check.blood) | [Module](Oath/Module.lean), [Infer](Oath/Infer.lean) | Every child precedes its parent, including in unused nodes. Synthesize only from the last node. Reverse local lookup and lift by `index + 1`; check both sorts for Π, use their maximum. Check a λ's domain and infer its body. Expose a Π before comparing the argument. |
| [rewrite](../kernel/core/convert.blood) | [Rewrite](Oath/Rewrite.lean) | Blood stores arguments in application order, Lean in reverse order. Protect locals, lift each selected replacement under crossed binders and lower outer indices by the batch length. Absolute globals never shift. |
| [weak and reduce](../kernel/core/convert.blood) | [Weak](Oath/Weak.lean), [Reduction](Oath/Reduction.lean) | β and transparent δ, then constructor computation at exact arity. Use the `Cons` predecessor and tail, leave the eliminator's parameter intact, preserve the motive level. Constructor parameters ignored in computation are constrained during typing. |
| [identical and equal](../kernel/core/convert.blood) | [Equal](Oath/Equal.lean) | Compare syntax, try common-callee congruence, fall back on head reduction after a mismatch. Exhaustion aborts even a speculative comparison. Neither function nor pair η is available. |
| [module](../kernel/core/module.blood), [certificate](../kernel/core/certificate.blood) | [Module](Oath/Module.lean), [Frame](Oath/Frame.lean) | Aggregate budget includes statements, definitions and proofs. The proof stream is ordered. Expose a slot only after checking type formation and inhabitance in the preceding prefix. |
| [graph](../kernel/core/graph.blood), [graph framing](../proof/graph.blood) | [Graph](Oath/Graph.lean), [GraphFrame](Oath/GraphFrame.lean) | Derive visibility from dependency order. Check every module once, verify nested identities, and return unused module allowance to the graph balance. |

Blood compares some arena indices directly and truncates scratch space.
Lean represents the same syntax with immutable terms, ticks once per
declaration as well as during traversal, and uses a separate recursion
bound per operation. In particular a chain of head reductions consumes
Lean recursion depth while Blood can iterate at one depth. Both can
refuse a derivable input. The tests below compare outcomes on a fixed
corpus; no implementation equivalence theorem is assumed.

The [test writer](Checks/Runner.lean) constructs OCS/OCP bytes independently
of the reader. Both CLIs get the same files, including damaged checksums and
freshly reframed mutations. The harness checks exit code, verdict and refusal
stage, then requires byte-for-byte round trips for every decoded pair.
The [suite](Tests.lean) checks exact Lean fuel and one less for each genuine
pair, including `index`. For `counter_index` it also requires acceptance
at 1,100,000 ticks and limits measured cost to 976,000. The three
`counter_*` modules contain valid
refutations. For each of the 13 mistaken claims the suite cites the earlier
observation as its proposed proof, recomputes both digests, requires a
conversion mismatch with fuel left, and checks rejection by both CLIs.

| Blood tests in [`kernel/core`](../kernel/core) | Lean counterpart |
| --- | --- |
| `adversarial_tests` | `rawTests`: both Π maxima, Σ and Id formation, Boolean and list branches at both levels, based J, large Nat/Vec motives, sharing across domains and depths, all seven invalid edges plus index 128 in all three table roles. |
| `computation_tests` | [Computation](Checks/Computation.lean): predecessor and recursive result, head/tail/recursive list fields, vector step indices and seventh application, large eliminations, projections and substitution across two dependent binders. |
| `spine_tests` | [Computation](Checks/Computation.lean): open arguments at arities 1, 2, 6, 7, 8, 12, 16 and 17, lifting and cutoff, partial and extra applications, dependent arguments, intervening computation, opacity and exact fuel. A discarded `walk(capacity(16))` stays unevaluated but must type-check. |
| `conversion_tests` | [Conversion](Checks/Conversion.lean): the same 128 generated pairs at seed 27483. Check the digest of all 1,833 draws, infer both types, compare optimized and uncached descent, then replay each as a closed equality. There are 65 matches and 63 mismatches. |
| `framing_tests` | [Framing](Checks/Framing.lean): minimal encodings, overlong fields, truncations, malformed tags, checksums, all 256 byte values in both identifier positions, UTF-8, duplicates, maximum length and full transparent prefix with β/δ. |
| `module_tests` | Ordered witnesses, transparent and opaque aliases, equivalent but changed goals, proof count, 512 declarations, mixed prefix with exactly 32,762 proof nodes and one more. |
| `check_tests` | All 25 signatures, universes through explicit `U 31`, scope, self-application, capture, depth, gas and dependent projections. Blood's arena rollback and peak live nodes are specific to its implementation. |
| `graph_tests`, [graph budget tests](../integration/graph_budget_tests.blood) | [Graph](Checks/Graph.lean): independent writer, repaired nested frames, reversed imports, sibling slots, cross-module witness shifts, indirect opaque `Nat` witnesses `0` and `1`, and graph resource limits. |

The Blood 0.0.23 conversion test and its Lean counterpart agree on all
1,833 draws. Their byte sequence has SHA-256
`77647ecc4353f95f68d2d41bc91a711df1204e5da42f35f3021f86f7b9a2263a`.
The 18 mathematical pairs still match the 0.2.0 checksums byte for byte.
All ten mathematical graphs match the [graph checksums](../integration/graphs.sha256).
The 20 BIR files carried forward from Blood Oath 0.4.2 are byte-identical.
The linked pairs carry new program identities in their `entry_`,
`live_` and `equiv_` labels. The same kernel reduction scripts check the new tables.

The two midpoint modules each have 128 declarations with 83 proofs.
Their measured Lean costs are 159,716 and 162,836 ticks respectively.
`remaining` has 127 declarations, 82 proofs and costs 215,708 ticks.
The scan has 150 declarations, 95 proofs and costs 180,806 ticks.
The [scalar countdown](../examples/countdown.proof) has 221 declarations,
158 proofs and costs 318,988 ticks. The [recursive contract](../examples/recede.proof)
has 242 declarations, 166 proofs and costs 567,732 ticks.
`index` (282 declarations, 169 proofs, 895,940 ticks) and `counter_index`
(289 declarations, 171 proofs, 928,867 ticks) are checked by the standalone
executable and differential tests. Both are outside the 13 literal kernel
reductions. See [measurements](../docs/BENCHMARKS.md) for Blood costs
and the [optional circuit tests](../prover/README.md#measured-limits)
for examples where the checkers exhaust fuel at different sizes.

### Graph replay

The ten mathematical graphs and 17 linked graphs run through both
compiled checkers. These are deterministic counts from `blood-oath proof
bench math/NAME.proof --dag --json`, the [linked reports](../docs/FROZEN.md#check-a-substitution)
for the implementations and comparisons, and [graphCorpus](Checks/Graph.lean). Conversion is included
in Blood fuel.

| Root | Modules | Declarations | Nodes | Blood fuel | Conversion | Peak Blood nodes | Lean fuel |
|---|---:|---:|---:|---:|---:|---:|---:|
| `unsigned` | 6 | 82 | 4,846 | 109,121 | 97,899 | 2,250 | 118,376 |
| `mergesort` | 8 | 107 | 9,137 | 214,233 | 190,901 | 4,839 | 219,544 |
| `index` | 22 | 282 | 28,595 | 861,564 | 778,892 | 11,615 | 895,940 |
| `examples` | 23 | 291 | 28,959 | 870,736 | 787,198 | 11,615 | 905,541 |
| `combined` | 27 | 365 | 33,502 | 961,066 | 867,436 | 11,615 | 1,003,600 |
| `compute` | 14 | 169 | 18,574 | 852,466 | 637,682 | 5,951 | 1,079,494 |
| `transfer` | 16 | 230 | 15,524 | 299,053 | 262,483 | 5,265 | 320,650 |
| `views` | 25 | 394 | 33,924 | 873,570 | 777,050 | 11,464 | 923,175 |
| `primes` | 15 | 235 | 17,610 | 437,839 | 383,781 | 5,277 | 475,342 |
| `words` | 15 | 235 | 17,272 | 380,525 | 337,593 | 5,552 | 407,692 |
| `double` | 4 | 210 | 14,785 | 301,762 | 258,592 | 4,686 | 333,995 |
| `repeated` | 6 | 236 | 16,867 | 366,407 | 317,431 | 5,830 | 402,754 |
| `equiv` | 8 | 239 | 17,409 | 379,502 | 328,196 | 5,830 | 417,621 |
| `bisect` | 8 | 265 | 18,633 | 406,394 | 356,232 | 6,644 | 444,367 |
| `split` | 8 | 267 | 18,653 | 422,157 | 371,901 | 6,680 | 458,461 |
| `bisect-split` | 11 | 280 | 20,317 | 498,173 | 443,591 | 7,421 | 539,899 |
| `trial` | 9 | 304 | 25,332 | 1,013,737 | 894,417 | 9,042 | 1,130,608 |
| `sieve` | 12 | 342 | 30,161 | 1,089,941 | 945,635 | 10,803 | 1,223,090 |
| `packed` | 17 | 416 | 40,983 | 2,230,945 | 1,980,679 | 16,591 | 2,499,609 |
| `trial-packed` | 21 | 443 | 45,201 | 2,673,657 | 2,401,539 | 17,721 | 2,968,067 |
| `lower` | 10 | 440 | 42,451 | 1,340,937 | 1,200,953 | 15,461 | 1,431,431 |
| `lower_alt` | 10 | 440 | 42,275 | 1,334,933 | 1,196,387 | 15,461 | 1,425,064 |
| `lower_swap` | 13 | 447 | 44,159 | 1,387,621 | 1,242,317 | 16,167 | 1,480,384 |
| `upper` | 10 | 440 | 42,451 | 1,336,419 | 1,196,435 | 15,429 | 1,424,159 |
| `upper_alt` | 10 | 440 | 42,275 | 1,330,415 | 1,191,869 | 15,429 | 1,417,792 |
| `upper_swap` | 13 | 447 | 44,159 | 1,383,103 | 1,237,799 | 16,167 | 1,473,112 |
| `first_diff` | 6 | 415 | 37,096 | 1,045,589 | 929,699 | 13,014 | 1,117,087 |

For each pair the tests check exact Lean fuel, fail one tick below it and
reject an ill-typed imported proof with all integrity fields recomputed.
The tests also replace `squares_million`, the private bound `sum_ok`,
the loop induction and substitution proofs, each linked entry and
admission, and the final equality with `Zero`, recomputing every integrity
field. Both checkers reject each mutation at the affected declaration.
The prime and word tests target 49 proofs: five in `primes`, five in
`trial`, ten in `sieve`, eight in `words`, 16 in `packed` and five in
`trial-packed`. They cover both write laws, the skip rule, bit positions,
shift bounds, loop progress and both sides of the comparison. The
three-module graph in `stride.ocv` costs 417,306 Lean ticks, and the
five-module graph in `mask.ocv` costs 537,609. Each fails one tick below.
With `--full-artifacts`, `unsigned` and `double` also have literal graph reductions in
`KernelReplay.lean`, `repeated` and `equiv` in `LoopReplay.lean`, and
`bisect`, `split` and `bisect-split` in `CallReplay.lean` and `PairReplay.lean`.
The [million-input computation](../math/compute.proof) uses compiled replay.
The separate reversed diamond is a synthetic example.

Lean checks the 65,536-node limit for the serialized terms live at each
declaration: start with 180 signature nodes, add each statement and body,
then drop opaque bodies from the count. The formal environment retains
their witnesses for the consistency proof. Lean uses immutable terms for
synthesis and conversion; this count excludes their scratch allocations.
Blood measures and limits its actual term arena, including scratch.
Neither count bounds the whole process's heap or resident memory.

## Boundary

The checker theorems concern decoded tables. File identification,
certificate framing, hashes and reification lie outside the proofs.
The execution theorems include decoding the literal BIR octets and executing
the resulting machine. They do not prove equivalence of this v31 model
to Blood's codec, evaluator or runtime. Running the CLI also relies on
the Lean compiler and runtime. The Lean algorithm uses its own gas
counter and recursion bounds. Sound acceptance
leaves conversion completeness, identical resource refusals, Blood arena
operations and implementation equivalence open. A refusal alone gives no
refutation. Blood source replay additionally relies on lowering, contract
matching and the BIR translator. The separate BIR theorems use their
own reconstruction. Lean does not reconstruct a source subject, approve
an Oath hash, relate source spans to BIR origins or verify LLVM or WASM output.
Checking the graph extracted from an OCV2 or OCV3 record establishes the
mathematical pointwise statements. The [independent validation](Checks/Counter.lean)
also checks the chosen point and failure against decoded `Report` or
`Library` bytes respectively. [Blood's counterexample replay](../kernel/RULES.md#scalar-oath-counterexamples)
remains responsible for the implementation digest and source locations.
