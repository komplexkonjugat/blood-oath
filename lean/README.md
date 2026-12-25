# Independent certification of `oath.core`

Blood Oath 0.2.3 uses Lean 4.37.1 and its standard library in this
standalone project. The
[toolchain](lean-toolchain) and [CI archive](../.github/workflows/lean.yml)
are pinned. There are no package dependencies. The ordinary Blood Oath
build, tests and verifier work without Lean.

From `lean/`, run the clean build, axiom audit and standalone tests:

```sh
lean --run Verify.lean
```

For just the executable and a single replay:

```sh
lake build
.lake/build/bin/oath-replay /path/to/midpoint_u32.ocs /path/to/midpoint_u32.ocp
```

The verifier takes an independently selected statement file and a proof file.
Exit 0 means the decoded module passed `checkModule`; 1 means rejection;
2 means a usage or file error. `--fuel N` after the two paths can lower
the shared budget of 2,000,000. Zero always refuses. The executable needs
neither Blood nor an external hash program or proof server.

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

Omit the executable path to run without Blood. Omit `--external` to skip
the second Lean kernel. The [driver](Verify.lean)
starts each standalone replay with an empty inherited environment and an
unusable program search path. It checks all 21 pairs and repeats them at
zero fuel. Only the optional last argument starts a separate Blood checker
for each differential test. The [workflow](../.github/workflows/lean.yml)
uses Blood 0.0.22 to generate the corpus, verifies the archive, compares
the mathematical pairs to [pinned hashes](../integration/proofs.sha256)
and checks the compiler-specific `proofs/LINKED.sha256` manifest.

The local 0.2.3 run compared **1,256** pairs, including 13 matching-digest
forgeries. The audit covered **1,254** declarations in the imported Oath
modules, with **43** named formal results and **22** additional reports
for kernel replay. The only dependencies reported as axioms were
`propext`, `Classical.choice` and `Quot.sound` in Lean. The Oath modules
themselves contain no axiom declaration.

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
  the resulting slot and evidence counts). Successful operations carry
  erased derivations. `checkModule_sound fuel m proofs` proves that a
  `true` result implies `ModuleDerivable m proofs`. [The corollary](Oath.lean)
  supplies a consistent environment for the exact module and every prefix.
  `Derives.no_contradiction` excludes even a declaration whose type converts
  to the contradictory identity. `Red.opaqueSlot` shows that an opaque global
  stays stuck; `opaque_ne_rigid` separates it from rigid heads.

[Audit.lean](Audit.lean) prints the headline dependencies and checks every
declaration of the imported Oath formalization, including private lemmas.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The audit
fails on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` or any other
axiom. [Examples](Oath/Examples.lean) include kernel-computed acceptance,
opaque unfolding refusal, an unused cyclic edge, a wrong vector index and
an ill-typed unchosen Boolean branch.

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

`KernelReplay.lean` reifies the decoded tables as literals. For each of
`paths`, `flags`, `halves`, `unsigned`, `execution`, `bridge`, `midpoint`,
`midpoint_u32`, `iteration` and `first` (named `scan` here) it proves
`checkModule … = true` and applies
`checkModule_sound` to obtain `ModuleDerivable`. It also proves rejection
of a bad reference in `flags`. These theorems have a separate failing axiom
audit. To repeat just this part after `lake build`:

```sh
export OATH_PROOFS=/path/to/blood-oath/proofs
lake env lean -DwarningAsError=true -s 131072 -j 1 -M 8192 KernelReplay.lean
```

An earlier unsegmented reduction of the u8 pair exceeded 8 GiB. [Segments](Oath/Segments.lean)
proves that two consecutive runs compose, with the exact prefix environment
and remaining fuel. Each `decide +kernel` checks a segment, and a final proof
requires the bounds for the whole module. This also lets Lean share the
first 126 declarations and their witnesses between the two widths by
definitional equality. The scan shares the first 125, then checks the
iteration rule, the linked `visit` definition, progress for an arbitrary
flag array, the entry theorem and a witness. The loop bound and the
decreasing measure are part of the decoded object terms. None of these
steps uses `native_decide`. The declaration boundaries and fuel values
are checked claims in the proof
script. If the corpus changes, examine the change before updating them.

## Independent kernel check

The Linux release of Lean 4.37.1 includes `leanexport` and the Rust
checker [nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.31. CI pins
both binaries by SHA-256 inside the pinned toolchain. `--external` runs
[External.lean](External.lean) after a clean build. It exports the 43
theorems named in `Audit.lean` and, with a proof directory, the 22 from
`KernelReplay.lean`. The export includes their types, proof bodies and
transitive dependencies, including those from Lean's library. The checker
does not start with the project's imported environment.

The driver requires nanoda to find every named theorem. It first removes
`Classical.choice` from the allowlist and checks for rejection, then permits
exactly the three axioms above and requires successful checking. The full
run checked 3,798 declarations; without the corpus, 3,653. This cross-check
still depends on the exporter identifying the right terms and on the
checking binaries. It adds no dependencies to the standalone replayer.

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
| [module](../kernel/core/module.blood), [certificate](../kernel/core/certificate.blood) | [Module](Oath/Module.lean), [Frame](Oath/Frame.lean) | Aggregate budget includes statements, definitions and evidence. The proof stream is ordered. Expose a slot only after checking type formation and inhabitance in the preceding prefix. |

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

The Blood 0.0.22 conversion test and its Lean counterpart agree on all
1,833 draws. Their byte sequence has SHA-256
`77647ecc4353f95f68d2d41bc91a711df1204e5da42f35f3021f86f7b9a2263a`.
The 18 mathematical pairs match the 0.2.0 manifest byte for byte.
The linked pairs carry new program identities in their `entry_` and
`live_` labels. The same kernel reduction scripts check the new tables.

The two midpoint modules each have 128 declarations with 83 proofs.
Their measured Lean costs are 159,716 and 162,836 ticks respectively.
The scan has 150 declarations, 95 proofs and costs 180,806 ticks.
`index` (282 declarations, 169 proofs, 895,940 ticks) and `counter_index`
(289 declarations, 171 proofs, 928,867 ticks) are checked by the standalone
executable and differential tests. Both are outside the ten literal kernel
reductions. See [measurements](../docs/BENCHMARKS.md) for Blood costs
and the [optional circuit tests](../prover/README.md#measured-limits)
for examples where the checkers exhaust fuel at different sizes.

## Boundary

The theorems concern syntax. File identification, `bind.Pack`, varints,
SHA-256, byte decoding and the reification step lie outside the proofs.
Running the CLI also relies on the Lean compiler and runtime. The Lean
algorithm uses its own gas counter and recursion bounds. Sound acceptance
leaves conversion completeness, identical resource refusals, Blood arena
operations and implementation equivalence open. A refusal alone gives no
refutation. Source replay additionally relies on Blood lowering, contract
matching and the BIR translator. Lean does not reconstruct a source subject,
interpret Blood execution or verify native code.
