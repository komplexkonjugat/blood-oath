# Blood Oath design

[Blood Oath](README.md) checks mathematical `.proof` modules and linked Blood programs with `oath.core`. This document distinguishes the [current implementation](docs/BRIDGE.md) from the long-term design for dependent types in Blood programs and verified compilation.

| Commands | Consumer supplies | Current guarantee |
|---|---|---|
| `proof check`, `proof certify`, `proof replay` | Mathematical definitions and statements, from source or an exported specification on replay | `oath.core` checks every declaration in an ordered module or, with `--dag`, a graph of modules. Universally quantified inputs have no machine-size bound. |
| `prove`, `replay` | A Blood package, selected function and ordinary contracts | The consumer reconstructs an ordered module from source clauses and linked BIR. `oath.core` checks every declaration. Blood's evaluator must also agree on a concrete normal return. |
| `prove`, `replay` with `--frozen` | A Blood function, [Oath manifest and definitions](docs/FROZEN.md), and an independently approved Oath hash | Check the whole graph against the reconstructed specification and linked obligations. Scalar entries return the specified value on the approved domain. [Immutable entries](docs/SLICES.md) have a result bound and a condition for exactness. Both require a concrete admission. |
| `equiv` | Two Blood functions, their Oath manifests and a single approved Oath hash | The consumer checks both implementations, both admissions and a [pointwise equality theorem](docs/FROZEN.md#check-a-substitution) in one graph. |

The [Lean project](lean/README.md) proves the soundness of the calculus and a separate checking algorithm, and connects checked statements to execution in its BIR machines. Compiled Lean independently checks the distributed programs against consumer-selected specifications. [Optional kernel reductions](lean/README.md#real-proofs-by-lean-kernel-reduction) also close the proofs for eight scalar programs and two comparisons. Source lowering and compiled native code remain outside those proofs.

## Extending Blood

**Every valid Blood program should remain valid unchanged.** Blood Oath 0.5.0 embeds [Blood 0.0.23](https://github.com/anomalyco/blood/tree/v0.0.23) with a [49-line patch](integration/blood-0.0.23.patch). The patch exposes the ordinary driver and recognizes a bare `@oath` on functions. Naming a function explicitly lets a project use the same source with stock Blood. Dependent types currently live in separate `.proof` files.

The [compatibility tests](integration/cli_tests.blood) exercise ordinary packages with both compilers, including Blood's unmodified core tests and dot calls whose visibility changes with the [package dependencies](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/packages.md). Verification respects the target's toolchain pin and the compiler's namespace rules for external packages.

### Program validity and verification policy

Adding `@oath` to a Blood function requests evidence about its existing behavior. The marker must preserve Blood's type, ownership, and runtime checks. Changing a `requires` or `ensures` clause is a separate edit that can change runtime behavior.

A project can select one function or check all marked functions. Existing `@oath` trait metadata on a struct remains ordinary Blood metadata. Explicit verification targets must be functions. Unsupported targets stay visible in the report. Only `PROVED` satisfies a required check. A future build configuration could make verification mandatory by default.

An ordinary Blood function can still run when verification returns `UNKNOWN`. Code that relies on a proof for type correctness must supply that proof before compilation can proceed. For example, an indexing operation might take a `Fin<n>`, a natural number proved smaller than `n`. Disabling a project check cannot let an arbitrary integer stand in for that value.

### Calls across a verification boundary

| Call | Required behavior |
| --- | --- |
| Ordinary caller → verified function | Preserve Blood's runtime checks. The proof of `midpoint` assumes `lo < hi`. A call to `midpoint(250, 200)` must still trigger `requires_violation`. |
| Verified caller → verified function | Prove the callee's preconditions at the call site. Use its proved guarantees only under the assumptions recorded with its proof. |
| Verified caller → ordinary function | Check the callee transitively or reuse a matching certificate. A runtime contract alone cannot establish that the call terminates without trapping. Report `UNKNOWN` if the obligation remains unresolved. |

Today the verifier follows the linked bodies of ordinary direct calls. For
one self-recursive function it constructs a separate [recursion obligation](docs/BRIDGE.md#direct-recursion).
For a [read-only slice caller](docs/BRIDGE.md#from-a-scalar-proof-to-a-caller-proof)
it can reuse an independently proved `u32` midpoint. The call ID selects
the body. The verifier links the same unit separately, compares the
relocated frame, reconstructs the full scalar statements and checks their
proofs together with the caller. The caller must justify every call,
including on inputs where the exact result is unconstrained. General
callee interfaces and mutable arguments remain open.

## Agent-first verification

An agent should be able to write a contract, implement the function, and prove that it meets the contract. Blood's compiler should expose each proof obligation in a machine-readable form, including the goal, the assumptions in scope, and the source expression or contract clause that generated it.

For example, `lo + hi` in [the first midpoint implementation](README.md#a-midpoint-for-binary-search) generates a goal: show that the mathematical sum is at most `255`, given two `u8` values with `lo < hi`. A refutation should point to the addition and give concrete inputs the agent can replay. If proof search times out, the compiler should return the open goal and report the timeout.

### Proofs and specifications

Users should be able to rely on a proved contract even if the proof author made a mistake or tried to take a shortcut. The compiler and checker must enforce these rules:

- Contracts and specifications cannot depend, directly or indirectly, on declarations confined to proof code. Shared definitions and lemmas imported by a specification are part of what users need to review.
- The checker must reject proofs with holes, proofs that declare their own axioms, and proofs that use axioms the build has not explicitly allowed.
- Each package must explicitly allow any axioms its dependencies require. The build must report the name, statement, and source of every allowed axiom. A single false axiom can invalidate every guarantee, including memory safety.

The checker establishes the written contract or the independently pinned Oath. Whoever relies on it must decide whether it captures the intended behavior.

For a named function, `--dump-obligations` prints the complete theorem signatures. [Attached `.proof` files](docs/PROOFS.md#attaching-a-proof-to-a-blood-function) and automatic tactics can supply derivations for those slots. The consumer owns the definitions, domain, result predicate and admission witness. [Exact counts](docs/BRIDGE.md#admission-and-counts) are optional.

When an agent revises a function, the verification report should separate changes to the contract and its dependencies from edits to the implementation and proof. Where possible, show which previously permitted inputs the new contract excludes. For example, [narrowing the midpoint precondition](README.md#which-inputs-does-the-proof-cover) excludes 32,385 pairs, including `(200, 250)`. A valid proof now covers only the remaining 255 pairs.

### Reproducible evidence

An agent or automated prover can submit a certificate for the obligations. A deterministic checker must validate it without repeating proof search or calling an AI model. A counterexample must replay against the same program and contract or Oath.

Each linked result [identifies](oath/link.blood) the selected program, contract or Oath and referenced definitions, compiler image and library, verification model and assumptions. `--version --json` exposes the five scalar prefix digests, the immutable library segment digest and the checker. OCS contains the statements and transparent definitions; OCP carries the opaque proofs. OGS and OGP group these records into graphs. A concrete violation uses a separate negative-only OCV file.

Those inputs key a content-addressed evidence cache. An unrelated edit can leave reusable evidence intact. A changed callee, imported predicate or arithmetic model invalidates dependent results. [Fresh, cached and explicitly replayed proofs](oath/main.blood) all pass through the same checks for their mode. The verifier compares the [whole contract OCS](oath/replay.blood) or [pinned prefix and root](oath/frozen_replay.blood) and checks every proof from scratch. No checked prefix or positive Boolean verdict can be supplied by a producer.

## Dependent core

The goal is full dependent type theory integrated into Blood. Today a separate frontend translates dependent types and proofs into a small internal core, a process called elaboration. A kernel written in Blood checks the resulting terms independently of the tools and agents that constructed them.

The core design needs to account for:

- Dependent functions (Π) and pairs (Σ), a hierarchy of universes, inductive families, and equality with elimination.
- Definitional equality, normalization, and decidable kernel type checking.
- Structural and well-founded recursion for total logical computation.
- Erasure of computationally irrelevant proofs, with a justification that erasure preserves observable behavior.

The [current rules](kernel/RULES.md#closed-dependent-terms) use a small intensional calculus. The [vector example](math/foundations.proof) checks that appending vectors of lengths `n` and `m` produces a vector of length `n + m`, then separately proves ordered traversal. The [source guide](docs/PROOFS.md) covers the pure mathematical language.

### Mathematical source and certificates

The separate `.proof` entry point preserves the ordinary Blood grammar. The
[elaborator](proof/elaborate.blood) synthesizes types for uses of names,
applications and projections. An expected type lets it check unannotated
lambdas, pairs, `refl` and induction branches. Induction abstracts a motive
from the expected type and uses the actual eliminator signature to determine
the branch types. Rewriting produces ordinary path induction terms. None of
these conveniences is a kernel rule.

The consumer chooses the ordered declarations. Each transparent definition
includes its value. Each theorem contributes its name and type, with an
opaque value supplied separately in the certificate. Later types and definitions
may mention an earlier theorem, but conversion cannot inspect that theorem's
body. A semicolon in a replay specification requires a proof in the matching
slot; it cannot introduce an assumption. There is no axiom allowlist.

Both `oath.core.check_module` and `oath.core.check_graph` start over with
the fixed signature and an empty prefix. Interning structurally equal syntax
during export saves space. It confers no typing information: two uses of
the same de Bruijn variable under different binders can have different
types. The kernel checks each use in context. Conversion reduces weak
heads and descends as required.
Deterministic work limits can refuse a valid proof. A failed check
establishes neither a proposition nor its negation.

### Scaling proof checking

Since 0.2.3 the checker collects consecutive arguments to a function and
[substitutes them together](kernel/RULES.md#simultaneous-substitution).
For example, checking `f(A,x,p)` still checks `A`, then `x` at the
domain determined by `A`, then `p` at the domain determined by `A,x`.
Only the traversal of the remaining result type is delayed. During
conversion the same operation contracts consecutive lambdas. The
[elaborator](proof/elaborate.blood) uses its own fuel and arena; its
display of goals reduces lambdas while keeping global names readable.
No context, substitution or conversion result survives into replay.

The standalone format counts the entire import closure toward its limit
of 32,768 nodes. [Modular replay](docs/PROOFS.md#modular-imports) keeps the same
limit per file. For example, `unsigned` imports `capacity` and `halves`,
which both import `order`. Each branch can be elaborated independently.
The [graph checker](kernel/core/graph.blood) checks `order` once and
translates each branch's global references into a common environment.
Only the declared dependencies and earlier local declarations are
visible. Two modules can number shared dependencies in opposite orders.
The [relocation proof](lean/Oath/Relocation.lean) permits these permutations.

The consumer selects the ordered dependency graph, statements and
transparent definitions in [OGS1](kernel/RULES.md#graph-framing). OGP1
supplies one proof stream per module. The combined library uses 33,502
nodes across 27 modules. Splitting declarations across files leaves the
size limit on an individual table unchanged. Repeated conversion can
still exhaust checking fuel and retained definitions share one arena.

**Graph identity and Oath hash.** An OGS1 digest identifies the
whole graph, including auxiliary declarations. Adding a private lemma
changes that digest. Replacing a valid opaque witness preserves it.
This matters even for data: if one module proves `witness : Nat` and a
second defines `S(n) = witness`, either `0` or `1` can inhabit the first
slot. Conversion can unfold `S(5)` to `witness` but cannot inspect the
witness. [The test](proof/import_tests.blood) checks both replacements
and rejects both attempted numeral reductions. Opacity alone gives no
computational irrelevance or justification for erasure.

For a [pinned promise](docs/FROZEN.md#what-identifies-the-result) the consumer
therefore approves a separate **Oath hash**. It covers the interface,
interpretation, model, observation requirements and the transitive closure
of the domain and result definitions. The [closure check](oath/claim.blood)
visits types and bodies and requires transparent definitions all the way
to the fixed primitives. Proofs may use checked opaque theorems.

The implementation digest binds the selected entry and its reachable
code to the compiler, store and execution configuration. The root labels
bind both identities. Changing a proof, a private lemma set or a positive
admission witness can change the certificate without changing either
the Oath hash or the implementation digest. An independently supplied `--expect-claim` prevents
a producer from gaining approval by regenerating a valid certificate for
a smaller domain. Standalone Check establishes only the selected
mathematics.

**Substitution.** For a functional specification, the two equalities
`left(x) = S(x)` and `right(x) = S(x)` imply `left(x) = right(x)`.
The [implementation](oath/equiv.blood) reconstructs that conclusion under
`Holds(D(x))` with separate witnesses for termination and both normal
returns. The [proof](math/loops.proof) uses symmetry and transitivity.
The [graph union](proof/compose.blood) shares imports by identity, keeping
each module's own slot numbering. A distinct ordered subject binds the
Oath hash and both implementation digests. Replaying a different pair requires a
fresh comparison against the newly linked bodies.

A conditional specification changes that argument. On unsorted input the
two [search implementations](examples/binary_search.blood) can each meet
their bound without returning the same index. The [caller comparison](oath/view_equiv.blood)
therefore reconstructs an equality on the whole safety domain. The proof
uses the unique value guaranteed by `Mean` at each call and carries the
equality through the loop. It needs no assumption of sortedness.

**Large arithmetic.** [Compact naturals](docs/PROOFS.md#large-naturals)
use transparent doubling and successor. A proof producer can compute a
product with machine arithmetic, but the result needs a term built from
digit lemmas. Similarly, [Euclidean uniqueness](math/euclidean.proof)
identifies an exact quotient symbolically from a product equality. This
lets the checker verify a [million-term sum](math/compute.proof) without
any new reduction rule or machine-integer primitive.

**Fixed-width words.** For `P(w) = Succ(capacity(w)) = 2^w`, truncation
to `w` bits is `remainder(x,P(w))`. Left shift first multiplies by `P(k)`
and then truncates. Logical right shift takes `quotient(x,P(k))`. Both
shifts guard `k < w` before evaluating the result. A failed `Checked`
guard traps; a failed `InRange` premise is a proof gap. Converting a
`u64` back to nonnegative `i64` also requires the high bit to be clear.

For AND and OR the [translator](oath/words.blood) constructs a closed
`NatElim` over the width. The zero case returns zero. Each step combines
the low bits and doubles the recursive result on the two quotients by
two. [The library](math/words.proof) gives definitionally equal terms
and proves the result at any bit position. All references in the generated
operation resolve in the existing pinned prefix. The new library adds
no slot to that prefix, no truth table and no reduction rule.

### Universe levels

The library uses two explicit larger eliminators, `BoolElim1` and
`ListElim1`, to construct small types and prove properties that quantify
over small relations. The [fixed universe rules](kernel/RULES.md#intended-scope)
avoid implicit level inference. Generalizing them requires reviewing the
level syntax, conversion rules, certificate format and consistency argument
together.

### Computation, ownership, and effects

Ordinary Blood programs can loop, mutate state, perform I/O, and fail. The kernel must be able to compare types without running an arbitrary Blood program. A diverging computation cannot serve as a proof of an arbitrary proposition. Reasoning about such a computation requires a model of its behavior.

Blood's [typed effects](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/effects.md) and [linear resources](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ownership.md#linear-types) give that model a starting point. For an upload function, `needs { std.sys.Fs }` identifies the service. A proof about permitted writes also needs a specification of the filesystem operations and the authority attached to each path.

A cleanup proof must distinguish normal returns, declared failures, and traps. Blood runs `defer` on structured exits, but [traps skip it](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/effects.md#defer-and-errdefer). A proof about a file's state must also respect ownership: reasoning about a handle twice cannot grant permission to close it twice.

## Checking Blood contracts

The [scalar fragment](docs/BRIDGE.md#control-flow-and-arithmetic) covers pure programs with at most 64 total input bits and acyclic direct calls. Other supported shapes include structured loops with up to eight headers, a restricted first-true scan or [one directly recursive function](docs/BRIDGE.md#direct-recursion). The recursive function can return an integer or an ordered pair of nonnegative `i64` values. Compiler-inferred `NoWrap`, `NonZero`, `InRange` and `.Proved` facts produce obligations in the execution model. Each guard must hold on the paths reaching it. The model includes explicit rules for unsigned wrapping addition and subtraction. Unsupported operations are refused.

Extract the contract and Blood intermediate representation (BIR) from the same compiler build. Generate obligations for **total correctness**:

1. Each precondition can be evaluated safely on inputs that reach it, respecting clause order and short-circuit evaluation.
2. On every permitted input, execution terminates and each call meets the callee's preconditions.
3. No permitted execution can trap, even while evaluating the contract itself.
4. Every normal return satisfies every postcondition.

The model also requires exact agreement between claimed admission and normal return, and between its complement and entry exclusion. A separate theorem supplies a concrete admitted input. The [narrower midpoint contract](README.md#which-inputs-does-the-proof-cover) passes that check because it admits 255 pairs. For the two published midpoints an independent policy requires **every** `lo < hi` pair and the exact floor average. For a scan it requires the first true position, with the length as sentinel.

For a [scalar loop](docs/BRIDGE.md#scalar-loops), the consumer derives the
header, state and step from the linked control flow. The obligation asks
for some finite number of visits that suffices to return normally. Running
out of visits faults. This lets two authors choose different invariants
and termination measures while proving identical statements. The
[induction rule](math/loops.proof) requires a strictly smaller measure
and a preserved invariant at each use of the continuation.

For nested and sequential loops, each preheader gets the same initial
visit allowance and its own live slots. An inner exit can resume an
enclosing continuation. An [owned byte array](docs/BRIDGE.md#owned-byte-arrays)
is a local value with a fixed length. Its contents are a function from
indices to naturals. A store replaces one point and every access has a
guard, even when the compiler inferred safety. This suffices to prove
[the sieve invariant](docs/PRIMES.md#what-each-byte-means) pointwise.
For the [packed version](docs/PRIMES.md#what-each-bit-means), a write
to `(byte,bit)` preserves a position if either coordinate differs.
The proof uses the read law at other addresses and the low-bit theorem
at the updated address. It requires no function extensionality. Even
when the load and store describe the same array element, their registers
can differ. The store has its own bounds obligation.

For the [bounded scan](docs/BRIDGE.md#one-bounded-loop), the consumer checks a fixed preheader, preserves an immutable array and a cursor and requires a newly defined value for any other register or slot read in a visit. The reconstructed step must preserve the invariant and decrease the measure on each continuation. The [induction proof](math/iteration.proof) treats exhaustion as a fault. This rule introduces no general recursion in the logic.

For direct recursion, [the library](math/recursion.proof) asks for a finite
call depth for each input. A proof can establish that bound by showing that
a natural number decreases on every recursive call. In [bisect](examples/frozen/bisect.blood),
both halves are smaller than the original argument. The two calls can use
the same smaller depth, and the proof must justify adding the two results.
This proves termination in the model without imposing a fixed recursion
limit on all inputs.

Blood [lowers a failed postcondition to a trap](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/check/contracts/requires.blood#L614-L710). Consider:

```blood
fn broken() -> u8
    ensures { result => result == 42 }
{
    0
}
```

`broken()` computes `0`, then hits `ensures_violation`. A checker that considered only successful returns could accept it because there are none. Replaying `broken()` demonstrates the violation.

### Pinned Oaths

A stock Blood function can be correct on an externally defined domain
even when it has no `requires` clauses. The consumer reconstructs
`OnDomain(D(x), fn(r) => r == S(x), run(x))` for all mathematical
inputs. `run` includes representation checks and every reachable
arithmetic and contract guard. [OnDomain](math/machine.proof) requires
normal return with exactly that value for every input satisfying `D`.
For a scalar loop, [Terminates](math/loops.proof) additionally packages
a sufficient visit count for each such input. The separate admission
theorem and evaluator check still rule out an empty domain. No behavior
is prescribed outside it.

Using a function `S` makes a single wrong result decisive. A
[pointwise proof](kernel/RULES.md#scalar-oath-counterexamples) establishes that
the input belongs to the domain and the expected value equals `S(x)`.
The evaluator must then reproduce a distinct normal result. Two
implementations disagreeing without this proof cannot identify the
incorrect one. For a trap, the domain proof alone supplies the mathematical
premise; the verifier separately confirms the trap.

### Read-only inputs

The [immutable profile](docs/BRIDGE.md#immutable-library-entries) uses
Blood's `Library` ABI. It represents each borrowed `[u32]` or `[u32;N]`
as a list of words, with a `u64` length and the exact fixed dimension
where applicable. A borrowed view can be observed through length and
indexed reads. No operation can change the view, escape it or compare
its address. The same description therefore covers overlapping read-only
inputs. A subscript must be in range even if its value is discarded.
`IndexMax` creates a further obligation on the index.

The [consumer](oath/view_claim.blood) approves four transparent definitions:
domain, result bound, exactness condition and reference function. For
represented inputs in the domain, execution must terminate normally with
a result at most the bound. If the condition holds, that result must also
equal the reference. The admission witness must meet both predicates.
For [binary search](docs/SLICES.md#separate-safety-from-sortedness),
`length < 2³²` suffices for safety; sortedness gives the insertion position.
For [first difference](docs/SLICES.md#compare-two-slices), exactness holds
on the entire domain, which limits only the shorter length to `u32`.

### Verdicts

- **`PROVED`:** the checker accepts the certificate for all obligations and the evaluator confirms admission.
- **`REFUTED`:** Replay demonstrates a violation. For a body failure under a contract, the input must satisfy all entry preconditions. For a trap inside a precondition, Replay must show how evaluation reached that clause. Refutations under an Oath additionally require the pointwise proofs above.
- **`UNKNOWN`:** the verifier has neither an accepted proof nor a replayable violation. Report missing evidence, unsupported operations, or exhausted budgets explicitly.

In contract mode a false entry precondition excludes an input. An error evaluating that precondition cannot silently exclude it. Under an Oath a failed entry requirement on an in-domain input violates the obligation to return normally. A rejected certificate alone says nothing about whether the implementation is correct. Trap refutations require evaluator agreement on the precise trap, function and site. A false inferred fact or an observation that exhausts the 100,000-step evaluator budget remains inconclusive.

## Trust boundaries

The proof author and proof search tools are outside the trusted base. Users still need to review the contracts and the specifications they reference. Both checks rely on correct execution of the checker itself, including the compiler, runtime and standard library it uses.

**Independent soundness proofs.** [Lean](lean/README.md) proves preservation, consistency under ordered extension and sound acceptance for its module and graph checkers. Opaque witnesses establish semantic validity while staying unavailable to conversion. The independent Rust kernel `nanoda` checks the exported theorem closures. The [routine workflow](lean/README.md#certification-coverage) covers universal verifier and BIR soundness, mismatch refusals and a bounded set of small reductions. Compiled Lean also checks every packaged certificate. The optional run adds kernel reductions of selected tables and envelopes. File identification, certificate decoding, Blood's arena implementation and compiled execution remain separate obligations.

**Standalone Check.** For an independently supplied `.ocs`, review the
[fixed signature](kernel/core/signature.blood), [typing](kernel/core/check.blood),
[conversion](kernel/core/convert.blood), [prefix management](kernel/core/module.blood)
and [binary decoding](kernel/core/certificate.blood). For an `.ogs`, also
review [graph decoding](proof/graph.blood) and the [dependency and slot
rules](kernel/RULES.md#checked-imports). The proof producer
can be wrong or malicious. A digest or cache entry never grants a judgment.
When relying on a statement written in `.proof`, also check how imports,
parsing and elaboration map the intended statement to its core representation.
An error there could direct a correct proof to the wrong question. Standalone
Check bypasses the mathematical frontend and the Blood compiler's BIR model.

**Linked verification.** The consumer must confirm that a certificate matches the function body, approved specification or contract, compiler, model and assumptions, then check every generated obligation. The resulting claim concerns the extracted BIR. It relies on faithful lowering, source clause alignment, the guarded representation of unsigned words and nonnegative `i64`, correct treatment of arrays and ownership, a sound checker and a build that acts on its result.

The Blood CLI relies on its [translator](oath/trace.blood) to cover every reachable path. If it skips a branch that traps, every proof it requests could still be valid. The verifier is not a sandbox for running hostile Blood packages or build scripts.

**Independent scalar check.** The [Lean bridge](lean/README.md#scalar-bir-adequacy) takes BIR v31 octets, checked tables and a consumer-selected specification. It reconstructs the run from the decoded instructions, checks the expanded definitions and both theorem statements, and proves that the run agrees with a deterministic machine. The proofs for [`remaining`, `midpoint_u32` and `double`](lean/ScalarReplay.lean) and for the [`countdown` and `repeated` loops](lean/LoopSemantics.lean) require no assumption about the Blood translator. [Fault injections](docs/BRIDGE.md#translator-faults) exercise this distinction with fresh, well-typed proofs.

The [word semantics](lean/Oath/BIR/Words.lean) prove agreement between
the transparent fold and natural-number bit operations. The eight
[word refusals](lean/Refusal.lean) quantify over byte strings decoding
to the selected typed programs. Each proof includes the real and
faulty symbolic results and a disagreeing machine execution. The
[compiled tests](lean/Checks/Words.lean) check the corresponding literal
bytes and faulty graphs. [WordReplay](lean/WordReplay.lean) closes the
eight decode equations by kernel reduction in the optional run.

For a [structured loop](lean/README.md#structured-loops-and-substitution), Lean reconstructs the header, live state and simultaneous transfers. It recovers a finite number of visits from the mathematical proof. Induction on this number yields a finite machine execution; the transition relation itself has no fuel. For `equiv`, Lean checks both implementations and admissions in one graph and uses the final equality to obtain two normal executions with the same result. It does not assume the implementations take the same number of steps.

For [direct calls and recursion](lean/README.md#direct-calls-and-recursion),
the Lean machine saves the caller's frame and destination, then resumes it
with a word or an ordered pair. [Execution proofs](lean/CallSemantics.lean)
cover the `recede` contract and the `bisect` and `split` implementations
of doubling. The independent comparison checks which field `split` reads
and which values survive the two calls in `bisect`.

**Independent immutable check.** The [Lean machine](lean/README.md#immutable-views-and-calls)
keeps view inputs separate from scalar cells. It follows calls by definition
ID and resumes a suspended caller with the computed word. A denial in the
scalar machine becomes a precondition trap at the call site. The adequacy
theorem requires a checked graph, an interpretation of the consumer's
specification and successful validation against the actual bytes. For a
refutation, the checked pointwise proof and a disagreeing machine execution
rule out every positive graph for that specification and program.

The diagram shows the separate inputs to the independent check. Agreement with Blood's implementation of v31, selection of the intended source and specification, and support for other BIR fragments remain open. The ordinary `prove` and `replay` commands run without Lean.

```mermaid
flowchart TD
    accTitle: Independent BIR proof validation
    accDescr: The checker receives the serialized BIR, the consumer's specification, the proof certificate and the formal BIR semantics.
    S[Blood source] -->|Pinned compiler| B[Serialized BIR]
    B -->|Verification engine| C[Proof certificate]
    B --> K[Independent checker]
    C --> K
    D[Consumer specification] --> K
    M[Formal BIR semantics] --> K
    K -->|Accepts| V[PROVED]
```

Proof search may be arbitrarily complex. **Proof checking should remain small, deterministic, and independently auditable.**

### From source to machine code

Native code generation, linking, and the runtime remain outside the first proof. Extending the guarantee requires two separate results:

- **BIR to executable.** Show that each execution of the emitted bytes corresponds to a behavior allowed by the BIR model. The proof must cover proof erasure, optimization, code generation, and linking. It must identify the target processor and operating system, the runtime behavior it models, and any remaining assumptions.
- **Blood source to BIR.** A kernel can check a theorem about BIR even when the compiler translated the wrong expression. Verifying this step requires formal semantics for Blood and its extensions, plus proofs that elaboration and lowering preserve those semantics.

The long-term goal includes verifying Blood's self-hosted compiler. A proof about its source still leaves the question of how the compiler binary was built. Each release should document the trust required to bootstrap it.

### Verified executables

A proof of `midpoint` alone leaves its callers unchecked. A whole-program verdict would require proofs for `main` and all reachable code, including dependencies and the standard library. An ordinary build without proofs carries only Blood's existing guarantees.

The compiler should derive routine safety proofs from Blood's ownership checks. The kernel must check those proofs, including for operations that require [`std.Unsafe`](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ffi.md#imports-extern-service).

Given a correct trusted base and the stated machine and runtime assumptions, the goal for a verified executable is:

- **Safety by default.** For every input and task schedule, execution must be free of undefined behavior, including out-of-bounds memory access, use after free, and double free. This applies even to functions without written contracts.
- **Functional correctness.** Every execution must meet `main`'s contract. A Blood trap has defined behavior. If the contract rules out traps, the verifier must establish that none can occur.
- **Termination when promised.** A total `main` must finish without trapping under fair scheduling, assuming the runtime's required services respond. A call that can block forever prevents an unconditional termination guarantee.

Resource exhaustion can still abort a run, including at a call that runs out of stack. A verdict alone gives no bounds on time or memory use and no protection against side channels. A proof about I/O describes the requests and responses in the model. For example, a successful write need not mean the bytes survived a power failure.

The verifier currently refuses unverified [foreign functions](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ffi.md). Allowing a foreign contract as an explicit assumption would require a separate trust policy. Such a verdict would have to list the assumption and stop at BIR. The linked foreign implementation and its interaction with the executable would remain outside the proof.

## First milestones

The same calculus supports both a fixed-width midpoint and proofs about families of inputs of arbitrary size.

### Foundations

- [x] Specify [typing, computation, and equality rules](kernel/RULES.md#closed-dependent-terms) for a small dependent core.
- [x] Check a length-indexed `append` independently of the tool that generated its proof. Reject an incorrect length claim.
- [x] Demonstrate that replay needs no agent or proof search and that unrestricted Blood recursion cannot enter type checking as logical computation.
- [x] Check [stable sorting, binary search and indexed lookup](docs/PROOFS.md#following-the-sorting-proof) over arbitrary finite lists.
- [x] Combine independently numbered libraries using [checked imports](kernel/RULES.md#checked-imports) with shared dependencies and scoped global references.
- [x] Prove soundness of the calculus and positive checking algorithm in Lean and independently check every packaged pair.
- [x] Derive [execution theorems](lean/README.md#scalar-bir-adequacy) from eight serialized BIR programs and their checked proofs.
- [x] Check [a scalar loop and a straight-line replacement](docs/FROZEN.md#check-a-substitution) against the same Oath and replay the equality proof.
- [x] Prove [two recursive implementations](docs/FROZEN.md#prove-a-recursive-function) equivalent, including sibling calls and tuple projection.
- [x] Reuse an independently checked midpoint in [lower and upper binary searches](docs/SLICES.md), replace it under both loops and verify a [two-slice comparison](examples/first_diff.blood).
- [x] Verify [trial division and a byte sieve](docs/PRIMES.md) against inclusive prime counting on separate domains. Refute a wrong stride at 6.
- [x] Prove [trial division and a packed sieve](docs/PRIMES.md#check-the-full-domain-substitution) interchangeable through 10,000,000. Refute a wrong write mask at 9.

### Midpoint verification

The [README example](README.md#a-midpoint-for-binary-search) has **32,640** pairs of `u8` inputs satisfying `lo < hi`. Exhaustive enumeration gives an independent check on the verdicts. Each cell counts failing inputs; overflow counts as a failure under either contract.

| Implementation | Range only | Range and exact midpoint |
| --- | ---: | ---: |
| `(lo + hi) / 2` | 16,256 | 16,256 |
| `lo + (hi - lo) / 2` | 0 | 0 |
| `lo` | 0 | 32,385 |

Returning `lo` gives the exact midpoint only for the 255 intervals containing a single index.

- [x] Prove termination, safe contract evaluation, absence of traps, and the stated postconditions for all three zero-failure cases.
- [x] Produce a replayable counterexample for each of the other three cases.
- [x] With `requires lo < hi && hi - lo == 1`, accept a valid proof that returning `lo` meets both postconditions. Reject that certificate for the original `lo < hi` contract.
- [x] Under the narrower contract, refute a caller that unconditionally evaluates `midpoint(200, 250)`. Identify the failed precondition at the call site.
- [x] Report the linked contracts, assumptions, compiler version, and verification model for each compiled target.
- [x] Instantiate the same width-parametric derivation on the linked `u8` and `u32` midpoints. Check actual native returns and traps with both compilers and build profiles.

### Tests of the verifier

- [x] Compile existing Blood packages unchanged, including functions outside the verified subset.
- [x] Add `@oath` without changing execution. Check that `midpoint(250, 200)` still traps for an ordinary caller and refutes a caller that promises to avoid traps.
- [x] Refute `broken()` even though it has no successful returns.
- [x] Refute the safe midpoint implementation if its postcondition overflows while computing `(lo + hi) / 2` in `u8`.
- [x] Reject a certificate for a different function body or a weaker contract, such as a range-only proof when the exact midpoint is required.
- [x] Reject corrupted certificates and certificates missing a required proof.
- [x] Independently reject [valid proofs of incorrectly translated runs](docs/BRIDGE.md#translator-faults) after omitting a guard or a read, reversing a branch, carrying a stale loop variable, reading the wrong field of a recursive result or selecting the wrong scalar body.
- [x] Reject proofs with holes and all attempts to introduce user axioms.
- [x] Require an admission witness. For `lo < hi && hi <= lo` report [possible vacuity](oath/model_tests.blood#L87-L90) and return `UNKNOWN`. Failure to find an admission witness alone cannot establish that the domain is empty.
- [x] Return `UNKNOWN` for unsupported operations and exhausted proof budgets. Keep all required targets in the report.

If future releases allow external axioms, a dependency using one must require
explicit package consent. Report every such assumption and invalidate cached
evidence if consent is withdrawn. If ordinary Blood gains proof-only imports,
reject contracts that reach hidden definitions through those imports. Today
ordinary Blood contracts have no access to the `.proof` module system.

## Open research questions

- Which dependent type theory best supports decidable checking, practical proof erasure, and incremental compilation in Blood?
- How should proofs refer to mutable state across moves, service calls, and failures?
- Which certificate format lets a small checker establish path coverage independently of the generator?
- How can we turn a BIR counterexample into a reproducible Blood test?
- What evidence would let the checker reuse a proof after an imported definition changes but retains the same meaning?
