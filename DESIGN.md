# Blood Oath design

[Blood Oath](README.md) adds two kinds of machine-checked evidence to Blood. This document distinguishes the [current implementation](docs/PROGRESS.md) from the long-term design for dependent types in Blood programs and verified compilation.

| Commands | Consumer supplies | Current guarantee |
|---|---|---|
| `proof check`, `proof certify`, `proof replay` | Mathematical definitions and statements, from source or an exported specification on replay | `oath.core` checks every declaration of a pure dependent module. Universally quantified inputs have no machine-size bound. |
| `prove`, `replay` | A Blood package, selected function and ordinary contracts | `oath.kernel` checks a Boolean goal. The finite verifier builds that goal from the supported acyclic BIR fragment with at most 32 input bits and confirms witnesses in Blood. |

These are separate judgments. Neither establishes that executing a native binary implements a mathematical definition.

## Extending Blood

**Every valid Blood program should remain valid unchanged.** New forms such as `@oath` and types indexed by values would make Blood Oath a strict superset. The implementation should extend Blood's compiler and tools directly, building on its type checker, ownership rules, standard library, and [package format](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/packages.md).

Blood is evolving rapidly. The first experiment pins [Blood 0.0.19](https://github.com/anomalyco/blood/tree/v0.0.19) so that results refer to a specific compiler and set of semantics. Each supported revision should have tests that exercise existing Blood packages unchanged, including code that uses identifiers the extension might otherwise reserve.

### Program validity and verification policy

Adding `@oath` to a Blood function requests evidence about its existing behavior. The marker must preserve Blood's type, ownership, and runtime checks. Changing a `requires` or `ensures` clause is a separate edit that can change runtime behavior.

A project can select one function or require proofs by default. The build configuration identifies the required targets, allowed assumptions, and any exclusions. Unsupported targets stay visible in the report. Only `Proved` satisfies a required check.

An ordinary Blood function can still run when verification returns `Unknown`. Code that relies on a proof for type correctness must supply that evidence before compilation can proceed. For example, an indexing operation might take a `Fin<n>`, a natural number proved smaller than `n`. Disabling a project check cannot let an arbitrary integer stand in for that value.

### Calls across a verification boundary

| Call | Required behavior |
| --- | --- |
| Ordinary caller → verified function | Preserve Blood's runtime checks. The proof of `midpoint` assumes `lo < hi`. A call to `midpoint(250, 200)` must still trigger `requires_violation`. |
| Verified caller → verified function | Prove the callee's preconditions at the call site. Use its proved guarantees only under the assumptions recorded with its proof. |
| Verified caller → ordinary function | Check the callee transitively or reuse matching evidence. A runtime contract alone cannot establish that the call terminates without trapping. Report `Unknown` if the obligation remains unresolved. |

## Agent-first verification

An agent should be able to write a contract, implement the function, and prove that it meets the contract. Blood's compiler should expose each proof obligation in a machine-readable form, including the goal, the assumptions in scope, and the source expression or contract clause that generated it.

For example, `lo + hi` in [the first midpoint implementation](README.md#fix-the-arithmetic) generates a goal: show that the mathematical sum is at most `255`, given two `u8` values with `lo < hi`. A refutation should point to the addition and give concrete inputs the agent can replay. If proof search times out, the compiler should return the open goal and report the timeout.

### Proofs and specifications

Users should be able to rely on a proved contract even if the proof author made a mistake or tried to take a shortcut. The compiler and checker must enforce these rules:

- Contracts and specifications cannot depend, directly or indirectly, on declarations confined to proof code. Shared definitions and lemmas imported by a specification are part of what users need to review.
- The checker must reject proofs with holes, proofs that declare their own axioms, and proofs that use axioms the build has not explicitly allowed.
- Each package must explicitly allow any axioms its dependencies require. The build must report the name, statement, and source of every allowed axiom. A single false axiom can invalidate every guarantee, including memory safety.

The checker establishes the claim the program states. Whether that claim captures the intended behavior is a question for whoever relies on it.

When an agent revises a function, the verification report should separate changes to the contract and its dependencies from edits to the implementation and proof. Where possible, show which previously permitted inputs the new contract excludes. For example, [narrowing the midpoint precondition](README.md#which-inputs-does-the-proof-cover) excludes 32,385 pairs, including `(200, 250)`. A valid proof now covers only the remaining 255 pairs.

### Reproducible evidence

An agent or automated prover can submit a proof certificate containing evidence for the obligations. A deterministic checker must validate it without repeating proof search or calling an AI model. A counterexample must replay against the same program and contract.

Each result should identify the exact program, contract and referenced definitions, compiler version and settings, verification model, dependencies, and assumptions. Record the checker version and certificate format so another machine can replay the check.

Use those inputs to key a content-addressed proof cache. An unrelated edit should leave reusable evidence intact. A changed callee, imported predicate, or arithmetic model must invalidate dependent results. Treat a cached certificate as a candidate for checking; a cache hit alone cannot establish `Proved`.

## Dependent core

The goal is full dependent type theory integrated into Blood. The compiler would translate dependent types and proofs into a small internal core, a process called elaboration. A kernel written in Blood would check the resulting terms independently of the elaborator, proof assistant, solvers, and agents that constructed them.

The core design needs to account for:

- Dependent functions (Π) and pairs (Σ), a hierarchy of universes, inductive families, and equality with elimination.
- Definitional equality, normalization, and decidable kernel type checking.
- Structural and well-founded recursion for total logical computation.
- Erasure of computationally irrelevant proofs, with a justification that erasure preserves observable behavior.

The [current rules](kernel/RULES.md#closed-dependent-terms) use a small intensional calculus. The [vector example](README.md#types-that-depend-on-values) checks that appending vectors of lengths `n` and `m` produces a vector of length `n + m`, then separately proves ordered traversal. The [source guide](docs/PROOFS.md) covers the pure mathematical language.

### Mathematical source and evidence

The separate `.proof` entry point preserves the ordinary Blood grammar. The
[elaborator](proof/elaborate.blood) synthesizes types for uses of names,
applications and projections. An expected type lets it check unannotated
lambdas, pairs, `refl` and induction branches. Induction abstracts a motive
from the expected type and uses the actual eliminator signature to determine
the branch types. Rewriting produces ordinary path induction terms. None of
these conveniences is a kernel rule.

The consumer chooses the ordered declarations. Each transparent definition
includes its value. Each theorem contributes its name and type, with an
opaque value supplied separately as evidence. Later types and definitions
may mention an earlier theorem, but conversion cannot inspect that theorem's
body. A semicolon in a replay specification requires a proof in the matching
slot; it cannot introduce an assumption. There is no axiom allowlist.

Every `oath.core.check_module` starts over with the fixed signature and an
empty prefix. Interning structurally equal syntax during export saves space.
It confers no typing information: two uses of the same de Bruijn variable
under different binders can have different types. The kernel checks each
use in context. Conversion reduces weak heads and descends as required.
Deterministic work limits can refuse a valid proof. A failed check is
insufficient evidence for a claim or its negation.

The library uses two explicit larger eliminators, `BoolElim1` and
`ListElim1`, to construct small types and prove properties that quantify
over small relations. The [fixed universe rules](kernel/RULES.md#intended-scope)
avoid implicit level inference. Generalizing them requires reviewing the
level syntax, conversion rules, evidence format and consistency argument
together.

### Computation, ownership, and effects

Ordinary Blood programs can loop, mutate state, perform I/O, and fail. The kernel must be able to compare types without running an arbitrary Blood program. A diverging computation cannot serve as a proof of an arbitrary proposition. Reasoning about such a computation requires a model of its behavior.

Blood's [typed effects](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/effects.md) and [linear resources](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/ownership.md#linear-types) give that model a starting point. For an upload function, `needs { std.sys.Fs }` identifies the service. A proof about permitted writes also needs a specification of the filesystem operations and the authority attached to each path.

A cleanup proof must distinguish normal returns, declared failures, and traps. Blood runs `defer` on structured exits, but [traps skip it](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/effects.md#defer-and-errdefer). A proof about a file's state must also respect ownership: reasoning about a handle twice cannot grant permission to close it twice.

## Checking Blood contracts

The first integration experiment covers pure, loop-free, nonrecursive functions over fixed-width integers and booleans. Blood's [compiler verifier](https://github.com/anomalyco/blood/blob/v0.0.19/compiler/prove/README.md) already checks certificates and can discharge selected arithmetic and bounds checks.

Extract the contract and Blood intermediate representation (BIR) from the same compiler build. Generate obligations for **total correctness**:

1. Each precondition can be evaluated safely on inputs that reach it, respecting clause order and short-circuit evaluation.
2. On every permitted input, execution terminates and each call meets the callee's preconditions.
3. No permitted execution can trap, even while evaluating the contract itself.
4. Every normal return satisfies every postcondition.

For this experiment, also require evidence that at least one input satisfies all preconditions. This catches an empty input domain. The [narrower midpoint contract](README.md#which-inputs-does-the-proof-cover) passes that check because it admits 255 pairs.

Blood [lowers a failed postcondition to a trap](https://github.com/anomalyco/blood/blob/v0.0.19/compiler/check/contracts/requires.blood#L588-L697). Consider:

```blood
fn broken() -> u8
    ensures { result => result == 42 }
{
    0
}
```

`broken()` computes `0`, then hits `ensures_violation`. A checker that considered only successful returns could accept it because there are none. Replaying `broken()` demonstrates the violation.

### Verdicts

- **Proved:** the checker accepts evidence for all obligations under the listed assumptions.
- **Refuted:** a replay demonstrates a violation. For a body failure, the input must satisfy all preconditions. For a trap inside a precondition, the replay must show how evaluation reached that clause.
- **Unknown:** the verifier has neither an accepted proof nor a replayable violation. Report missing evidence, unsupported operations, or exhausted budgets explicitly.

A false precondition excludes an input. An error evaluating that precondition cannot silently exclude it. Contradictory preconditions must trigger a vacuity diagnostic and block `Proved`. A rejected certificate alone says nothing about whether the implementation is correct.

## Trust boundaries

The proof author and proof search tools are outside the trusted base. Users still need to review the contracts, the specifications they reference, and the build configuration. Both checks rely on correct execution of the checker itself, including the compiler, runtime and standard library it uses. There is no mechanized proof of this implementation's soundness or of the bootstrap toolchain.

**Mathematical replay.** For an independently supplied `.ocs`, review the
[fixed signature](kernel/core/signature.blood), [typing](kernel/core/check.blood),
[conversion](kernel/core/convert.blood), [prefix management](kernel/core/module.blood)
and [binary decoding](kernel/core/certificate.blood). The evidence producer
can be wrong or malicious. A digest or cache entry never grants a judgment.
When relying on a statement written in `.proof`, also check how imports,
parsing and elaboration map the intended statement to its core representation.
An error there could direct a correct proof to the wrong question. Standalone
replay bypasses the mathematical frontend and the Blood compiler's BIR model.

**Finite verification.** The checker must confirm that a certificate matches the function body, contract, compiler, model, and assumptions, then check every generated obligation. The resulting claim concerns the extracted BIR. It relies on faithful translation from source, correct interpretation of contracts, an accurate BIR model, a sound checker, and a build that acts on the checker's result.

This includes trusting the proof obligation generator to cover every reachable path. If it skips a branch that traps, every proof it requests could still be valid. The verifier is not a sandbox for running hostile Blood packages or build scripts.

The goal is to remove that assumption. Given **both the original BIR and the certificate**, the checker should use the formal semantics of BIR to verify path coverage independently. The [proposed refinement contract](docs/BRIDGE.md) gives a first target, required evidence and rejection criteria. This connection is future work.

For `midpoint`, an agent could state a theorem in the dependent core about executing the exact BIR of the function. The agent can reason about the average using mathematical integers, but it must also prove that each intermediate result in the actual `u8` computation fits. The kernel checks the resulting proof.

```mermaid
flowchart TD
    accTitle: Long-term design for checking a proof
    accDescr: The checker receives the original BIR and contract directly, along with the proof certificate and formal BIR semantics.
    S[Blood source] -->|Pinned compiler| B[Extracted BIR and contract]
    B -->|Verification engine| C[Proof certificate]
    B --> K[Independent checker]
    C --> K
    M[Formal BIR semantics] --> K
    K -->|Accepts| V[Proved]
```

Proof search may be arbitrarily complex. **Proof checking should remain small, deterministic, and independently auditable.**

### From source to machine code

Native code generation, linking, and the runtime remain outside the first proof. Extending the guarantee requires two separate results:

- **BIR to executable.** Show that each execution of the emitted bytes corresponds to a behavior allowed by the BIR model. The proof must cover proof erasure, optimization, code generation, and linking. It must identify the target processor and operating system, the runtime behavior it models, and any remaining assumptions.
- **Blood source to BIR.** A kernel can check a theorem about BIR even when the compiler translated the wrong expression. Verifying this step requires formal semantics for Blood and its extensions, plus evidence that elaboration and lowering preserve those semantics.

The long-term goal includes verifying Blood's self-hosted compiler. A proof about its source still leaves the question of how the compiler binary was built. Each release should document the trust required to bootstrap it.

### Verified executables

A proof of `midpoint` alone leaves its callers unchecked. A whole-program verdict would require evidence for `main` and all reachable code, including dependencies and the standard library. An ordinary build without proofs carries only Blood's existing guarantees.

The compiler should derive routine safety proofs from Blood's ownership checks. The kernel must check that evidence, including proofs for operations that require [`std.Unsafe`](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/ffi.md#imports-extern-service).

Given a correct trusted base and the stated machine and runtime assumptions, the goal for a verified executable is:

- **Safety by default.** For every input and task schedule, execution must be free of undefined behavior, including out-of-bounds memory access, use after free, and double free. This applies even to functions without written contracts.
- **Functional correctness.** Every execution must meet `main`'s contract. A Blood trap has defined behavior. If the contract rules out traps, the verifier must establish that none can occur.
- **Termination when promised.** A total `main` must finish without trapping under fair scheduling, assuming the runtime's required services respond. A call that can block forever prevents an unconditional termination guarantee.

Resource exhaustion can still abort a run, including at a call that runs out of stack. A verdict alone gives no bounds on time or memory use and no protection against side channels. A proof about I/O describes the requests and responses in the model. For example, a successful write need not mean the bytes survived a power failure.

If a program relies on an unverified [foreign function](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/ffi.md), its contract becomes an explicit axiom. The verdict must list that assumption and stop at BIR. The linked foreign implementation and its interaction with the executable remain outside the proof.

## First milestones

The foundations and compiler experiments can proceed in parallel. The midpoint example tests integration with today's Blood; a dependent core must also support proofs about families of inputs of arbitrary size.

### Foundations

- [x] Specify [typing, computation, and equality rules](kernel/RULES.md#closed-dependent-terms) for a small dependent core.
- [x] Check a length-indexed `append` independently of the tool that generated its proof. Reject an incorrect length claim.
- [x] Demonstrate that replay needs no agent or proof search and that unrestricted Blood recursion cannot enter type checking as logical computation.
- [x] Check [stable sorting, binary search and indexed lookup](docs/PROOFS.md#following-the-sorting-proof) over arbitrary finite lists.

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

### Tests of the verifier

- [x] Compile existing Blood packages unchanged, including functions outside the verified subset.
- [x] Add `@oath` without changing execution. Check that `midpoint(250, 200)` still traps for an ordinary caller and refutes a caller that promises to avoid traps.
- [x] Refute `broken()` even though it has no successful returns.
- [x] Refute the safe midpoint implementation if its postcondition overflows while computing `(lo + hi) / 2` in `u8`.
- [x] Reject a certificate for a different function body or a weaker contract, such as a range-only proof when the exact midpoint is required.
- [x] Reject corrupted certificates and certificates missing a required proof.
- [x] Reject proofs with holes and all attempts to introduce user axioms.
- [x] Detect contradictory preconditions such as `lo < hi && hi <= lo`. Flag the proof as vacuous and withhold `Proved`.
- [x] Return `Unknown` for unsupported operations and exhausted proof budgets. Keep all required targets in the report.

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
