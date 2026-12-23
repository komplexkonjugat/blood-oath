# A proposed refinement contract for Blood functions

**Design for a later milestone.** There is currently no rule connecting an
`oath.core` theorem to executable code. A successful `proof replay` says
nothing about an `@oath` function, even if the functions share a name.
Likewise, a finite verification result cannot introduce a mathematical axiom.

## First target

Use the existing [midpoint example](../examples/midpoint.blood). The first
contract should relate the exact linked, loop-free BIR for `example.midpoint`
to a natural-number specification. Restrict parameters and results to owned
scalar values with a checked representation relation. Require no services,
declared failures, mutable references, arenas, foreign calls or unlinked
bodies anywhere in the call graph. Reject unsupported instructions before
constructing a claim. This matches the narrow boundary of the current
[finite model](../oath/model.blood).

Write `repr8(b,n)` for the unsigned decoding of the eight bits `b` as
`n : Nat`, with `n < 256`. The specification for a permitted pair is

```text
lo < hi
lo <= m < hi
m + m <= lo + hi < m + m + 2
```

The sums here are mathematical. The relation to the machine result must
cover the actual widths and overflow modes at every instruction, including
contract evaluation. A proof of these inequalities for an ideal midpoint
cannot justify computing `(lo + hi) / 2` in a checked byte. That program
traps on `(128,192)` despite the mathematical result fitting.

### Required judgment

The consumer supplies a linked BIR envelope `M`, entry `f`, source clause
mapping, model version, declared input domain `D`, representation relations
and mathematical specification `S`. For every well-represented argument:

1. Evaluate entry preconditions in order with the actual short-circuit
   behavior. Show that each reached guard terminates without a trap, and
   that the conjunction admits **exactly** `D`. Include one admitted witness.
2. On admitted inputs, show that evaluation from the actual entry block
   terminates. Every reached instruction, branch, jump and direct call must
   have a rule. Account for both successors of every reachable conditional,
   including paths that cannot return normally. Infeasibility needs proof.
3. Distinguish normal return, precondition exclusion, declared failure and
   trap. A failed callee precondition is a violation. Check all postcondition
   computations. Prove that every admitted execution returns a represented
   value `m` satisfying `S`. No stuck execution or exceptional exit qualifies.
4. Bind the exact BIR, function and reachable callees, clause identities and
   source spans, overflow modes, model, proof statements and representation
   definitions into one reviewed subject. Preserve the compiler revision,
   wire version, target, image identity, inputs and standard library identity.
   The checker must independently recover the objects referred to by hashes.

One route is a bounded decoder for the supported BIR subset, plus a small
step relation and a total evaluator for acyclic graphs in mathematical source.
Replay would reconstruct the syntax of `M`, check a coverage and evaluation
theorem about **that syntax**, and apply its refinement lemma. If translation
to that syntax is trusted initially, enumerate the trusted adapter and test
each constructor. Longer term, prove a decoding relation to the envelope.
Keep the mathematical kernel independent of the compiler and filesystem.

The finite verifier may supply candidate lemmas about bit operations. To
use one inside the dependent judgment, provide a rechecked derivation about
the same circuit and prove that the circuit denotes the BIR operation. An
alternative is to check a combined external judgment with both premises and
an explicitly reviewed composition rule. There is no `proved_by_hash` rule.

## Deliberate exclusions

- **Ownership.** The pinned [upstream security policy](https://github.com/anomalyco/blood/blob/v0.0.19/.github/SECURITY.md#what-blood-does-and-doesnt-protect)
  documents gaps in the ownership checker. Compiler acceptance cannot serve
  as memory-safety evidence. Adding borrows, allocation or mutation requires
  a state model, a representation invariant and explicit proofs of aliasing,
  permissions, lifetime, move and cleanup obligations.
- **Effects and failures.** In a later contract, `needs` must identify a
  service model and admissible responses and traces. Each `fails` variant
  needs an exceptional postcondition. Include cleanup on structured exits,
  traps that skip cleanup, and authority to use each resource. Adding
  concurrency also requires a scheduler and interference semantics.
- **Compilation.** A BIR theorem still relies on extraction and lowering.
  Proving source elaboration, erasure, optimization, instruction selection,
  linking, runtime behavior and native execution are separate projects.

## Upgrade and rejection gates

Pin Blood, its archive digest, the small [integration patch](../integration/blood-0.0.19.patch)
and the supported BIR version. At any upgrade review the changes in
[linking](../oath/link.blood), clause lowering, instruction semantics,
evaluation and wire decoding. Require the ordinary Blood and BIR regressions
and new fixtures for every admitted operation. Mutate a reachable trap,
branch target, guard, span, call target, overflow flag, width and effect row.
Each mismatch must block reuse. An unsupported version, unavailable callee,
uncovered path or resource refusal leaves the proposed claim unproved.
