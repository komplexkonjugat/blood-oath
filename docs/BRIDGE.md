# From linked Blood code to a core statement

What would go wrong if `example.midpoint_u32` returned `lo` instead of
the average? It would still return an index inside every nonempty range.
Checking only that weaker promise would miss the bug. Blood Oath
checks the actual contract branches **and** an independent specification
of the returned value and input domain for each published midpoint.
For other scalar functions, the consumer can also choose an external
[Oath that pins the domain and result function](FROZEN.md). Both modes reconstruct
the same linked instructions and arithmetic guards. For [read-only
slices](SLICES.md), the caller must justify the precondition of that
same midpoint at every visit, including the last one before the loop exits.

See the complete checked goals for [u8](goals/midpoint.txt),
[u32](goals/midpoint_u32.txt), [adjacent inputs](goals/singleton.txt)
and the [first-true scan](goals/first.txt).
To print the goals for your own build, run from the repository root after
`blood run integration/build.blood -- --dist` or [full verification](../README.md#reproduce-full-verification):

```sh
build/bin/blood-oath replay examples example.midpoint build/bin/proofs/midpoint.ocp --dump
build/bin/blood-oath replay examples example.midpoint_u32 build/bin/proofs/midpoint_u32.ocp --dump
build/bin/blood-oath replay examples/remaining.blood demo.remaining build/bin/proofs/remaining.ocp --dump
build/bin/blood-oath prove examples example.singleton --dump
build/bin/blood-oath replay examples example.first build/bin/proofs/first.ocp --dump
```

The [printer](../oath/dump.blood) expands the checked declaration tables
after verifying the indicated library prefix. It refuses to abbreviate an
oversized term. `v0`, `v1`, … name binders from the outside in. `entry_`
and `live_` carry the two halves of the subject digest, so these labels can
change across builds. The [replay driver](../integration/replay.blood)
checks both labels against the current subject and compares the remaining lines
with the published dumps for both midpoints and `first`. The
[CLI test](../integration/cli_tests.blood) makes the same comparison for
`singleton` on a zero-budget cache hit.

## What Replay establishes

1. **Identify the program.** [Capture](../oath/selection.blood) and
   [prepare](../oath/compiler.blood) the selected Blood source. The compiler
   must observe that snapshot. Marked functions can share a read-only
   checkout. For each target, [link](../oath/link.blood) the actual reachable
   units without external bodies or gap stubs. Serialize and strictly decode
   Blood 0.0.23's BIR v31 envelope, including its frames. Check the entry
   and recover the source item and ordered contract sites of every linked
   function. [Trap coordinates](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/drive/qv2/import.blood#L948-L978)
   come from the same import sites and definition name as the source text.
   For a single file the temporary package declares the export
   symbols found in parsed `@export` attributes. This leaves the source
   unchanged.
2. **Rebuild the question.** Symbolically [execute](../oath/trace.blood) the
   decoded program, select the [consumer policy](../oath/policy.blood),
   [translate ordinary entry clauses](../oath/contract.blood) and
   [construct the obligations](../oath/bridge.blood). In contract mode the `oath.subject.v2`
   binding covers the Blood Oath and Blood versions, Blood revision, compiler
   image, model `oath-bir-v4`, checker, the five scalar library pins, standard store,
   empty axiom list, selected target, linked definition identities and text,
   and digest of the linked envelope. The goal includes the instructions'
   actual operands, branch conditions, failure edges and returned value.
   For an Oath, [bind the approved Oath hash to the implementation](FROZEN.md#what-identifies-the-result).
3. **Compare and check.** For a contract, recover the required number of declarations
   from the supplied OCS, re-encode that prefix and [verify its pin](../oath/evidence.blood).
   Append only the reconstructed suffix. [Compare the entire OCS](../oath/replay.blood#L126-L154)
   byte for byte, decode the matching OCP and start
   [`check_module`](../kernel/core/module.blood) with empty globals. It
   checks all types, transparent definitions and opaque theorem proofs
   in order. Even a further *true* declaration changes the expected OCS.
   For an Oath, [check the graph](../oath/frozen_replay.blood)
   with the pinned machine prefix, consumer-selected specification and
   reconstructed root. Private proof modules may appear between the
   specification and the root. For [substitution](FROZEN.md#check-a-substitution)
   also reconstruct the second root and the ordered equality theorem.
   Every module passes `check_graph` together.
4. **Check a concrete return.** Replay the exact admission witness in
   the symbolic model and Blood's evaluator. Check the returned type and
   value. For a substitution, repeat this step for the other implementation.
   Only then report `PROVED` and any available domain counts.

Automatic proofs, [attached derivations](PROOFS.md#attaching-a-proof-to-a-blood-function),
named and marked cache hits and explicit source Replay all use these steps.
`--budget 0` disables new proof search while retaining every Replay check.
Changes to the model or compiler image require fresh linked certificates
and counterexamples. Proof generation can use the installed library
proofs. Replay does not need them. The 32-bit
[decision diagram library](../prover/README.md) is outside the verifier's
dependency graph. Neither a diagram verdict nor a legacy `OATH1` file
can authorize a proof.

In v31 each [slot](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/bir/types.blood#L96-L97)
has an optional `pres_local` field. Blood uses [run-length encoding](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/bir/types.blood#L792-L861)
for ownership states at block entry and [bounds their expansion](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/bir/bir.blood#L365-L381)
when decoding. Blood Oath hashes the entire envelope and derives the program
from the decoded functions. The [mutation fixtures](../oath/bridge_tests.blood)
read each frame to its end, preserve the ownership annotations, update
the return annotation when the register changes and decode the rebuilt
envelope again. Unmodified controls reproduce the original bytes. The
decoder rejects v29 and v30 tags at byte offset 4.

| Prefix | Declarations | SHA-256 of the entire encoded prefix |
|---|---:|---|
| [bridge](../math/bridge.proof) | 125 | `71d0f7e6618b2c68e53ec300418fbc31ea8a3625184208c64830cc0c6de9f575` |
| [iteration](../math/iteration.proof) | 146 | `613e28947be352f768c29c728a5c022299f3f38fb87a6fe18a2875f12978839a` |
| [machine](../math/machine.proof) | 202 | `b4aae79a14126aacb79384417efaf79e2f90089a75e91ce09fb76200903c1c13` |
| [loops](../math/loops.proof) | 219 | `2ff93deb03e9477514379a3786d21b27491ca851f0f997ad2173a9d9b8367649` |
| [recursion](../math/recursion.proof) | 240 | `4476708d642e34f64b396752845eb537086350bf29b8dd6d33a7f43ad44306d0` |

`machine` extends `bridge` with binary digits, multiplication, Euclidean
division lemmas, polynomial identities and correctness on a pinned domain. The
[prefix selection](../oath/evidence.blood) uses it for Oath graphs and
for unsigned scalar contracts that need multiplication, left shift or compact numerals,
including an admission witness just above 64. A scalar loop contract uses
the entire `loops` prefix. A loop under an Oath or [substitution](FROZEN.md#check-a-substitution)
shares `machine` and imports the 17 additional declarations as a separate
module. A recursive contract uses the full `recursion` prefix. Recursive
Oath graphs add the last 21 declarations as a module importing
`loops`. Scans keep `iteration`.

The [immutable library](../oath/view_library.blood) uses three segments:
`machine`, the 17 additional declarations of `loops`, then 175 more from
[views](../math/views.proof). `views_base` is the SHA-256 of that last
segment's **local OCS**:
`707d5a09ca2173caae40573f6020cdf051a166c70c22ed5179bc1f64eb7f5c7a`.
The verifier checks its import edge and the two earlier pins separately.
The [standalone graph](../integration/graphs.sha256) for the same 394
declarations retains all 25 source modules, with different framing.

`proof replay SPEC.ocs CERT.ocp` and the [independent Lean reference
checker](../lean/README.md) check the certificate against the chosen
statement file without access to the source. Use `replay PATH FUNCTION
CERT.ocp` to establish the source binding as well.
The same distinction holds between `proof replay ... --dag` and
[`replay ... --frozen ... --expect-claim ...`](FROZEN.md#prove-and-replay).

## Independent scalar validation

Export the program together with a named proof:

```sh
build/bin/blood-oath prove examples example.midpoint_u32 \
  --out build/midpoint_u32.ocp --emit-bir --json
```

The [CLI](../oath/main.blood) writes `build/midpoint_u32.bir` beside the
statement and certificate. The bytes are the complete envelope retained by
the [linker](../oath/link.blood). The CLI checks their `oath.bir.v1` digest
against the report's `bir` field before writing. This also works for
[Oath proofs](FROZEN.md#prove-and-replay) with `--out NAME.ogp` and for
proved cache hits. For [scalar](PRIMES.md#the-wrong-mask) and
[slice](SLICES.md#refute-a-slice-implementation) counterexamples, use
`--counterexample` with `--out NAME.ocv --emit-bir` to export the failing
program too. Contract refutations and refusals write no new envelope. Use
fresh paths: an earlier file can still exist after an unsuccessful command.
Source Replay always reconstructs the program itself.

The distribution includes thirteen scalar `Report` envelopes and nine
[immutable `Library` envelopes](#immutable-library-entries) in `proofs/LINKED.sha256`.
The [Lean verification run](../lean/README.md#reproduce-the-full-comparison)
checks each against its packaged proof and separately selected
[contract or Oath](../lean/Checks/Claims.lean):

| Envelope | Blocks | Result in the Lean machine | Admission witness or counterexample |
|---|---:|---|---|
| `remaining.bir` | 6 | On byte pairs with `x+y ≤ 60`, return `60-x-y`; deny every other pair. | `(0,0) → 60` |
| `midpoint_u32.bir` | 14 | On `lo < hi`, return `⌊(lo+hi)/2⌋` satisfying `Mean`; deny every other `u32` pair. | `(0,1) → 0` |
| `double.bir` | 1 | On `0 ≤ x ≤ 1000000`, return `2*x` as a nonnegative `i64`. | `5 → 10` |
| `countdown.bir` | 11 | On positive bytes, finish with `0`; deny the zero input. | `1 → 0` |
| `repeated.bir` | 6 | On `0 ≤ x ≤ 1000000`, finish with `2*x` by repeated addition. | `3 → 6` |
| `recede.bir` | 10 | On positive bytes, finish with `1`; deny zero. | `1 → 1` |
| `bisect.bir` | 1 + 5 | On `0 ≤ x ≤ 1000000`, finish with `2*x` using sibling calls. | `5 → 10` |
| `split.bir` | 2 + 6 + 1 | On `0 ≤ x ≤ 1000000`, finish with `2*x` using a returned pair. | `5 → 10` |
| `trial.bir` | 17 | Count the primes through `n` for `0 ≤ n ≤ 10000000` by trial division. | `6 → 3` |
| `sieve.bir` | 26 | Count the primes through `n` for `0 ≤ n ≤ 1000000` with a byte sieve. | `6 → 3` |
| `stride.bir` | 26 | On the selected input, return 4 where the [specification](PRIMES.md) requires 3. | `6 → 4` |
| `packed.bir` | 21 | Count the primes through `n` for `0 ≤ n ≤ 10000000` using one bit per odd number. | `6 → 3` |
| `mask.bir` | 21 | On the selected input, return 5 where the [Oath](PRIMES.md#the-wrong-mask) requires 4. | `9 → 5` |

Lean [decodes the octets](../lean/Oath/BIR/Decode.lean), follows both
successors of every branch and reconstructs arithmetic guards even for
inferred operations. It compares expanded transparent bodies and the
required theorem statements after relocation. The [adequacy proofs](../lean/README.md#scalar-bir-adequacy)
derive finite, unique executions with those results. They use no trace,
obligation dump or verdict from the Blood translator.

The [loop proofs](../lean/README.md#structured-loops-and-substitution)
recover the cut and live state from the decoded instructions. They use
a visit count extracted from the checked mathematics to prove termination.
The `equiv` graph together with `repeated.bir` and `double.bir` proves
equal normal returns and both admissions. The [call proofs](../lean/README.md#direct-calls-and-recursion)
do the same for `bisect-split` using a call-depth bound on each side.
The [prime comparison](../lean/Checks/PrimeTests.lean) checks `trial-packed`
against both linked programs and the full prime-counting domain.
The [scan](#one-bounded-loop) has no independent execution theorem here. Source lowering,
matching trap origins to written clauses, file and subject identity,
agreement of the model with Blood's implementation, and code generation
remain separate obligations.

By default the independent workflow checks these concrete premises by
compiled Lean execution. `--full-artifacts` additionally discharges them
by kernel reduction for the first eight scalar programs and two scalar comparisons.
See [what the independent checks cover](../lean/README.md#what-the-independent-checks-cover).

### Translator faults

The [scalar](../oath/translation_tests.blood), [owned](../oath/owned_fault_tests.blood),
[word](../oath/word_fault_tests.blood) and [immutable](../oath/view_fault_tests.blood)
controls deliberately change the translation and regenerate certificates.
Each control has to pass four tests: both standalone checkers accept the
mathematics, the statements match the intended *faulty* computation,
independent validation against the actual BIR fails, and a concrete
execution disagrees with the faulty prediction. Source Replay refuses
the mismatch even with fresh checksums.

- Remove only the `x+x` guard from both `double` goals. Keep the input
  representation guard, value expression, specification and admission witness.
  At `2^62` the faulty mathematical run returns `2^63`. The diagnostic
  trace, which masks arithmetic to 63 bits, reports `0` after the same
  omission. The actual checked addition traps in both Blood's evaluator
  and the Lean machine. This input lies outside the approved domain.
  The test detects a missing obligation even when the approved result
  still holds.
- Swap the entry branch targets in the linked `midpoint_u32` envelope.
  A translator reading them backwards can reissue the original proof under
  the new subject. The machine now denies `(0,1)`. Lean proves that every
  module accepted by its standalone checker fails validation for this envelope
  and admission witness, regardless of the declaration labels.
- Change the `double` envelope's single checked addition to checked
  multiplication. The test specification requires `x*x` throughout the
  nonnegative `i64` range. Omit only the product guard. Admission at 5
  still works. At `2^32` the faulty mathematical run returns `2^64`
  and the masked diagnostic trace reports `0`. Blood's evaluator and
  the Lean machine report overflow. Lean retains origin 0.
- Keep both arithmetic guards in `repeated`, but pass `total` in place
  of `total+2` on the back edge. A proof for the test specification
  `D(x) = (x = 1)`, `S(x) = 0` now passes standalone Check. At the admitted
  input the real loop returns 2, while the stale transfer gives 0.
- Omit the addition guard **after** the recursive return in `rise`.
  The faulty run gives `2^63` at `2^63-1`. The machine traps on
  overflow at origin 8.
- Read the first component of `field`'s recursive result in place of
  the second. At 5 the proof predicts 1. The machine returns 2.
- Erase a discarded `xs[0]` before `return 1`. The faulty run still
  returns 1 for an empty slice. The load traps at origin 1.
- Keep the caller and direct call ID, but use the proof for a different
  scalar body. The two leaves agree on the admission witness. On `[0]`
  the real caller returns 0 where the proof predicts 1.

Six more controls use two small linked programs. In
[`cells`](../lean/Checks/owned/cells.blood), the two-byte array starts
at zero. The program writes `1` at `3 % n` and reads at `n % 3`.
[`nest`](../lean/Checks/owned/nest.blood) writes inside the inner loop
and reads after both loops finish.

| Fault in the translated run | Input | Faulty answer | Actual BIR outcome |
|---|---:|---:|---|
| Omit the divisor guard on `3 % n` | 0 | 1 | Division by zero |
| Omit the store bound | 4 | 0 | Bounds trap at the write |
| Omit the load bound | 2 | 0 | Bounds trap at the read |
| Write at `n` instead of `3 % n` | 1 | 1 | 0 |
| Read the array from before the write | 3 | 0 | 1 |
| Restore the initial array when resuming the outer loop | 1 | 0 | 1 |

The eight [word controls](../lean/Checks/WordCases.lean) include two
deliberately false compiler inferences. A failed inference leaves a
proof gap. Reporting a runtime trap for either case would be incorrect.

| Fault in the translated run | Input | Faulty answer | Actual BIR outcome |
|---|---:|---:|---|
| Narrow to 8 bits in place of 16 | 1 | 0 | 256 |
| Forget to narrow the left shift of a byte | 16 | 0 | 1 |
| Sign-extend a right shift of `255u8` | 1 | 1 | 0 |
| Omit the checked shift guard | 8 | 0 | Shift count out of bounds |
| Omit the inferred shift guard | 9 | 0 | Proof gap |
| Replace bitwise AND with OR | 0 | 0 | 1 |
| Overwrite the byte instead of setting its low bit | 0 | 1 | 3 |
| Omit the store bound because the read at `n % 2` succeeded | 2 | 2 | Proof gap at the store |

[Refusal](../lean/Refusal.lean) proves that no certificate accepted
standalone can validate in the 21 in-domain cases. The out-of-domain
overflow rules out every graph matching the altered entry obligation.
For the word cases the theorem covers every envelope decoding to the
specified program. Compiled Lean compares literal bytes on every run;
[WordReplay](../lean/WordReplay.lean) also proves those decoder equations
by kernel reduction with `--full-artifacts`.

## Immutable Library entries

The [slice Oath manifest](SLICES.md#separate-safety-from-sortedness) selects
Blood's `Library` ABI. The [linker](../oath/link.blood) selects the
entry explicitly, sorts reachable units by identity, refuses gaps and
stubs, and serializes the actual v31 envelope with its frame plans.
There is no synthetic argument parser. The [closure check](../oath/view_link.blood)
matches each function, reference, name and linked unit by **definition
ID**. A table row number is insufficient. It requires a plain frame
plan, no external bindings or service dependencies, checked bounds and
the selected entry at definition 0. The envelope is limited to 65,536
bytes and eight distinct types. Different fixed array dimensions use
different type entries.

The [frame checks](../oath/view_trace.blood) admit borrowed `[u32]` and
`[u32;N]` parameters, `u32` and `u64` words, local scalar state and
one optional structured loop. The entry must have a view and return a
word. A view keeps its original parameter identity on every visit.
`SliceLen` reads a `u64` length; a projected load has one `u64` subscript
and a `u32` element. The ownership copy and instruction must agree on
the entire place, including the bound. Taking, storing, returning or
passing on a view, mutable borrows and nested projections are refused,
including on untaken paths. A scalar `u32` widens exactly to `u64`;
`u64 → u32` truncation computes the low 32 bits. To use the original
length after truncation, the proof must establish that it fits.

Every load adds a [guard](../oath/bridge.blood), even when its result is
discarded. For subscript `i` and length `n`:

| Bounds annotation | Required on this path | Failed concrete check |
|---|---|---|
| `Checked` | `i < n` | Bounds trap |
| `Proved` | `i < n` | Unjustified compiler fact: `UNKNOWN` |
| `IndexMax(m)` | First `i ≤ m`, then `i < n` | A false maximum gives `UNKNOWN` even when `i ≥ n`; a valid maximum leaves the usual bounds trap. |

This order matters when an inferred maximum and the runtime bound both
fail. The [observer](../oath/observe.blood) checks the inference first.
The [evaluator adapter](../oath/view_observe.blood) materializes each
slice as a heap buffer and view, each array as a record. It compares
the complete normal word or trap kind, function and origin. A failed
callee precondition blames the caller and preserves the failed clause.
An unsupported execution, false inference or exhausted budget cannot
establish a trap.

### From a scalar proof to a caller proof

One direct, nonrecursive `(u32,u32) → u32` leaf is supported. For a
positive verdict it must realize the full `Midpoint` specification:
admit exactly `lo < hi` and return the floor average in `[lo,hi)`.
The [leaf check](../oath/view_leaf.blood) works as follows:

1. Link the unit selected by the call ID separately under `Report`.
   Check its reference and compare its executable frame to the `Library`
   row after type and definition relocation. Keep the instruction origins,
   ownership operations and control flow.
2. Reconstruct the scalar module from this `Report`, including the linked
   clauses, independent `Mean` policy and `(0,1)` admission. For a supplied
   `.ocp`, compare its sibling `.ocs` in full. Check the original module
   and confirm the concrete return. An adjacent-only contract cannot
   provide the required coverage.
3. Relocate the suffix into a module importing `machine`. Append the
   transparent `leafCode` reconstructed from the scalar execution.
   The [graph](../oath/view_graph.blood) instantiates the caller's open
   `entry` and `live` proofs with that run and its theorem. The consumer
   rebuilds both open and closed statements. `check_graph` rechecks every
   proof under its own imports, including the relocated leaf.

At each call the caller must prove both word bounds, `lo < hi` and normal
return. [Substitution](../oath/view_equiv.blood) compares two distinct
implementations with the same relocated caller frame. The final theorem
is ordered and requires equal normal results whenever the safety domain
holds. Exact results only on sorted inputs would leave this obligation
open on unsorted inputs.

The [worked examples](SLICES.md) cover four search implementations, two
comparisons, `first_diff` and four refutations. Compiled Lean independently
[decodes and validates](../lean/README.md#immutable-views-and-calls) all
nine envelopes and checks both comparisons using the two corresponding
envelopes in order.

## Control flow and arithmetic

The scalar `Report` translator accepts a pure fragment of `()`, `bool`, `u8`, `u16`,
`u32`, `u64` and, under a pinned Oath, nonnegative `i64`, with at most
**64 input bits** in total. Blood's reporting entry ABI further restricts
parameter types. Scalars carry both width and signedness.
Loads, stores, takes, copies, drops, register destinations, slot and block
indices, scalar literal tags and values are checked locally. Uninitialized
reads fail. Word literals must be representable. Values above 64 use
[compact binary notation](PROOFS.md#large-naturals); a signed literal
with its high bit set is refused.

Blood 0.0.23 permits [integer truncation in runtime contracts](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/check/contracts/requires.blood#L119-L124).
The [scalar translator](../oath/trace.blood#L282-L311) accepts unsigned
extension to a strictly wider integer, including widening to a nonnegative
`i64` under an Oath. A bitcast from a nonnegative `i64` to `u64` preserves
the value. The reverse conversion requires the high bit to be clear.
A set high bit leaves the profile without a runtime trap. A
[regression test](../oath/bridge_tests.blood) links `u16` to `u8`
conversions in both `requires` and `ensures` and checks that truncation
changes the obligations.

A branch saves the complete calling stack and the other successor on a
last-in, first-out stack. A call saves the caller's next instruction. A
nested return assigns its value to that caller's destination. Only an
outermost return ends the run. Each path tracks active blocks in each
frame, and each call checks the active functions. A join can jump to a
lower-numbered block. Only the [scalar loop](#scalar-loops) and
[scan](#one-bounded-loop) rules accept a block back edge. A direct
self-call uses the separate [recursion rule](#direct-recursion).

The compiler lowers contracts to branches and traps. Matching the set of
trap locations alone would miss a jump around an `ensures`. For each such
branch the failure block must be empty before its trap, the kind and span
must match the next source clause, and the condition's last definition in
the branching block must carry the same origin. On a success edge the
clause count advances. A return must have passed every clause. This handles
split promises and short-circuit conditions. The verifier also reconstructs
ordinary entry predicates from the source. [Mutation tests](../oath/contract_tests.blood)
change a comparison, the returned register or an overflow check without
moving the contract traps. The execution changes while the written
predicate stays fixed.

The [arithmetic library](../math/unsigned.proof) represents an unsigned word by
`n : Nat` with `Fits(w,n)`, meaning `n ≤ capacity(w)`. The
[capacity lemmas](../math/capacity.proof) give `capacity(w) + 1 = 2^w`.
A zero extension preserves the represented value. A Boolean return uses
its bit; unit uses zero. Comparisons, Boolean negation and branches act
on the represented operands. A guard belongs to the path reaching the
instruction, including instructions in contract checks. For nonnegative
`i64`, `I64Nat(n)` means `n ≤ capacity(63)`, so the effective magnitude
width `w` in the table is 63. Its interface width remains 64.

| BIR operations | Value in the model | Obligation on that path |
|---|---|---|
| `IntAddChecked`, `IntAddNoWrap` | `add(x,y)` | `x + y ≤ capacity(w)` |
| `IntMulChecked`, `IntMulNoWrap` | `mul(x,y)` | `x * y ≤ capacity(w)` |
| `IntSubChecked`, `IntSubNoWrap` | truncated `sub(x,y)` | `y ≤ x`; also `sub(x,y) ≤ capacity(63)` for `i64` |
| `IntDivChecked`, `IntDivNonZero` | `right_size(x)` for unsigned literal 2, otherwise `quotient(x,y)` | `0 < y` |
| `IntRemChecked`, `IntRemNonZero` | `remainder(x,y)` | `0 < y` |
| `IntAddWrap`, `IntSubWrap` | `wrap_add` subtracts the modulus on overflow; `wrap_sub` adds it before a borrow | represented unsigned operands in contract mode |

Under a scalar Oath, `/` requires a positive constant divisor. `%` accepts
a variable divisor and refuses literal zero. Both `IntRemChecked` and
`IntRemNonZero` produce the `0 < y` obligation, only on paths that reach
the operation. Zero causes a trap for the checked opcode and a proof gap
for the inferred opcode. Oath verification refuses wrapping operations.
A negative signed difference leaves the
representation, even if Blood can return that value normally. It cannot
establish a trap. `IntMulWrap`, arbitrary casts,
mutable parameters, effects and unsupported control flow give `UNKNOWN`.
Even in the translated subset, automation is incomplete and resource-bounded.
See the [concrete limits](../kernel/RULES.md#what-the-consumer-checks).

### Fixed-width words

The scalar translator checks the operand types and widths before
constructing the following [word expressions](../oath/words.blood).
Here `w` is the result width, one of 8, 16, 32 or 64. `x` and `y`
are unsigned for bitwise operations. Narrowing also accepts a represented
nonnegative `i64`.

| BIR operations | Result | Additional requirement |
|---|---|---|
| `IntTrunc` | `x % 2^w` | Strictly smaller unsigned destination |
| `BitAnd`, `BitOr` | Combine corresponding low bits for `w` positions | Same word type |
| `ShlChecked`, `ShlInRange` | `(x * 2^k) % 2^w` | `k < w` |
| `ShrChecked`, `ShrInRange` | `x / 2^k` with integer division | `k < w` |

Shifting `16u8` left by four returns zero. The high bit falls out of the
byte. Shifting it by eight fails the count guard: a checked instruction
traps, while an invalid `InRange` annotation leaves a proof gap. Counts
are never reduced modulo the width. [Written contracts](../oath/contract.blood)
also require defined counts. Signed shifts, wrapping shifts, XOR and the
population-count instruction are outside this profile.

The [proof library](../math/words.proof) gives names to these definitions.
`bit_zip` takes the low bit of each operand, combines them, and recurs
on the integer quotients by two with one fewer bit left. The verifier
builds the same expressions directly from the existing arithmetic prefix.
A proof author cannot change a bit operation by redefining a library name.
See [how to prove a bit test](FROZEN.md#prove-a-bit-test) for a worked
example using `band_fold` and `bor_fold`.
[Lean](../lean/Oath/BIR/Words.lean) relates these expressions to the
machine's unsigned operations and proves that a single-bit update leaves
every other bit unchanged. See [the packed sieve](PRIMES.md#what-each-bit-means)
for a read and a separately guarded write to the same byte.

## Domain, safety and result

The [execution library](../math/run.proof) distinguishes `returned(n)`,
`denied` and `fault`. Only a failed **entry** precondition in contract mode can produce
`denied`. A trap evaluating that precondition, a failed callee requirement,
a failed promise or a false arithmetic guard produces `fault`. In the
following equations, `d` is the required domain predicate, `P` the result
specification and `t` the run derived from the program:

```text
Total(d,t)      = (normal(t) = d) ∧ (excluded(t) = ¬d)
Correct(d,P,t)  = Total(d,t) ∧ (d = True → P(value(t)))
OnDomain(d,P,t) = (d = True → (normal(t) = True ∧ P(value(t))))
Admitted(d,t)   = (d = True) ∧ (normal(t) = True)
```

`fault` satisfies neither possible classification in `Total`. An
`Admitted` theorem on a specific assignment prevents an empty domain.
For runs without a visit parameter, ordinary contract verification
requires `Correct`. The
[Oath entry](../oath/frozen.blood) requires `OnDomain` for **all**
natural arguments, with `P(r)` the equality `r == S(x)`. Its run starts
by guarding the representability of every input and includes all linked
contract checks. If `D(x)` holds, even entry exclusion violates this
obligation. Outside `D` the result and all failure behavior are unconstrained.
Both modes require `Admitted` for a positive verdict. The [scalar loop
statements](#scalar-loops) package the corresponding results with visit
counts.

### Written clauses

For an ordinary entry the consumer parses the linked source item and
checks the ordered clause spans again. Its [translator](../oath/contract.blood)
builds two terms for each expression: a value and a Boolean saying that
evaluation is defined. The linked signature supplies the parameter and
result widths. The execution term comes separately from the BIR operands,
checks and control flow.

- Use scalar parameters, an unshadowed result binder, `()`, `true`, `false`
  and representable unsigned decimal literals. A bare decimal needs an operand
  that determines its width. Suffixes `u8`, `u16`, `u32` and `u64` are
  supported.
- Use `!`, `&&`, `||`, equality, inequality, unsigned order, `+`, `-`, `*`,
  `/`, `%`, `&`, `|`, `<<` and `>>`. Arithmetic inside a contract stays
  checked under `@overflow(wrap)`. A shift count must be smaller than
  the word width.
- `.to_u8()`, `.to_u16()`, `.to_u32()` and `.to_u64()` must change the
  width of an unsigned word. Widening preserves the value. Narrowing
  retains the low bits: `257u16.to_u8()` gives `1`. Calls to other
  functions, conditionals, statements and ambiguous widths cannot supply
  a positive entry specification.
- Clauses of each kind are joined in source order like `&&`. For `a && b`
  the value is `both(a,b)` and the right guard is required only when `a`
  holds. For `a || b` the value is `Choose(Bool,a,True,b)` and the right
  guard is required only when `a` fails. Both require the left guard.
  For instance `x == 0 || 1 / x <= 1` is defined at zero. Reversing the
  operands reaches division by zero.
- `d` is the value of all `requires` clauses (default `True`). Their
  definedness guards the **whole** execution: undefined arithmetic cannot
  justify an exclusion. For `ensures`, `P` requires both definedness and
  truth at a fresh `r : Nat`. A Boolean is decoded as `0 < r`; unit is
  represented by zero. Only an entry without promises can use `AnyValue`.

The [two `remaining` examples](PROOFS.md#attaching-a-proof-to-a-blood-function)
illustrate why guards can appear twice. The sum `x + y` must fit in `u16`
in the written domain and again in the BIR evaluation of the precondition.
One derivation can discharge both occurrences.

### Admission and counts

The [count recognizer](../oath/policy.blood) compares the **entire**
translated domain with a few forms: all inputs, a flag or its negation,
a positive word, a word below a literal, or an ordered or adjacent pair
of equal-width words. These retain exact counts and fixed admission witnesses.
`x > 0 && x < 10` does not match the positive-word form. For a general
predicate the report still gives the total input count, and JSON uses
`"unavailable"` for both `proof.admitted` and `proof.excluded`.
`Correct` still partitions every input and `Admitted` still requires a
specific normal return.

For general domains the consumer [probes](../oath/observe.blood) zero,
unit vectors, small values, literal neighbors, representable corners and
a bounded product of coordinates, in a fixed order. The first normal
return determines the `live_` statement. This happens even with proof
search disabled. For example, `x > 64` over a byte selects 65. Failure
to find an admission witness gives `UNKNOWN`. An Oath specifies the
admission witness in its Oath manifest and leaves all cardinalities unavailable.

### Published policies

The two published midpoint targets require their declared widths, the
ordered domain **and** `Mean`. These names set a minimum requirement in the
consumer. They never select a proof. [Proof production](../oath/automation.blood)
uses the expressions actually present. Changing the contract to admit
only adjacent inputs cannot discharge the original obligations. The separate
[`example.singleton`](goals/singleton.txt) proves its smaller domain.
Its 20 blocks and 42 instructions include a short-circuited precondition:
block 2 computes `hi - lo` only after `lo < hi` succeeds. Block 6 tests
the joined Boolean, with a precondition trap at 17. The body returns
`lo`; blocks 18 and 19 trap on failed postconditions. Subtraction, widened
addition and division each carry an inferred guard.

## Both linked midpoints

The [two Blood implementations](../examples/midpoint.blood) each link
to one function with 14 blocks, 38 instructions, five branches and three
contract traps. The observed paths explain the printed terms:

| Blocks | Contribution |
|---|---|
| 0, 11 | Test `lo < hi`; a false result excludes the pair. |
| 1 | Guard subtraction `hi - lo`, division by 2 and the final narrow addition. |
| 2, 4, 5, 6, 7, 3, 8, 12 | Short-circuit the two interval tests. Both 5 → 3 and 7 → 3 are acyclic. A failed promise faults. |
| 9, 10, 13 | Widen result, `lo` and `hi`; guard widened addition and division; compare the returned register with the widened average, then return or fault. |

All five arithmetic guards are required even though the linked compiler
marks the operations `NoWrap` or `NonZero`. A false inferred fact is an
evaluator gap. A false checked guard can instead yield a concrete trap.

For `w ≥ 2`, `all_widths` quantifies over bounded naturals `lo` and `hi`.
The lower bound on `w` makes the literal divisor 2 representable. On the
admitted path, `restore` gives `lo + sub(hi,lo) = hi`. The difference is
positive; its floor half is smaller than the difference. Adding `lo` back
therefore gives `lo ≤ m < hi`, so the narrow addition fits. `half_shift`
and `translate_half` relate that value to the floor half of `lo + hi`.
`half_sum` and `balanced` in [halves](../math/halves.proof) give
`m + m ≤ lo + hi < m + m + 2`. The widened contract uses
`sum_bound`, `double_width`, `capacity_power` and `capacity_mono`:

```text
lo + hi < 2^w + 2^w = 2^(w+1) ≤ 2^(w+w).
```

The proof uses symbolic capacities. It needs no multiplication primitive,
unary machine maxima, index proof or per-input enumeration. Each entry
proof applies the same general derivation at its concrete width. The kernel
checks conversion to the separately generated entry statement. The
`live_` proof uses `(0,1)`. With `N = 2^w` the number admitted is
`N(N−1)/2`; the remainder of `N²` is excluded. The [reporter](../oath/report.blood)
emits decimal strings so even the full `u32 × u32` count is lossless.

| Entry | Total | Admitted | Excluded |
|---|---:|---:|---:|
| `example.midpoint` | 65,536 | 32,640 | 32,896 |
| `example.midpoint_u32` | 18,446,744,073,709,551,616 | 9,223,372,034,707,292,160 | 9,223,372,039,002,259,456 |
| `example.singleton` | 65,536 | 255 | 65,281 |

## Scalar loops

The [countdown](../examples/countdown.blood) subtracts one until a byte
reaches zero. The [repeated addition](../examples/frozen/repeated.blood)
example increments one `i64` and adds two to another. The verifier derives
both loops from the actual control flow. A proof author supplies neither
slot names nor a bound for unrolling the machine.

1. **Find the cuts.** [Search from block zero](../oath/loops.blood) for
   edges to active ancestors. Each target is a header and its
   source the latch. Both the single outside predecessor (preheader) and
   the latch must end in jumps to the header. Require that the header
   dominates the latch, has a path to a return and is distinct from the
   entry and latch. Every block must be reachable. Removing all back
   edges leaves an acyclic graph. Up to eight headers can be nested or
   sequential. Multiple latches for one header, side entries and cycles
   in callees are refused.
2. **Find each state.** Propagate reads backwards through the original
   graph, including back edges. A slot is live at a header if any path
   reads it before a new definition. That path may exit immediately or
   resume an enclosing loop. A write to one element reads the old array
   to preserve every other element. Capture unmodified parameters directly.
   The remaining live slots, in increasing slot order, form the state:
   one cell, a right-nested product of cells, or the constant zero if
   empty. The [template](PROOFS.md#attaching-a-proof-to-a-blood-function)
   prints the block numbers, captures, slots and types. Registers do
   not cross the cut.
3. **Translate the entry and one visit per loop context.** Each path entering a header
   must supply all live cells after checking the entry requirements.
   Start a [fresh frame](../oath/trace.blood) at the header with just the
   captures and symbolic cells. Follow both successors of each branch,
   with all guards, traps, calls and return checks in execution order.
   At a jump back, pass the tuple of current values to the continuation.
   Every component is evaluated in the same visit, before replacing the
   state. An uninitialized read or missing cell refuses the translation.

For `repeated`, input slot 0 is captured as `x`. The [quoted state](../oath/loop_terms.blood)
is `And(Nat,Nat)` for slots 1 and 2, initialized to `(0,0)`. With
`s = (i,total)`, the step is:

```text
branch(lt(i,x),
  guard(I64NatBool(i+1),
    guard(I64NatBool(total+2), more((i+1,total+2)))),
  returned(total))
```

The [loop library](../math/loops.proof) defines a step on any small state
type `A`. The natural `k` counts visits including the final exit test:

```text
visits(A,step,0,s)     = fault
visits(A,step,k+1,s)   = step(s, visits(A,step,k))
Terminates(d,P,run)    = Holds(d) → Σ k, Holds(normal(run(k))) ∧ P(value(run(k)))
Exact(d,P,run)         = Terminates(d,P,run) ∧ (Holds(neg(d)) → Holds(excluded(run(0))))
Live(d,run)            = Σ k, Admitted(d,run(k))
```

The `run` family includes the preheader and paths that return or trap
before the first visit. A contract requires `Exact`, so an excluded input
must be denied before entering the loop. Exhaustion is neither exclusion
nor a normal result. An Oath requires `Terminates` with the result
predicate `r == S(x)`. Both modes require `Live` at a concrete input and
an independent evaluator check there.

There is **one** existential `k` for the whole run. Each preheader
starts `visits` with that original `k` on its own state. Each latch
resumes the continuation for its header with one fewer visit. In
[trial division](../examples/primes/trial.blood), exiting the divisor
loop resumes the candidate loop. In the [sieve](../examples/primes/sieve.blood),
exiting the outer loop starts the counting loop with the completed marks.
Thus `k` need only bound visits per invocation. It does not bound the sum
of all inner iterations. The translator shares a step for entries with
the same header and chain of enclosing continuations, with a limit of
128 such steps. The [prime proofs](PRIMES.md) use `k = n+2`.

The [private induction proof](../examples/frozen/induction.proof) uses
`i ≤ x ∧ total = i+i` and measure `x−i`. `loop_total` packages one plus
the initial measure as a visit bound. Its `Progress` premise lets the proof
resume only after establishing the invariant and strict decrease; every
exit must prove a normal result. Other derivations can supply different
visit bounds. The verifier never reads an invariant or measure from an
Oath manifest. See also [transfer](../math/transfer.proof) for the induction
and equality proofs without a Blood frontend.

Visit bounds are mathematical naturals. They do not change the
symbolic path limits, the 100,000 evaluator steps available for a
concrete admission witness, or the proof checker's fuel. The
[observer](../oath/observe.blood) also charges loop visits against a
2,000,000-unit work allowance. Exhausting either diagnostic limit is
inconclusive.

## Owned byte arrays

The [ownership check](../oath/bytes.blood) admits fixed `[u8; N]` locals
in a single plain `Report` frame. The type fixes `N ≤ 1,048,576`, the
repeat limit of Blood's evaluator. `MakeArrayRepeat` introduces an array
register, which may be installed in a slot only once. There are no loans,
whole-array copies, array arguments or returns, calls, runtime bindings
or dynamic allocations in this profile. Each projection is a single
`u64` index into a local array. The decoder checks the ownership copy
of a load against the instruction, including its index and bounds mode.

Represent the contents by `A : Nat → Nat` and track the length separately.
The proof uses ordinary lambda abstraction, application and the existing
`Choose` and `same` definitions:

```text
[v; N]          ↦  fn (j: Nat) => v
LoadPlace A[i]  ↦  A(i)
StorePlace A[i] = v  ↦  fn (j: Nat) => Choose(Nat,same(j,i),v,A(j))
```

Each access requires `i < N`, including a discarded load and a store
whose value is never read. With `Checked`, a failed bound traps. With
`Proved`, a failed bound is a gap. `IndexMax(m)` requires `i ≤ m` first:
if that inference fails the result is a gap, even if `i ≥ N` as well.
When the maximum holds the ordinary length check can still trap.

For a write at `i`, a read at `i` returns `v` and a read at any `j ≠ i`
still returns `A(j)`. These [pointwise laws](../lean/Oath/BIR/Machine.lean)
let the [marking proof](../examples/primes/crossing.proof) re-establish
its invariant one index at a time, without function extensionality.
Earlier reads and sibling branches retain the earlier value. For a
concrete admission witness, the observer records a persistent history of edits and
charges each edit examined during lookup to its existing work allowance.
The [independent machine](../lean/README.md#owned-arrays-and-prime-counting)
operates directly on functions. Neither representation bounds the stack
or heap needed by a compiled executable.

## Direct recursion

The [translator](../oath/recursion.blood) recognizes one function calling
itself on a single integer. The result is an integer or, in the signed
profile under an Oath, `(i64,i64)`. The external interface stays scalar. Tuple
construction checks the two elements; projection checks the slot, field
number, field type and the matching ownership copy. Other direct calls
are inlined. A cycle through another function, a second recursive body,
or a mixture with a loop is refused.

The consumer walks the entry and the recursive body separately. Each
call to the recursive function binds its result for the rest of that
path. For example, in [bisect](../examples/frozen/bisect.blood) both
`count(n/2)` and `count(n-n/2)` must succeed before the addition. The
second continuation still sees the first result. The
[quoted body](../oath/recursion_terms.blood) takes the formal argument
and a function `more` representing calls with one less level available.
`Outcome(R)` pairs a success bit with a payload. `bind` propagates
failure; `invoke` converts a call in the entry into a `Run`. A failed
payload never supplies a successful result.

```text
recur(body, 0,   x) = abort
recur(body, k+1, x) = body(x, recur(body, k))
```

The depth limits nesting. Siblings use the same smaller allowance. A
positive `entry` must supply a successful depth for **each** admitted
input, and `live` supplies one for the admission witness. In contract
mode, a failed outer `requires` must deny the input at depth allowance
zero. A violation inside a call always traps, as does any violation in
an Oath run. See [recede](../examples/recede.blood), where passing zero
to a recursive activation would invalidate the proof.

The [library](../math/recursion.proof) proves `rec_total` by ordinary
natural-number induction. Its user supplies a private invariant, result
relation and one natural measure, proving strict decrease at every
recursive call. Only the execution and existential depth occur in the
obligations. There is no measure in the Oath manifest or BIR. The concrete
[observer](../oath/observe.blood) keeps an activation stack and charges
all visits to the existing probe budget. Exhaustion is inconclusive.
The admission witness and any reported trap still need evaluator confirmation.

## One bounded loop

[`example.first`](../examples/first.blood) builds an immutable local array
of eight Boolean arguments, then advances a `u64` cursor while
`i < 8 && !xs[i]`. Its written promise is `result ≤ 8`. The independent
`FirstHit` goal additionally requires every earlier flag to be false and,
when the result is below 8, the flag at that position to be true. Stopping
at 7 would pass the written promise on every input but miss this goal.

The linked example has 11 blocks and 35 instructions. Block 0 loads the
eight arguments in order, builds and stores the array, sets the cursor
to zero and jumps to block 1. Its bound test guards the `.Proved` read
in block 3. Block 5 increments the cursor with `IntAddNoWrap` and jumps
back to 1. Block 8 checks the result before returning in 9 or trapping in 10.

The [scan translator](../oath/scan.blood) recognizes a single function
with one to eight flags, no preconditions and a fixed preheader. It
checks array construction in parameter order and initialization of the
cursor to zero. At header entry it erases the other registers and slots.
The array stays separate and immutable: projected writes, array drops,
projected ownership drops and extra loop-carried state are refused.
Every indexed read requires a guard on the **actual index**, including
`.Proved` bounds. The translator refuses `.IndexMax`: the
[Blood evaluator](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/eval/interp_place.blood#L184-L190)
also requires the index to respect the stated maximum. For example, a read
at index 1 of an eight-element array with `max: 0` produces an evaluator
gap. Such a gap cannot establish a counterexample.
An explicit jump back to the header calls a continuation
on the stored cursor; a branch directly to the header is unsupported.

The consumer reconstructs the transparent `visit` function. `progress`
must hold for arbitrary `xs : Nat → Bool` with the following invariant
and measure:

```text
Skipped(n,xs,i) = i ≤ n ∧ (∀ j < i, xs(j) = False)
measure(i)      = sub(n,i)
```

The continuation is available only for states satisfying the invariant
and having strictly smaller measure. Each exit must establish `FirstHit`.
`loop_total` proves termination by induction on a bound for the measure:
`n + 1` visits suffice starting at zero, including the final exit. Running
out of visits faults. `scan_total` instantiates this proof for the actual
array. With all eight inputs false, the scan returns 8. This induction
uses the existing core and its ordinary limits. For other recognized scans
the entry goal conjoins `FirstHit` with any written promises. The
`progress` theorem remains mandatory.

## Failure and trust

The [diagnostic search](../oath/observe.blood) probes concrete inputs.
It can keep looking after an inconclusive scan visit or inferred guard.
`OCV1` contains only a subject-bound input. To report `REFUTED`, Blood
must reproduce the predicted trap kind, function and site within 100,000
steps. A failed callee precondition records caller blame and the failed
clause separately. A gap, budget refusal, unsupported input or rejected
proof alone gives `UNKNOWN`.

For a [refutation under an Oath](FROZEN.md#refute-a-wrong-result), `OCV2`
adds a checked proof that the point is in the domain. A disagreement
also requires a proof of the expected result and a distinct, evaluator-
confirmed normal return. A trap must agree in kind, function and origin,
including caller blame for failed callee requirements. A real overflow
outside the approved domain cannot refute `OnDomain`. [OCV3](../kernel/RULES.md#structured-counterexamples)
also keeps the boundaries and types of each sequence. A mismatch needs
the exactness condition in addition to the safety domain.

The core judgment concerns the reconstructed terms. The Blood CLI trusts
source lowering, identity, contract parsing and translation, BIR path
coverage, the scalar loop cut and live state, recursive call bindings, the word representation
and arithmetic rules, the scan's preheader and index guards, and the
immutable frame, projections and callee selection. The [independent checks](../lean/README.md)
relate reconstructed terms to their own machines for the supported
profiles. See the [trust boundaries](../DESIGN.md#trust-boundaries),
[verification report](PROGRESS.md) and [measured costs](BENCHMARKS.md).
