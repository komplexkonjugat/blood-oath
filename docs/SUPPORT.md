# Which Blood programs can I verify?

Start with the row closest to your function. Each row describes a combination
exercised by the linked verifier on Blood 0.0.23 (BIR v31, `oath-bir-v4`).
Combining features from different rows may produce a different control-flow
graph. Write a contract directly on the function, or use an [Oath](FROZEN.md)
to pin the specification outside the implementation.

| How to state the promise | Inputs and result | Where to start |
|---|---|---|
| Inline `requires` / `ensures` | Scalar `Report` entry, at most 64 input bits in total | [Contract attachments](PROOFS.md#attaching-a-proof-to-a-blood-function) |
| Scalar Oath | Integer words, including nonnegative `i64`; same `Report` limit | [Domain, reference and admission](FROZEN.md#review-the-oath) |
| Slice Oath | `Library` entry with at least one borrowed view; `[u32]`, `[u32; N]`, `u32` and `u64` parameters; word result | [Bounds, exactness and admission](SLICES.md#separate-safety-from-sortedness) |

## Combinations with checked proofs

The examples below obtain `PROVED` with the indicated proofs. **Automatic**
means the built-in producer supplied the proof. **Attached** means you supply
the proof terms, including any loop invariant or decrease argument. **Reuse**
means an existing certificate supplies part of the proof. Every route
reconstructs the obligations and checks the terms from the fixed signature.

| Mode | Combination exercised | Proof and fixture |
|---|---|---|
| Contract | Byte or `u32` pair, precondition, subtraction, division by two, widened postcondition | Automatic: [`midpoint`, `midpoint_u32`](../examples/midpoint.blood), [both widths](../oath/bridge_tests.blood) |
| Contract | `bool` branch with `u8` and `u32` alternatives extended to `u64`; full `u64` identity | Automatic: [width and extension tests](../oath/guards_tests.blood) |
| Contract | Boolean result or `()` result with an `ensures` binder | Automatic: [result tests](../oath/contract_tests.blood) |
| Contract | Nested direct scalar calls with a branch in the innermost function | Automatic: [`helper` and `choose`](../oath/guards_tests.blood) |
| Contract | Two bytes, compound domain and checked subtractions | Attached: [`remaining`](../examples/remaining.blood), [proof](../examples/remaining.proof) |
| Contract | One `while`, byte state, exit postcondition and exclusion of zero | Attached: [`countdown`](../examples/countdown.blood), [proof](../examples/countdown.proof) |
| Contract | Eight Boolean inputs, immutable local array, bounded first-true scan | Automatic: [`first`](../examples/first.blood), [scan tests](../oath/scan_tests.blood). This is a dedicated scan pattern. |
| Contract | Direct recursion on one byte, with a precondition on each activation | Attached: [`recede`](../examples/recede.blood), [proof](../examples/recede.proof) |
| Scalar Oath | Nonnegative `i64`, one addition or one `while` with two live scalar cells | Attached: [`double`](../examples/frozen/double.proof), [`repeated`](../examples/frozen/repeated.proof); [compare them](FROZEN.md#check-a-substitution) |
| Scalar Oath | Two sibling recursive calls, first result live across the second, scalar return | Attached: [`bisect`](../examples/frozen/bisect.blood), [proof](../examples/frozen/bisect.proof) |
| Scalar Oath | One recursive helper returning `(i64, i64)`, projection, `/ 2`, `% 2`, direct scalar helper, scalar entry result | Attached: [`split`](../examples/frozen/split.blood), [proof](../examples/frozen/split.proof); [comparison with `bisect`](../oath/recursion_replay_tests.blood) |
| Scalar Oath | Set bit 1 and read bit 0 on every nonnegative `i64` | Attached: [`flag`](../lean/Checks/words/flag.blood), [proof and commands](FROZEN.md#prove-a-bit-test) |
| Scalar Oath | Unsigned shift and mask loop, truncation, branch and bitwise OR | Attached: [`turn`](../lean/Checks/words/turn.blood), [proof for the singleton domain `{1}`](../lean/Checks/words/turn.proof) |
| Scalar Oath | Nested `while`, short-circuit test and `%` with a changing positive divisor | Attached: [trial division](../examples/primes/trial.blood), [proof](../examples/primes/trial.proof), `0..10,000,000` |
| Scalar Oath | Local `[u8; 2]`, nested writes and a read after both loops | Attached: [`nest`](../lean/Checks/owned/nest.blood), [proof](../lean/Checks/owned/nest.proof), [cold and cached Replay](../oath/owned_fault_tests.blood) |
| Scalar Oath | Local `[u8; 1000001]`, nested marking loop, skipped rows, then a separate counting loop | Attached: [byte sieve](../examples/primes/sieve.blood), [proof](../examples/primes/sieve.proof), `0..1,000,000` |
| Scalar Oath | Local `[u8; 625000]`, nested loops, `u8` masks, read, modify and write one bit | Attached: [packed sieve](../examples/primes/packed.blood), [proof](../examples/primes/packed.proof), `0..10,000,000` |
| Slices | `[u32; 2]`, `[u32]`, `u64` index and `u32` fallback; guarded reads and truncation | Attached: [`pick`](../lean/Checks/views/mixed.blood), [proof](../lean/Checks/views/mixed.proof) |
| Slices | Two slices, one loop, separate read guards and an early return | Attached: [`first_diff`](../examples/first_diff.blood), [proof](../examples/slices/first_diff_short.proof) |
| Slices | One slice, one key, one loop with two counters and a conditional increment | Attached: [`count_lt`](../examples/slices/count_lt.blood), [proof](../examples/slices/count_lt_short.proof) |
| Slices | One slice, key, one interval loop and a direct `u32` midpoint call | Reuse: [`binary_search` and `upper_bound`](../examples/binary_search.blood), [caller and scalar proof](SLICES.md#reuse-a-scalar-proof), [helper substitution](SLICES.md#substitute-a-helper) |

For **verified substitution**, both sides need the same pinned Oath. Scalar
examples compare a loop to a straight-line function and two different
recursive strategies. The slice examples compare the same caller with
different verified midpoint helpers. They require a separate equality
proof even on unsorted inputs, where the insertion position is unspecified.
The [full-domain comparison](PRIMES.md#check-the-full-domain-substitution)
checks trial division against the packed sieve. The byte sieve has a
smaller domain and a different Oath hash.

[Owned byte arrays](BRIDGE.md#owned-byte-arrays) stay inside one `Report`
frame. Initialize with `[value; N]` (`value: u8`, `N ≤ 1,048,576`), index
with a `u64` and return a scalar. Every load and store needs an in-range
index, including accesses the compiler marked `Proved`. The separate
`Library` profile still permits one loop and read-only views.

## Boundaries and negative controls

| Combination or change | What happens | Fixture |
|---|---|---|
| Byte midpoint adds before dividing | `REFUTED` at `(2,254)` by checked overflow | [`naive`](../examples/midpoint.blood), [replay](../integration/cli_tests.blood) |
| Signed literal below zero or signed wrapping arithmetic | Translation refused | [Signed profile](../oath/signed_tests.blood) |
| Convert a `u64` with bit 63 set to `i64` | The value leaves the nonnegative profile. The conversion cannot establish a runtime trap. | [Sign-bit guard](../oath/signed_tests.blood#L78-L82) |
| Side entry, duplicate latch for a header, stale temporary or missing live slot | Translation refused | [Loop cuts](../oath/loop_tests.blood) |
| Variable divisor for `/` under a scalar Oath, or literal zero divisor for `%` | Translation refused. For variable `%`, zero traps under `Checked` and leaves a gap under `NonZero`. | [Remainder](../oath/loop_tests.blood), [scalar interface](../oath/recursion_tests.blood) |
| Signed or wrapping shift, bitwise XOR, malformed width change | Translation refused | [Word boundaries](../oath/word_tests.blood) |
| Shift a byte by eight places | Checked shift: `REFUTED` at 8. An invalid inferred count leaves a proof gap. | [Count](../lean/Checks/words/count.blood), [Replay](../oath/word_fault_tests.blood) |
| Wrong narrowing width, shift, mask or neighboring bit; omitted store bound | Standalone Check accepts the altered mathematics; Replay rejects the binding | [Eight controls](../oath/word_fault_tests.blood), [Lean refusals](../lean/Refusal.lean) |
| Write bit `m % 8` instead of `(m / 2) % 8` | `REFUTED` at `9`: expected `4`, observed `5` | [Wrong mask](PRIMES.md#the-wrong-mask) |
| Whole-array copy, `[u16; N]`, list initializer, mismatched repeat length or `Vec.filled` | Translation or linking refused | [Owned slots and bounds](../oath/bytes_tests.blood) |
| Omit a divisor, load or store guard, write to the wrong index, read stale state or reset the array on inner exit | Standalone Check succeeds; Replay rejects the binding | [Six controls](../oath/owned_fault_tests.blood), [Lean refusals](../lean/Refusal.lean) |
| Mark with `j += p + 1` | `REFUTED` at `6`: expected `3`, observed `4` | [Stride bug](../examples/primes/stride.blood), [replay and mutations](../integration/prime_tests.blood) |
| Mutual recursion, two recursive bodies, two recursive arguments or recursion mixed with a loop | Translation refused | [Recursive cuts](../oath/recursion_tests.blood) |
| Recursive triple or `(u8,u8)` result | Translation refused. The tested pair is internal to the signed profile. | [Tuple controls](../oath/recursion_tests.blood) |
| View parameter changed to mutable, taken or written; mismatched call argument or linked helper frame | Translation or binding refused | [Immutable closure tests](../oath/view_tests.blood) |
| Read without a length guard; helper with an unmet precondition | `REFUTED` at the read or call site. A false inferred `IndexMax` instead leaves a proof gap. | [Slice cases](../integration/slice_tests.blood), [bound order](../oath/view_tests.blood) |
| One-sided difference test; count `≤ key` instead of `< key` | `REFUTED` with checked expected value `1` and observed value `2` or `3`, respectively | [Difference](../integration/slice_tests.blood), [count](../integration/authoring_tests.blood) |
| Missing `swap` on the left of a slice substitution | An individual proof can succeed; substitution is refused | [Attachment and swap controls](../integration/slice_tests.blood) |

Some fixtures test **translation and concrete execution only**. For
example, the [loop tests](../oath/loop_tests.blood) exercise a call before
a loop, a short-circuit condition and an early exit. Those runs establish
no general proof for arbitrary calls inside loops. The [word tests](../oath/word_tests.blood)
also exercise [narrowing and bitwise operations](BRIDGE.md#fixed-width-words)
in written contracts. Translation alone leaves the proof to the author.

## Try your own function

1. Select the function by name and run `blood-oath prove PATH FUNCTION
   --dump-obligations`. For an Oath, also pass `--frozen FILE.oath`
   and `--expect-claim DIGEST`. A printed template means translation succeeded.
2. Provide the required [roles](PROOFS.md#short-attachments) and run `prove`
   with `--proof FILE.proof --budget 0 --costs`. A slice caller may also
   need `--callee-proof`. Keep the `.ocs`/`.ocp` or `.ogs`/`.ogp` pair together.
3. Use **linked** `replay` to check the binding to the program. Unsupported
   translation, an incomplete proof and a resource refusal all give
   `UNKNOWN`. Only a confirmed violation gives `REFUTED`.

See the [BIR bridge](BRIDGE.md) for precise restrictions and the
[verification report](PROGRESS.md#proved-in-lean) for independent Lean
coverage. Source lowering, the Blood kernel implementation, code generation and actual runtime resource
limits remain [outside the proof](PROGRESS.md#still-trusted).
