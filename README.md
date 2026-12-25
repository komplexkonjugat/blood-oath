<div align="center">

# Blood Oath

**Every promise has a proof… written in Blood.**

[Why Oath](#why-oath) · [Worked example](#a-worked-example) · [Get started](#get-started) · [What works today](#what-works-today) · [Trust boundary](#guarantees-and-trust-boundary) · [Design](DESIGN.md)

</div>

> [!WARNING]
> **Blood Oath is an early experimental verifier.** It is not security audited and supports a narrow pure fragment of Blood. Its guarantees concern Blood's intermediate representation (BIR). [Eight examples](lean/README.md#scalar-bir-adequacy), including two loops and three recursive programs, have independent Lean proofs about their serialized BIR. Source lowering and native code generation remain [outside those proofs](DESIGN.md#trust-boundaries).

Blood Oath extends [Blood](https://github.com/anomalyco/blood) to prove that functions satisfy their `requires` and `ensures` contracts on **every permitted input**. You can also [specify the desired result separately](docs/FROZEN.md) and check ordinary Blood code with no annotations.

- **Small Blood proof kernel:** The [dependent-type kernel](kernel/RULES.md) checks ordered modules and graphs of imports in seven production files (862 lines, 704 excluding blanks and comments), with zero package dependencies, zero capabilities, and no user axioms.
- **Fast, portable proof certificates:** The midpoint proofs (`.ocp`) are ~15 KB and replay against their statements in ~1.5 ms. Verification requires no external solver or Lean installation.
- **Concrete counterexamples:** Blood's evaluator confirms the failing input, trap kind and source location. For a wrong return value, the verifier checks a proof of the expected answer and reports the observed one.
- **Independent Lean 4 certification:** A standalone [Lean 4 development](lean/README.md) proves consistency and soundness of the formalized module and graph checkers. It also proves that the `repeated` loop and `double` both return `2*x` on all 1,000,001 inputs in their approved domain. A second kernel, `nanoda`, checks the exported proofs.

We are building Blood Oath so humans and coding agents can write fast systems code in Blood and back it with small, independently checkable proofs rather than trusting the implementation or whoever wrote the proof.

| Directory | Contents |
|---|---|
| [`kernel/core/`](kernel/core/) | The Blood proof kernel, module framing, and checked imports |
| [`oath/`](oath/) | Linked BIR bridge, contracts, frozen specifications, counterexample confirmation, and `blood-oath` CLI |
| [`proof/`](proof/) & [`math/`](math/) | Dependent `.proof` language, elaborator, graph framing, and pure mathematical library |
| [`examples/`](examples/) | Linked Blood functions, including two [`remaining` proofs](docs/PROOFS.md#attaching-a-proof-to-a-blood-function) |
| [`lean/`](lean/README.md) | Independent Lean 4 metatheory, standalone replay, BIR execution and substitution proofs, and `nanoda` audit |
| [`docs/`](docs/PROGRESS.md) | 0.2.3 verification report and [benchmarks](docs/BENCHMARKS.md), [BIR bridge](docs/BRIDGE.md), and [proof guide](docs/PROOFS.md) |

## Why Blood?

Blood puts [ownership](https://github.com/anomalyco/blood/blob/v0.0.22/docs/guide/ownership.md#call-sites) and [typed effects](https://github.com/anomalyco/blood/blob/v0.0.22/docs/guide/effects.md#signatures) in function signatures. Take the [UTF-8 validator](https://github.com/anomalyco/blood/blob/v0.0.22/std/bytes.blood#L1993-L2004) in Blood's standard library:

```rust
pub fn std.bytes.validate_utf8(bytes: [u8]) fails { std.Malformed }
```

Blood checks that `validate_utf8` borrows `bytes` for reading and that callers handle or propagate `std.Malformed`. The error carries an [`at` field](https://github.com/anomalyco/blood/blob/v0.0.22/std/num.blood#L118-L124) for the byte offset. For `[0x41, 0x42, 0xFF]`, the first two bytes spell `AB` and the third is invalid, so `at` should be `2`.

## Why Oath?

A validator that returns `at: 0` for every error passes those same compiler checks.

Blood's [fast implementation](https://github.com/anomalyco/blood/blob/v0.0.22/std/bytes.blood#L2082-L2186) uses SIMD and lookup tables, and tests compare it against a [short scalar loop](https://github.com/anomalyco/blood/blob/v0.0.22/std/bytes_tests.blood#L608-L622). [One test](https://github.com/anomalyco/blood/blob/v0.0.22/std/bytes_tests.blood#L1212-L1228) tries all 65,536 combinations of two bytes in a 72-byte buffer, out of 2<sup>576</sup> possible buffers of that length alone.

We want you to be able to **review the simple version and ship the fast one**: prove that optimized code agrees with a readable reference on every input and never traps. Today's [supported fragment](#guarantees-and-trust-boundary) is much smaller, and the midpoint example below shows how the pipeline works end to end.

## A worked example

### A midpoint for binary search

If both ends of a range fit in a byte, so does the midpoint. Why does this overflow?

```rust
fn naive(lo: u8, hi: u8) -> u8
    requires lo < hi
    ensures { result => lo <= result && result < hi }
{
    (lo + hi) / 2
}
```

Ask Blood Oath to verify [the function](examples/midpoint.blood#L12-L17):

```sh
blood-oath prove examples example.naive --out build/naive.ocv
```

```text
REFUTED  example.naive
  ...
  input       lo = 2, hi = 254
  trap        integer_overflow
  at          examples/midpoint.blood:16:5 in example.naive: (lo + hi)
```

The midpoint is `128`, but `lo + hi` hits `256` before the division. Run `blood-oath replay examples example.naive build/naive.ocv` to reproduce the exact trap in Blood's evaluator.

```text
index           2             128             254
               |---------------|---------------|
offset         0              126             252
```

### Fix the arithmetic

Halving the distance (`lo + (hi - lo) / 2`) avoids the overflow, and adding a second `ensures` clause makes sure we actually return the floor average rather than just `lo`:

```rust
@oath
fn midpoint(lo: u8, hi: u8) -> u8
    requires lo < hi
    ensures { result => lo <= result && result < hi }
    ensures { result => result.to_u16() == (lo.to_u16() + hi.to_u16()) / 2 }
{
    lo + (hi - lo) / 2
}
```

Prove both the `u8` and `u32` versions and replay their certificates:

```sh
blood-oath prove examples example.midpoint --out build/midpoint.ocp
blood-oath replay examples example.midpoint build/midpoint.ocp --dump
blood-oath prove examples example.midpoint_u32 --out build/midpoint_u32.ocp --emit-bir
blood-oath replay examples example.midpoint_u32 build/midpoint_u32.ocp --dump
```

```text
PROVED  example.midpoint
  ...
  proof       32640 of 65536 inputs admitted; 32896 excluded
  core        7803 nodes, 148308 fuel, 2895 peak; 7948 OCS / 15218 OCP bytes
```

The optional `--emit-bir` writes the exact linked envelope to
`build/midpoint_u32.bir`. Use it with a named `prove` and an `.ocp` or
`.ogp` output. Source replay relinks the program itself. See
[independent scalar validation](docs/BRIDGE.md#independent-scalar-validation).

### Which inputs does the proof cover?

Blood Oath links the function to BIR, reconstructs the proof obligations from its CFG and contracts, checks the certificate from scratch in `oath.core`, and confirms a concrete return witness `(0, 1)` in Blood's evaluator. The same symbolic derivation for widths `w ≥ 2` covers both widths:

| Linked function | Total input pairs | Admitted (`lo < hi`) | Excluded |
|---|---:|---:|---:|
| [`example.midpoint`](docs/goals/midpoint.txt) (`u8`) | 65,536 | 32,640 | 32,896 |
| [`example.midpoint_u32`](docs/goals/midpoint_u32.txt) (`u32`) | 18,446,744,073,709,551,616 | 9,223,372,034,707,292,160 | 9,223,372,039,002,259,456 |

## Get started

Requires [Blood 0.0.22](https://github.com/anomalyco/blood/tree/v0.0.22#get-started), Git, tar, gzip, curl, and Blood's native build tools (tested on Linux x86-64 with Clang and LLD 21). Normal builds and verification require **no Lean installation**.

<details>
<summary>Install Blood 0.0.22 locally</summary>

```sh
mkdir -p build
curl -fsSLo build/install-blood.sh \
  https://raw.githubusercontent.com/anomalyco/blood/v0.0.22/tools/install/install.sh
sh build/install-blood.sh --version 0.0.22 --root "$PWD/build/toolchain"
export PATH="$PWD/build/toolchain/bin:$PATH"
```

</details>

From a clean checkout:

```sh
blood run integration/build.blood -- --release
export PATH="$PWD/build/bin:$PATH"
blood-oath prove examples
```

Or paste this into a coding agent:

```text
Build Blood Oath from https://github.com/komplexkonjugat/blood-oath using Blood 0.0.22 and prove the functions in examples/.
```

The [build script](integration/build.blood) verifies the pinned Blood 0.0.22 source archive, applies a [49-line compiler patch](integration/blood-0.0.22.patch), and builds `blood-oath` alongside its own standard library without touching your installed `blood`. `blood-oath` also accepts Blood's standard `check`, `build`, `run`, and `test` commands; see `blood-oath prove --help` for `--cache`, `--budget`, `--json`, and `--dump`.

## What works today

### Linked Blood programs (`examples/`)

- **[`midpoint`](docs/goals/midpoint.txt) (`u8`) and [`midpoint_u32`](docs/goals/midpoint_u32.txt) (`u32`):** Exact admission (`lo < hi`), safe exclusion, overflow-free intermediate arithmetic, and floor-average correctness across all 2⁶⁴ `u32` pairs.
- **[`singleton`](docs/goals/singleton.txt):** Single-element ranges where returning `lo` is exact (255 admitted pairs).
- **[`first`](docs/goals/first.txt):** A [bounded scan loop](examples/first.blood) over a local 8-element Boolean array with a proof of progress, termination, and first-true index.
- **[`remaining`](examples/remaining.blood):** Under `x + y ≤ 60`, both byte subtractions in `(60 - x) - y` are safe and the result plus `x` and `y` is exactly 60. A [second version](examples/restricted.blood) also requires `x ≥ 5`.
- **[`countdown`](examples/countdown.blood):** A [scalar loop](docs/BRIDGE.md#scalar-loops) decrements a byte to zero. Its [proof](examples/countdown.proof) covers all 255 positive inputs and exclusion at zero.
- **[`repeated`](examples/frozen/repeated.blood) and [`double`](examples/frozen/double.blood):** One implementation adds 2 in a loop; the other returns `x + x`. A [single proof graph](docs/FROZEN.md#check-a-substitution) establishes that both return normally and agree for every `x` from 0 through 1,000,000.
- **[`recede`](examples/recede.blood):** A [recursive contract](docs/BRIDGE.md#direct-recursion) excludes zero at entry. Every recursive call must satisfy the precondition. All positive bytes return 1.
- **[`bisect`](examples/frozen/bisect.blood) and [`split`](examples/frozen/split.blood):** One implementation adds the results of two recursive calls. The other returns an ordered pair from a helper and uses a remainder to recover the low bit. [Both compute `2*x`](docs/FROZEN.md#prove-a-recursive-function) on the same million-and-one inputs.
- **[`naive`](examples/midpoint.blood#L12-L17):** Evaluator-confirmed refutation pinpointing `integer_overflow` on `(2, 254)`.

To write your own proof, start with the obligations for one named function:

```sh
blood-oath prove examples/remaining.blood demo.remaining --dump-obligations
```

This prints a `.proof` template with holes. It makes no verification claim. The [attachment guide](docs/PROOFS.md#attaching-a-proof-to-a-blood-function) shows how to fill the holes, pass `--proof FILE.proof` and replay the examples with search disabled. The verifier derives the statements from the [written contract and linked execution](docs/BRIDGE.md#domain-safety-and-result).

### Freeze a specification independently of the code

Review the [manifest](examples/frozen/double.oath) and [definitions](examples/frozen/spec.proof) before adopting the digest below. `claim` computes a candidate. The consumer supplies the approved digest separately so a proof of a smaller domain cannot authorize a change.

```sh
blood-oath claim examples/frozen/double.oath --json
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
blood-oath prove examples/frozen/double.blood demo.double \
  --frozen examples/frozen/double.oath --expect-claim "$approved" \
  --proof examples/frozen/double.proof --budget 0 --out build/double.ogp
blood-oath replay examples/frozen/double.blood demo.double build/double.ogp \
  --frozen examples/frozen/double.oath --expect-claim "$approved"
```

The verifier checks all four modules, including the [private lemmas](examples/frozen/bounds.proof), and confirms a normal return at 5. The [walkthrough](docs/FROZEN.md) also changes the implementation to `x + 1` and proves the mismatch at 5: **expected 10, observed 6**.

### Check an algorithm substitution

Use the same approved specification, `S(x) = 2*x`, for a loop and its replacement:

```sh
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
f=examples/frozen
blood-oath equiv "$f/repeated.blood" demo.repeated "$f/double.blood" demo.double \
  --frozen "$f/repeated.oath" --right-frozen "$f/double.oath" --expect-claim "$approved" \
  --left-proof "$f/repeated.proof" --right-proof "$f/double.proof" --out build/equiv.ogp
blood-oath equiv "$f/repeated.blood" demo.repeated "$f/double.blood" demo.double \
  --frozen "$f/repeated.oath" --right-frozen "$f/double.oath" --expect-claim "$approved" \
  --replay build/equiv.ogp --dump
```

Keep `equiv.ogs` and `equiv.ogp` together. Replay relinks both functions, reconstructs the obligations and checks all eight modules, including a proof of equality for every admitted input. It also checks the two admission witnesses, 3 and 5, in Blood's evaluator. Only the [loop proof](examples/frozen/induction.proof) chooses an invariant and a decreasing measure. See [how `equiv` works](docs/FROZEN.md#check-a-substitution) for cache replay and composing previously verified pairs.

### Pure mathematics (`math/`)

<a id="types-that-depend-on-values"></a>

The same `oath.core` kernel checks standalone [dependent `.proof` modules](docs/PROOFS.md). These results concern the mathematical definitions in the files:

- **Length-indexed vectors ([`foundations.proof`](math/foundations.proof)):** `Vector<T, n>`, `append` returning `Vector<T, n + m>`, rejection of [off-by-one implementations](math/rejected/append_length.proof), and ordered fold laws.
- **Stable sorting and binary search ([`sorting.proof`](math/sorting.proof), [`search.proof`](math/search.proof)):** Insertion and merge sort over arbitrary finite lists preserving duplicate order, plus lower/upper bounds proved to make at most `ceil(log₂(n + 1))` pivot comparisons.
- **Exact stable index ([`index.proof`](math/index.proof)):** Combines sort and binary search to prove `lookup(T, build_index(T, records, key), target) == filter(T, fn(x) => same(key(x), target), records)` for arbitrary finite record lists.
- **[Checked imports](docs/PROOFS.md#modular-imports):** [`combined.proof`](math/combined.proof) imports the index examples and the execution library. Its 27 modules contain 33,502 nodes. Each file keeps the 32,768-node limit and its own names, including `mergesort.Run` and `run.Run`.
- **[Large naturals](docs/PROOFS.md#large-naturals):** [`compute.proof`](math/compute.proof) proves that the sum of the first million squares is `333333833333500000`, using induction, binary digit lemmas and exact division.
- **Negative controls:** 14 constructive refutations and 13 false-claim checks tested with fresh, matching digests.

```sh
blood-oath proof check math/foundations.proof
blood-oath proof certify math/index.proof --out build/index.ocp
blood-oath proof replay math/index.proof build/index.ocp
blood-oath proof bench math/combined.proof --dag
blood-oath proof certify math/combined.proof --dag --out build/combined.ogp
blood-oath proof replay math/combined.proof build/combined.ogp --dag
blood-oath proof check math/compute.proof --dag
```

For offline graph replay, export the specification as `.ogs`. The consumer selects the ordered dependencies, statements, and transparent definitions. The `.ogp` carries the theorem proofs. [Replay](kernel/RULES.md#checked-imports) checks every reachable module once, including shared dependencies.

### Independent Lean 4 certification (`lean/`)

The [Lean 4.37.1 development](lean/README.md) uses only the standard library. It proves confluence, typed preservation, consistency under valid transparent and opaque extensions, and soundness (`checkModule_sound`, `checkGraph_sound`). The [relocation proofs](lean/README.md#checked-imports-and-relocation) cover dependencies numbered in different orders by different modules.

The compiled Lean checker replays all 24 standalone and [13 modular pairs](lean/README.md#graph-replay). Lean's kernel also checks 13 literal modules, the `unsigned` graph, all six linked graphs and a small reversed diamond. The independent `nanoda` check permits only `propext`, `Classical.choice`, and `Quot.sound`.

Lean reconstructs obligations from the serialized BIR v31 bytes for [`remaining`, `midpoint_u32` and `double`](lean/ScalarReplay.lean), the [`countdown` and `repeated` loops](lean/LoopSemantics.lean) and the [three recursive programs](lean/CallSemantics.lean). Each substitution theorem uses two envelopes and one combined graph: `repeated` with `double`, or `bisect` with `split`. Six [fault controls](docs/BRIDGE.md#translator-faults) produce valid mathematical certificates for incorrectly translated programs. The independent check detects missing arithmetic guards, a reversed branch, a stale accumulator and a wrong tuple projection.

### Measured replay costs

Median whole-process replay times for the 0.2.3 release on Linux x86-64 (Ryzen 9 9950X3D, Blood 0.0.22; see [BENCHMARKS.md](docs/BENCHMARKS.md) for all 21 modules, ranges, memory, and methodology):

| Module | Type | Nodes | Proof size (`.ocp`) | Blood replay (`.ocs`) | Blood replay (source) | Standalone Lean |
|---|---|---:|---:|---:|---:|---:|
| [`midpoint`](docs/goals/midpoint.txt) | Linked `u8` | 7,803 | 15,218 B | 1.54 ms | 393.35 ms | 7.21 ms |
| [`midpoint_u32`](docs/goals/midpoint_u32.txt) | Linked `u32` (2⁶⁴) | 7,947 | 15,362 B | 1.47 ms | 395.03 ms | 7.13 ms |
| [`first`](docs/goals/first.txt) | Linked loop | 9,140 | 17,731 B | 1.55 ms | 397.21 ms | 7.79 ms |
| [`index`](math/index.proof) | Pure math | 28,595 | 64,474 B | 4.74 ms | 6.43 ms | 29.25 ms |

*(Linked source replay includes invoking Blood's frontend and linker, reconstructing the goal from BIR, and confirming the admission witness; raw `.ocs` replay checks the decoded proof certificate directly.)*

## Reproduce full verification

To run the complete Blood verification suite (clean patched build, offline distribution check, lint, VM and native test suites, and 105 benchmark samples):

```sh
blood run integration/verify.blood
```

To independently check the metatheory, differential replay corpus, Lean kernel reductions, and `nanoda` export (requires the [pinned Lean 4 toolchain](lean/lean-toolchain)):

```sh
(cd lean && lean --run Verify.lean --external ../build/bin/proofs ../build/bin/blood-oath)
```

<a id="replay-a-proof-offline"></a>

For packaging and offline replay instructions, see [docs/OFFLINE.md](docs/OFFLINE.md).

## Guarantees and trust boundary

If the trusted base holds, you can rely on a `PROVED` result **without reading the proof or trusting its author**. Review the contract or frozen specification and its referenced definitions. Every positive route (including `--budget 0` cache hits) reconstructs the required statements and runs a fresh `oath.core` check from the [fixed signature](kernel/core/signature.blood).

| Verdict | Exit | Meaning |
|---|---:|---|
| **Proved** | `0` | `oath.core` accepted the proof and Blood's evaluator confirmed a normal return. |
| **Refuted** | `1` | Blood's evaluator reproduced a trap or a wrong result. Frozen refutations include a proof of domain membership and, for a mismatch, the expected value. |
| **Unknown** | `2` | Neither proof nor refutation was established (unsupported fragment, budget limit, or bad proof). |

**Current scope and what remains trusted:**
- **Supported linked fragment:** Pure scalar programs over `()`, `bool`, `u8`–`u64` (up to 64 input bits), branches, acyclic direct calls, guarded arithmetic including multiplication and unsigned widening. The verifier can handle [one structured scalar loop](docs/BRIDGE.md#scalar-loops), a [bounded scan](docs/BRIDGE.md#one-bounded-loop) over an immutable local Boolean array, or [one directly recursive function](docs/BRIDGE.md#direct-recursion) with a single integer argument. Contract mode also supports explicit unsigned wrapping add/sub. Mutual recursion, mixed recursion and loops, nested loops and multiple back edges return `UNKNOWN`.
- **Frozen mode:** Scalar word interfaces include nonnegative `i64`. The verifier checks representability and normal return with the specified result on the approved domain. Division and remainder require constant divisors. Wrapping, negative signed values and unsafe casts are outside the fragment.
- **Entry contracts:** [Supported clauses](docs/BRIDGE.md#written-clauses) include ordered `requires` and `ensures`, comparisons, Boolean short-circuiting and checked arithmetic. Ordinary calls inside clauses are unsupported. Proof search and witness selection are bounded. A proof can establish exact admission and exclusion even when their counts are unavailable.
- **Proved in Lean:** Calculus metatheory, consistency, soundness of the formalized checkers, scoped relocation, [scalar BIR adequacy](lean/README.md#scalar-bir-adequacy) and [semantic substitution](lean/README.md#structured-loops-and-substitution). The eight entries have finite, unique normal executions on their domains and concrete admissions. The four contract examples also establish exact denial outside the domain.
- **Tested:** Agreement between the Blood and Lean checkers (1,717 differential cases), forged-certificate and subject-mutation rejection, all 65,536 `remaining` and 256 each of `countdown` and `recede` inputs in the Lean machine, and native execution vs. evaluator checks (589,824 exhaustive `u8` midpoint executions + native runs).
- **Still trusted:** The Blood CLI relies on `oath.core`, certificate decoding, specification selection and elaboration, source lowering, contract matching, BIR translation and Blood's evaluator/runtime. The separate Lean BIR proofs remove the Blood translator assumption for those judgments. They rely on the checking kernels, identification of the inputs and fidelity of the v31 model. LLVM and WASM code generation remain outside the proofs. See [trust boundaries](DESIGN.md#trust-boundaries).

## Roadmap and open questions

1. **Verified calls:** Use a checked [substitution](docs/FROZEN.md#check-a-substitution) inside a caller and check that every call meets the replacement's preconditions.
2. **Independent BIR semantic validation:** Extend the execution proofs to calls and richer data structures.
3. **Proof-directed optimization:** Use checked proofs to justify eliminating redundant runtime bounds and overflow checks in BIR.
4. **Richer programs, ownership, and effects:** Extend loops to slices and mutable data (targeting Blood's [UTF-8 validator](#why-oath)), and formalize Blood's typed services and linear resources ([DESIGN.md](DESIGN.md#computation-ownership-and-effects)).
5. **Verified compilation:** Carry guarantees from BIR down through code generation to executable machine code ([DESIGN.md](DESIGN.md#from-source-to-machine-code)).

## Contributing

[Open an issue](https://github.com/komplexkonjugat/blood-oath/issues/new) to discuss a [design question](DESIGN.md#open-research-questions) or suggest a verification target. Include a small Blood function, what it should satisfy, and a broken version that violates the intent.

Blood Oath is unaffiliated with Anomaly and is released under the [MIT License](LICENSE).
