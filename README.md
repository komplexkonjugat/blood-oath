<div align="center">

# Blood Oath

**Every promise has a proof… written in Blood.**

[Why Oath](#why-oath) · [Worked example](#a-worked-example) · [Algorithm substitution](#check-an-algorithm-substitution) · [Get started](#get-started) · [Trust boundary](#guarantees-and-trust-boundary) · [Report](docs/PROGRESS.md)

</div>

> [!WARNING]
> **Experimental, unaudited pre-alpha software.** Version `0.3.3` targets [Blood 0.0.23](https://github.com/anomalyco/blood/tree/v0.0.23) and supports a [small, pure scalar subset](#guarantees-and-trust-boundary) of Blood. Proofs establish properties of Blood's intermediate representation (BIR); source lowering and native or WebAssembly code generation remain [outside the formal proof](docs/PROGRESS.md#still-trusted).

*Does all this dependent type theory talk confuse you because you just wanted an auth library? You're probably looking for [baronunread/blood-oath](https://github.com/baronunread/blood-oath).*

Blood Oath checks whether a [Blood](https://github.com/anomalyco/blood) function terminates, avoids traps, and returns the promised result **on every permitted input** — or hands you a concrete counterexample and the exact expression that failed when it doesn't. Give it a function's `requires`/`ensures` contract, freeze an [independent specification](docs/FROZEN.md), or prove that two implementations return the exact same value across an entire domain.

- **704-line Blood proof kernel:** Every verdict is checked from scratch by a [704-code-line (862 physical lines) dependent-type kernel](kernel/core/) with **zero package dependencies, zero capabilities, and zero user axioms** — even on `--budget 0` cache hits.
- **Millisecond portable certificates:** Proof files are ~15 KB for linked scalar functions (37–41 KB for full `equiv` substitution graphs) and replay from an empty environment in **1.3–5.3 ms** (4.6–7.1× faster than standalone compiled Lean `oath-replay`) with **no Lean or external solver required at runtime**.
- **Verified algorithm substitution (`equiv`):** Freeze one consumer-approved specification, prove a simple loop or recursive reference against it, prove a fast replacement against the exact same Claim, and replay a single combined certificate establishing pointwise equality across all permitted inputs — or `REFUTED` with a confirmed wrong answer or trap when an optimization breaks.
- **Independent Lean 4 + `nanoda` BIR semantics:** A standalone zero-Mathlib [Lean 4 development](lean/README.md) proves soundness, consistency, and modular DAG relocation of the checker — and independently decodes and executes serialized BIR v31 bytes to certify eight real programs, both `equiv` substitutions, and six translator-fault controls (**238 theorem roots / 7,482 declarations** rechecked by `nanoda`).

We are building Blood Oath so humans and coding agents can write fast systems code in Blood and back it with small, independently checkable proofs rather than trusting the implementation or whoever wrote the proof.

| Directory | Contents |
|---|---|
| [`kernel/core/`](kernel/core/) | The 704-line Blood dependent-type proof kernel and DAG certificate checker |
| [`oath/`](oath/) | Linked BIR bridge, contract & frozen-spec reconstruction, `equiv`, counterexample replay, and `blood-oath` CLI |
| [`proof/`](proof/) & [`math/`](math/) | Dependent `.proof` language, modular elaborator, and pure mathematical library |
| [`examples/`](examples/) | Linked Blood contracts, loops, recursion, and frozen `equiv` substitutions |
| [`lean/`](lean/README.md) | Independent Lean 4 metatheory, BIR v31 operational semantics, standalone `oath-replay`, and `nanoda` audit |
| [`docs/`](docs/PROGRESS.md) | [Verification report](docs/PROGRESS.md), [benchmarks](docs/BENCHMARKS.md), [BIR bridge](docs/BRIDGE.md), [frozen specs](docs/FROZEN.md), [offline guide](docs/OFFLINE.md), and [proof guide](docs/PROOFS.md) |

## Why Blood?

Blood puts [ownership](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ownership.md#call-sites) and [typed effects](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/effects.md#signatures) directly in function signatures. Take the [UTF-8 validator](https://github.com/anomalyco/blood/blob/v0.0.23/std/bytes.blood#L1998-L2009) in Blood's standard library:

```rust
pub fn std.bytes.validate_utf8(bytes: [u8]) fails { std.Malformed }
```

Blood guarantees `validate_utf8` only reads `bytes` and that callers handle or propagate `std.Malformed`. The error carries an `at` field for the first invalid byte offset: for `[0x41, 0x42, 0xFF]`, `at` must be `2`.

## Why Oath?

A validator that returns `at: 0` for every error passes those same type, ownership, and effect checks.

Blood's fast validator uses SIMD and lookup tables, tested against a short scalar loop — one test sweeps 65,536 two-byte combinations in a 72-byte buffer, out of 2<sup>576</sup> possible inputs of that length alone.

Our goal is simple: **review the simple implementation, optimize it beyond recognition, and keep the original correctness guarantee.** On scalars, structured `while` loops, and direct recursion, `blood-oath equiv` already demonstrates that exact workflow today. [Slices, verified callee reuse, and richer data structures](DESIGN.md#calls-across-a-verification-boundary) are next.

## A worked example

### A midpoint for binary search

Both ends of this interval fit in a byte. So does their midpoint. Can the [function](examples/midpoint.blood#L12-L17) still overflow?

```rust
fn naive(lo: u8, hi: u8) -> u8
    requires lo < hi
    ensures { result => lo <= result && result < hi }
{
    (lo + hi) / 2
}
```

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

The sum reaches 256 before division can bring it back to 128. Run `blood-oath replay examples example.naive build/naive.ocv` to reproduce the exact trap in Blood's evaluator (both commands exit `1`).

### Fix the arithmetic

Halve the distance first. The range check alone would let us return `lo` every time, so add a second postcondition pinning the exact floor average in a wider type:

```rust
fn midpoint(lo: u8, hi: u8) -> u8
    requires lo < hi
    ensures { result => lo <= result && result < hi }
    ensures { result => result.to_u16() == (lo.to_u16() + hi.to_u16()) / 2 }
{
    lo + (hi - lo) / 2
}
```

```sh
blood-oath prove examples example.midpoint --out build/midpoint.ocp
blood-oath replay examples example.midpoint build/midpoint.ocp --dump
blood-oath prove examples example.midpoint_u32 --out build/midpoint_u32.ocp --emit-bir
```

### Which inputs does the proof cover?

The [same symbolic argument](docs/BRIDGE.md#both-linked-midpoints) proves both widths across every input pair — including every pair rejected by the entry precondition:

| Function | Admitted (`lo < hi`) | Excluded | Proof (`.ocp`) | Raw replay |
|---|---:|---:|---:|---:|
| [`midpoint`](docs/goals/midpoint.txt) (`u8`) | 32,640 | 32,896 | 15,218 B | 1.46 ms |
| [`midpoint_u32`](docs/goals/midpoint_u32.txt) (`u32`, all 2⁶⁴ pairs) | 9,223,372,034,707,292,160 | 9,223,372,039,002,259,456 | 15,362 B | 1.26 ms |

By comparison, [`singleton`](docs/goals/singleton.txt) returns `lo` and proves the exact average by requiring `hi - lo == 1` (just 255 byte pairs). Linked replay recompiles the source, reconstructs the obligations, and checks the entire proof; `--emit-bir` also saves the exact program bytes for [independent Lean validation](docs/BRIDGE.md#independent-scalar-validation).

### Check an algorithm substitution

For unmodified stock Blood functions without inline contracts, freeze the [domain and specification](examples/frozen/spec.proof) independently and approve its Claim digest once. An agent or optimizer can then rewrite the code and replace every proof without gaining authority to weaken what must be proved:

```sh
f=examples/frozen
blood-oath claim "$f/repeated.oath" --json
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
blood-oath equiv "$f/repeated.blood" demo.repeated "$f/double.blood" demo.double \
  --frozen "$f/repeated.oath" --right-frozen "$f/double.oath" --expect-claim "$approved" \
  --left-proof "$f/repeated.proof" --right-proof "$f/double.proof" --out build/equiv.ogp
blood-oath equiv "$f/repeated.blood" demo.repeated "$f/double.blood" demo.double \
  --frozen "$f/repeated.oath" --right-frozen "$f/double.oath" --expect-claim "$approved" \
  --replay build/equiv.ogp
```

Replay relinks both functions (`repeated` loop vs `double` constant-time addition), checks all 8 modules in the combined `.ogs`/`.ogp` graph, and confirms concrete admissions on both sides — proving identical normal returns across all **1,000,001 inputs** (`0 ≤ x ≤ 1,000,000`). A faulty `x + 1` variant is refuted at `5`: **expected 10, observed 6**.

## What works today

| Capability | Example |
|---|---|
| **[Attach your own proof](docs/PROOFS.md#attaching-a-proof-to-a-blood-function)** | [`remaining`](examples/remaining.blood) proves `60 - x - y` safe whenever `x + y ≤ 60` with zero verifier edits. Run `--dump-obligations`, fill the `.proof` holes, and pass `--proof FILE.proof`. |
| **[Structured scalar `while` loops](docs/BRIDGE.md#scalar-loops)** | [`countdown`](examples/countdown.blood) terminates at zero for every positive byte; [`repeated`](examples/frozen/repeated.blood) loops `x` times over `0..1,000,000` with producer-private invariants. [`first`](examples/first.blood) scans a local Boolean array. |
| **[Direct recursion & pair returns](docs/BRIDGE.md#direct-recursion)** | [`recede`](examples/recede.blood) proves a recursive contract; [`bisect`](examples/frozen/bisect.blood) ↔ [`split`](examples/frozen/split.blood) proves a 2-way recursive function agrees with a tuple-returning helper across `0..1,000,000`. |
| **[Frozen specs & wrong-value `REFUTED`](docs/FROZEN.md)** | Consumer-approved transparent specs (`OnDomain`), producer-private lemma invariance, and `OCV2` counterexamples proving both domain membership and expected output. |
| **[Modular DAG checked imports](docs/PROOFS.md#modular-imports)** | Share dependencies across independently numbered modules (`OGS1`/`OGP1`): [`combined`](math/combined.proof) checks **33,502 nodes across 27 modules** under the unchanged 32,768-node per-module cap. |

<a id="types-that-depend-on-values"></a>

### Pure mathematics

The same [704-line kernel](kernel/RULES.md) checks dependent types and modular libraries: [length-indexed vectors](math/foundations.proof), [stable mergesort](math/sorting.proof), [logarithmic binary-search bounds](math/search.proof), [exact stable lookup](math/index.proof), and [compact arithmetic up to the sum of the first million squares](math/compute.proof).

```sh
blood-oath proof check math/foundations.proof
blood-oath proof bench math/combined.proof --dag
```

### Measured proof & replay costs

Local Linux x86-64 medians on Ryzen 9 9950X3D (`env -i PATH=/nonexistent`, 1 warm-up + 7 fresh processes, Blood `0.0.23` release `blood-oath` vs compiled Lean `4.37.1` `oath-replay`; see [docs/BENCHMARKS.md](docs/BENCHMARKS.md) for all 24 standalone pairs, 13 graphs, RSS, and deterministic fuel):

| Artifact | Kind | Nodes | Proof size | Blood raw replay | Standalone Lean |
|---|---|---:|---:|---:|---:|
| [`midpoint`](docs/goals/midpoint.txt) | Linked `u8` | 7,803 | 15,218 B (`.ocp`) | 1.46 ms | 6.71 ms |
| [`midpoint_u32`](docs/goals/midpoint_u32.txt) | Linked `u32` (2⁶⁴) | 7,947 | 15,362 B (`.ocp`) | 1.26 ms | 6.84 ms |
| [`first`](docs/goals/first.txt) | Linked scan loop | 9,140 | 17,731 B (`.ocp`) | 1.43 ms | 7.37 ms |
| [`equiv`](examples/frozen/repeated.blood) | Loop ↔ `O(1)` (`10⁶+1`) | 17,409 (8 mods) | 36,943 B (`.ogp`) | 2.44 ms | 17.42 ms |
| [`bisect-split`](examples/frozen/bisect.blood) | Recursion ↔ pair (`10⁶+1`) | 20,317 (11 mods) | 40,845 B (`.ogp`) | 2.93 ms | 20.54 ms |
| [`index`](math/index.proof) | Pure math | 28,595 | 64,474 B (`.ocp`) | 4.56 ms | 29.23 ms |
| [`combined`](math/combined.proof) | Pure math DAG | 33,502 (27 mods) | 77,168 B (`.ogp`) | 5.33 ms | 35.65 ms |

*(Raw replay checks the full proof certificate against an independently chosen `.ocs`/`.ogs` statement file. Full linked source replay in Blood also invokes the compiler/linker, reconstructs BIR obligations, checks every proof, and confirms a concrete admission witness in `blood.eval` — 434–462 ms for `midpoint`/`midpoint_u32`/`first`; see [docs/BENCHMARKS.md](docs/BENCHMARKS.md#whole-process-replay).)*

<a id="replay-a-proof-offline"></a>

## Get started

Prebuilt Linux x86-64 release archives (`blood-oath-0.3.3-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz` + `.sha256`, containing `bin/blood-oath`, `bin/std-store-oath`, and all 82 proof/BIR artifacts) are published on [GitHub Releases](https://github.com/komplexkonjugat/blood-oath/releases) — see [docs/OFFLINE.md](docs/OFFLINE.md) for zero-build offline replay.

To build from a clean checkout, install [Blood 0.0.23](https://github.com/anomalyco/blood/tree/v0.0.23#get-started), Git, tar, gzip, curl, and Blood's native build tools (tested on Linux x86-64 with Clang and LLD 21). Running `blood-oath` needs no external solver or Lean installation.

<details>
<summary>Install the pinned Linux x86-64 Blood 0.0.23 binary locally</summary>

```sh
(
  set -eu
  mkdir -p build/toolchain
  curl -fsSL -o build/blood.tar.gz \
    https://github.com/anomalyco/blood/releases/download/v0.0.23/blood-0.0.23-linux-x86_64.tar.gz
  echo '22bc7b4896607dfc0d69dab91db54416b94367b81646e77d12054f682866ec9a  build/blood.tar.gz' | sha256sum -c -
  tar -xzf build/blood.tar.gz -C build/toolchain
)
export PATH="$PWD/build/toolchain:$PATH"
```

</details>

From the repository root:

```sh
blood run integration/build.blood -- --release
export PATH="$PWD/build/bin:$PATH"
blood-oath prove examples
```

The [build script](integration/build.blood) verifies the Blood `0.0.23` source archive, applies a [49-line patch](integration/blood-0.0.23.patch) (which we hope becomes unnecessary upstream; see [anomalyco/blood#4842](https://github.com/anomalyco/blood/issues/4842)), and builds a separate executable and sealed standard library. `prove examples` checks all four `@oath`-marked functions; omit `@oath` and pass a function name to keep verified code 100% stock Blood.

**Upgrading from 0.2.x / Blood 0.0.22?** Start from a clean checkout and regenerate linked evidence. Blood `0.0.23` stores workspace caches in the user cache (`BLOOD_CACHE_DIR` must be an absolute path outside the checkout); Oath's `--cache` stores proof artifacts [separately](docs/PROGRESS.md#build-history-and-replay).

## Guarantees and trust boundary

If the trusted base holds, you can rely on a `PROVED` verdict **without reading the proof or trusting whoever wrote it** — you only review the contract or frozen Claim. Even a `--budget 0` cache hit reconstructs the obligations and runs a fresh `oath.core` check from the [fixed signature](kernel/core/signature.blood) with zero user axioms. Raw `proof replay` checks mathematics only; use linked `replay` or `equiv --replay` to bind a certificate to Blood code.

| Linked verdict | Exit | Meaning |
|---|---:|---|
| `PROVED` | `0` | `oath.core` checked every required proof and Blood's evaluator confirmed a normal return on a concrete witness. |
| `REFUTED` | `1` | Blood's evaluator reproduced a violation. Frozen refutations also prove domain membership and, for wrong answers, the expected result. |
| `UNKNOWN` | `2` | Evidence was insufficient, the program used unsupported features, or a resource limit was reached. |

- **Supported fragment:** Pure scalar entries (≤ 64 input bits), branches, guarded arithmetic, direct calls, and either one structured `while` loop, a restricted Boolean scan, or one directly recursive function (including 2-scalar tuple returns). Frozen mode supports nonnegative `i64`. Slices, mutable arrays, nested loops, mutual recursion, and effects currently return `UNKNOWN` ([docs/BRIDGE.md](docs/BRIDGE.md)).
- **Proved in Lean 4 + `nanoda`:** [Core consistency, soundness, and DAG relocation](lean/README.md#what-is-proved), plus [independent BIR v31 operational semantics & execution theorems](lean/README.md#scalar-bir-adequacy) for eight serialized programs, both `equiv` substitutions, and six translator-fault refusal controls (**238 roots / 7,482 declarations**, only `Quot.sound`, `propext`, `Classical.choice`).
- **Tested:** [1,717 Blood↔Lean differential pairs](docs/PROGRESS.md#tested), altered proofs/clauses/loops/recursion/dependencies, exhaustive evaluator sweeps, and native execution across both stock and embedded compilers (`105/105` VM, `272/272` native, `0` lint).
- **Still trusted:** The ordinary CLI relies on Blood's lowering, BIR translation, evaluator, Blood `oath.core` implementation, and runtime. The independent Lean BIR theorems bypass the Blood translator for those certified judgments, while still trusting the formal BIR v31 model, chosen inputs, and Lean/`nanoda` kernels. LLVM and WebAssembly code generation remain outside the proof ([DESIGN.md](DESIGN.md#trust-boundaries)).

## Reproduce full verification

The first command runs the clean patched build, distribution archive & manifest checks, lint, both test engines, and [benchmarks](docs/BENCHMARKS.md). The second requires [Lean 4.37.1](lean/README.md) and runs the independent metatheory, differential, kernel-replay, and `nanoda` checks:

```sh
blood run integration/verify.blood
(cd lean && lean --run Verify.lean --external ../build/bin/proofs ../build/bin/blood-oath)
```

## What's next

1. **Read-only slices & verified callee reuse (`0.4.0`):** Link genuine `[u32]` slice entries without growing the 49-line patch, verify Blood `binary_search` reusing proved `midpoint_u32`, and support caller-level callee substitution.
2. **Owned mutable arrays & nested loops (`0.4.x`):** Pointwise read/write framing, variable-divisor remainder, and verified prime-sieve algorithms backed by independent Lean BIR memory semantics.
3. **Bitwise ops, packed bitsets & flagship applications (`0.5.0+`):** Odd-only packed bitset sieves, Blood's [UTF-8 validator](#why-oath), and bridging runtime Blood implementations with `math/index.proof`.
4. **Closing the executable gap (`0.6.0+`):** Proof-directed check elimination (`Checked → Proved/NoWrap`) and carrying guarantees past BIR into WebAssembly or native machine code.

[Open an issue](https://github.com/komplexkonjugat/blood-oath/issues/new) with a small Blood function, its intended behavior, and a broken version to suggest a verification target. Blood Oath is unaffiliated with Anomaly and uses the [MIT License](LICENSE).
