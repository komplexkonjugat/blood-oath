<div align="center">

# Blood Oath

**Every promise has a proof… written in Blood.**

[Website](https://blood-oath.bloodpkgs.org) · [Why Oath](#why-oath) · [Worked example](#a-worked-example) · [Binary search](#reuse-the-proof-in-binary-search) · [Algorithm substitution](#check-an-algorithm-substitution) · [Prime sieve](#count-primes-with-a-mutable-array) · [Get started](#get-started) · [Trust boundary](#guarantees-and-trust-boundary) · [Report](docs/PROGRESS.md)

</div>

> [!WARNING]
> **Experimental, unaudited pre-alpha software.** Version `0.4.2` targets [Blood 0.0.23](https://github.com/anomalyco/blood/tree/v0.0.23) and supports [scalars, local byte arrays and read-only slices](docs/SUPPORT.md). Proofs establish properties of Blood's intermediate representation (BIR); source lowering and native or WebAssembly code generation remain [outside the formal proof](docs/PROGRESS.md#still-trusted).

*Does all this dependent type theory talk confuse you because you just wanted an auth library? You're probably looking for [baronunread/blood-oath](https://github.com/baronunread/blood-oath).*

Blood Oath checks whether a [Blood](https://github.com/anomalyco/blood) function terminates, avoids traps, and returns the promised result **on every permitted input**. Give it a `requires`/`ensures` contract, freeze an [independent specification](docs/FROZEN.md), or prove that two implementations agree. When it finds a violation, you get a counterexample you can replay.

- **704-line Blood proof kernel.** [Seven files](kernel/core/), **zero package dependencies, zero capabilities, zero user axioms**. Every `PROVED` verdict checks the proof from scratch, even on a `--budget 0` cache hit.
- **A verified [Sieve of Eratosthenes](#count-primes-with-a-mutable-array).** Every write stays in bounds, every loop terminates, and the count is exact through **1,000,000**. [Trial division](examples/primes/trial.blood) proves the same formula through **10,000,000**.
- **Blood replays the sieve proof 6.9× faster than standalone Lean.** **6.64 ms** in Blood vs. **45.77 ms** in compiled Lean on the [same certificate bytes](#measured-proof--replay-costs). Running Blood Oath requires no solver or Lean installation.
- **Verified substitution (`equiv`).** Replace a million-iteration loop with one addition, or [swap the midpoint inside binary search](docs/SLICES.md#substitute-a-helper) across all slices up to **2³²−1 elements**, including unsorted ones. `attach` cuts three slice attachments from **119 to 35 lines** with [byte-identical certificates](docs/BENCHMARKS.md#attachment-size-and-cost). Use `--costs` to see where the fuel goes.
- **Independent Lean 4 + `nanoda` checks.** [Lean proves](lean/README.md#certification-coverage) checker soundness, graph relocation and the connection to BIR execution. `nanoda` rechecks **232 theorem roots / 7,596 declarations** by default. Compiled Lean independently validates **20 BIR files**.

Review the promise once. Let a human or coding agent rewrite the code and replace every proof as often as it likes. The promise stays fixed.

| Directory | Contents |
|---|---|
| [`kernel/core/`](kernel/core/) | The 704-line Blood dependent-type proof kernel and DAG certificate checker |
| [`oath/`](oath/) | Linked BIR bridge, contract & frozen-spec reconstruction, `equiv`, counterexample replay, and `blood-oath` CLI |
| [`proof/`](proof/) & [`math/`](math/) | Dependent `.proof` language, modular elaborator, and pure mathematical library |
| [`examples/`](examples/) | Contracts, loops, recursion, [binary search](docs/SLICES.md), [prime counting](docs/PRIMES.md), and `equiv` substitutions |
| [`lean/`](lean/README.md) | Independent Lean 4 metatheory, BIR v31 operational semantics, standalone `oath-replay`, and `nanoda` audit |
| [`docs/`](docs/PROGRESS.md) | [Supported combinations](docs/SUPPORT.md), [verification report](docs/PROGRESS.md), [benchmarks](docs/BENCHMARKS.md), [BIR bridge](docs/BRIDGE.md), [frozen specs](docs/FROZEN.md), [offline guide](docs/OFFLINE.md), and [proof guide](docs/PROOFS.md) |

## Why Blood?

Blood puts [ownership](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ownership.md#call-sites) and [typed effects](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/effects.md#signatures) directly in function signatures. Take the [UTF-8 validator](https://github.com/anomalyco/blood/blob/v0.0.23/std/bytes.blood#L1998-L2009) in Blood's standard library:

```rust
pub fn std.bytes.validate_utf8(bytes: [u8]) fails { std.Malformed }
```

Blood guarantees `validate_utf8` only reads `bytes` and that callers handle or propagate `std.Malformed`. The error carries an `at` field for the first invalid byte offset: for `[0x41, 0x42, 0xFF]`, `at` must be `2`.

## Why Oath?

A validator that returns `at: 0` for every error passes those same type, ownership, and effect checks.

Blood's fast validator uses SIMD and lookup tables, tested against a short scalar loop — one test sweeps 65,536 two-byte combinations in a 72-byte buffer, out of 2<sup>576</sup> possible inputs of that length alone.

Our goal: **review a simple implementation, optimize it beyond recognition, and keep the original correctness guarantee.** Today you can check that a binary search agrees with a linear scan on every sorted `u32` slice whose length fits in `u32`. Byte slices and SIMD are still ahead.

## A worked example

Run these commands from the repository root with `build/bin` on `PATH`. [Get started](#get-started) covers installation.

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
| [`midpoint`](docs/goals/midpoint.txt) (`u8`) | 32,640 | 32,896 | 15,218 B | 1.54 ms |
| [`midpoint_u32`](docs/goals/midpoint_u32.txt) (`u32`, all 2⁶⁴ pairs) | 9,223,372,034,707,292,160 | 9,223,372,039,002,259,456 | 15,362 B | 1.56 ms |

By comparison, [`singleton`](docs/goals/singleton.txt) returns `lo` and proves the exact average by requiring `hi - lo == 1` (just 255 byte pairs). Linked replay recompiles the source, reconstructs the obligations, and checks the entire proof; `--emit-bir` also saves the exact program bytes for [independent Lean validation](docs/BRIDGE.md#independent-scalar-validation).

### Reuse the proof in binary search

Where should `1` go in `[1,1]`? [Change `<` to `<=`](examples/binary_search.blood#L5-L23) and the insertion position moves from `0` to `2`. Both loops are safe. Only the first meets the [lower-bound specification](examples/slices/search.proof).

Use the midpoint certificate you just made:

```sh
s=examples/slices
lower=5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a
blood-oath prove examples example.binary_search --frozen "$s/lower.oath" \
  --expect-claim "$lower" --proof "$s/lower.proof" --callee-proof build/midpoint_u32.ocp \
  --budget 0 --emit-bir --out build/lower.ogp
blood-oath replay examples example.binary_search build/lower.ogp \
  --frozen "$s/lower.oath" --expect-claim "$lower"
```

For **every** slice of length `0..2³²−1` and every `u32` key, the loop terminates, stays in bounds, and returns an index at most `xs.len`. **If the slice is sorted**, the index is exactly the number of elements smaller than the key. [Try the upper bound, swap the helper, or replay a failing call](docs/SLICES.md).

For the individual search, you can use the [10-line attachment](examples/slices/lower_short.proof). `attach entry := …` proves the general claim and `attach live := …` proves admission of a concrete input. The verifier reconstructs both statements. The longer file above also proves `swap` for helper substitution.

```sh
blood-oath prove examples example.binary_search --frozen "$s/lower.oath" \
  --expect-claim "$lower" --proof "$s/lower_short.proof" --callee-proof build/midpoint_u32.ocp \
  --budget 0 --costs --json > build/search-costs.json
```

In [`costs.checking.work`](docs/PROOFS.md#inspect-proof-costs), 1,085,691 of the 1,221,641 ticks went to conversion: checking that two terms agree by computation. `costs.elaboration` shows how much work went into turning the sources into proof terms.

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

### Count primes with a mutable array

The [sieve](examples/primes/sieve.blood) skips composite candidates. For each prime `p` with `p² ≤ n`, it crosses out multiples starting at `p²`:

```rust
if marked[p.to_u64()] == 0 {
    let j = p * p
    while j <= n {
        marked[j.to_u64()] = 1u8
        j += p
    }
}
```

Change the increment to `j += p + 1`. At `n = 6` the loop crosses out 4 and jumps to 7. The final scan counts 6 as prime. The [counterexample](docs/PRIMES.md#the-wrong-stride) proves the expected count is **3**. Blood runs the faulty code and observes **4**.

Check the correct version against a [reference](examples/primes/million.proof) that tries all pairs of factors:

```sh
p=examples/primes
million=78745bfe9442c28e1417a9d7f6e57cd5b08ee91e1b125de6bc498030ec08343b
blood-oath prove "$p/sieve.blood" demo.sieve --frozen "$p/sieve.oath" \
  --expect-claim "$million" --proof "$p/sieve.proof" --budget 0 --emit-bir --out build/sieve.ogp
blood-oath replay "$p/sieve.blood" demo.sieve build/sieve.ogp \
  --frozen "$p/sieve.oath" --expect-claim "$million"
```

The [proof](docs/PRIMES.md#what-each-byte-means) tracks which factors account for each mark. A write sets one byte and leaves every other byte intact. Once the outer loop finishes, the final scan counts exactly the primes. The array has **1,000,001 bytes**, including index zero. Trial division covers a larger domain, so these two certificates have **different Claims**.

## What works today

| Capability | Example |
|---|---|
| **[Compare two slices](docs/SLICES.md#compare-two-slices)** | [`first_diff`](examples/first_diff.blood) finds the first mismatch or returns the shorter length. A one-sided test fails on `[1,3]` and `[1,2]`: **expected 1, observed 2**. |
| **[Attach your own proof](docs/PROOFS.md#short-attachments)** | [`count_lt`](docs/SLICES.md#count-matches-in-arbitrary-order) counts matches in any order. Run `--dump-obligations`, supply terms with `--proof FILE.proof` and [inspect a mismatch](docs/PROOFS.md#read-a-failed-conversion) with `--json`. |
| **[Structured scalar `while` loops](docs/BRIDGE.md#scalar-loops)** | [`countdown`](examples/countdown.blood) terminates at zero for every positive byte; [`repeated`](examples/frozen/repeated.blood) loops `x` times over `0..1,000,000` with producer-private invariants. [`first`](examples/first.blood) scans a local Boolean array. |
| **[Direct recursion & pair returns](docs/BRIDGE.md#direct-recursion)** | [`recede`](examples/recede.blood) proves a recursive contract; [`bisect`](examples/frozen/bisect.blood) ↔ [`split`](examples/frozen/split.blood) proves a 2-way recursive function agrees with a tuple-returning helper across `0..1,000,000`. |
| **[Frozen specs and wrong answers](docs/FROZEN.md)** | Keep the approved Claim fixed while changing private lemmas. For a wrong answer, the counterexample proves that the input is in the domain and that the expected answer is correct. |
| **[Modular DAG checked imports](docs/PROOFS.md#modular-imports)** | Share dependencies across independently numbered modules (`OGS1`/`OGP1`): [`combined`](math/combined.proof) checks **33,502 nodes across 27 modules** under the unchanged 32,768-node per-module cap. |

<a id="types-that-depend-on-values"></a>

### Pure mathematics

The same [704-line kernel](kernel/RULES.md) checks dependent types and modular libraries: [length-indexed vectors](math/foundations.proof), [stable mergesort](math/sorting.proof), [logarithmic binary-search bounds](math/search.proof), [exact stable lookup](math/index.proof), [prime counting](math/primes.proof), and [compact arithmetic up to the sum of the first million squares](math/compute.proof).

```sh
blood-oath proof check math/foundations.proof
blood-oath proof bench math/combined.proof --dag
```

### Measured proof & replay costs

Local Linux x86-64 medians on a Ryzen 9 9950X3D. Each checker read the same files in seven fresh processes after one warm-up, with only `PATH=/nonexistent`. Times include startup. [Full measurements](docs/BENCHMARKS.md#whole-process-replay) cover all 24 standalone pairs and 24 graphs, with memory and deterministic work counts.

| Artifact | Kind | Nodes | Proof size | Blood raw replay | Standalone Lean |
|---|---|---:|---:|---:|---:|
| [`midpoint`](docs/goals/midpoint.txt) | Linked `u8` | 7,803 | 15,218 B (`.ocp`) | 1.54 ms | 7.66 ms |
| [`midpoint_u32`](docs/goals/midpoint_u32.txt) | Linked `u32` (2⁶⁴ pairs) | 7,947 | 15,362 B (`.ocp`) | 1.56 ms | 7.92 ms |
| [`first`](docs/goals/first.txt) | Boolean scan | 9,140 | 17,731 B (`.ocp`) | 1.69 ms | 8.60 ms |
| [`equiv`](examples/frozen/repeated.blood) | Loop ↔ addition | 17,409 | 36,943 B (`.ogp`) | 3.38 ms | 18.98 ms |
| [`bisect-split`](examples/frozen/bisect.blood) | Recursion ↔ pair | 20,317 | 40,845 B (`.ogp`) | 4.59 ms | 23.82 ms |
| [`trial`](examples/primes/trial.blood) | Trial division | 25,332 | 57,647 B (`.ogp`) | 6.10 ms | 41.57 ms |
| [`sieve`](examples/primes/sieve.blood) | Byte sieve | 30,161 | 68,492 B (`.ogp`) | 6.64 ms | 45.77 ms |
| [`combined`](math/combined.proof) | Pure math, 27 modules | 33,502 | 77,168 B (`.ogp`) | 6.36 ms | 50.29 ms |
| [`first_diff`](examples/first_diff.blood) | Two slices | 37,096 | 80,050 B (`.ogp`) | 6.91 ms | 45.72 ms |
| [`lower`](examples/binary_search.blood) | Binary search | 42,451 | 89,856 B (`.ogp`) | 8.27 ms | 54.15 ms |
| [`lower_swap`](docs/SLICES.md#substitute-a-helper) | Midpoint substitution | 44,159 | 91,742 B (`.ogp`) | 8.34 ms | 59.45 ms |

*Raw replay checks the certificate against a chosen `.ocs` or `.ogs` statement file. Linked Blood replay also compiles and links the source, reconstructs BIR obligations, and checks a concrete admission in `blood.eval`. That took [470 ms for the sieve, 464 ms for binary search and 758 ms for its substitution](docs/BENCHMARKS.md#linked-source-replay).*

<a id="replay-a-proof-offline"></a>

## Get started

For prebuilt Linux x86-64 archives, see [GitHub Releases](https://github.com/komplexkonjugat/blood-oath/releases). The `0.4.2` build produces `blood-oath-0.4.2-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz` with a companion `.sha256`. It includes `bin/blood-oath`, `bin/std-store-oath`, and 121 proof, counterexample, and BIR files. Follow the [offline guide](docs/OFFLINE.md) to replay them without a build.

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

**Upgrading from `0.4.1` or earlier?** Start from a clean checkout and regenerate linked evidence and proof caches. Explicit signatures still work; [refresh the subject labels](docs/PROOFS.md#a-compound-precondition) in ordinary contract proofs. Blood `0.0.23` keeps its workspace cache outside the checkout (`BLOOD_CACHE_DIR` must be absolute). Oath's `--cache` stores proof artifacts [separately](docs/PROGRESS.md#build-history-and-replay).

## Guarantees and trust boundary

If the trusted base holds, you can rely on a `PROVED` verdict **without reading the proof or trusting whoever wrote it** — you only review the contract or frozen Claim. Even a `--budget 0` cache hit reconstructs the obligations and runs a fresh `oath.core` check from the [fixed signature](kernel/core/signature.blood) with zero user axioms. Raw `proof replay` checks mathematics only; use linked `replay` or `equiv --replay` to bind a certificate to Blood code.

| Linked verdict | Exit | Meaning |
|---|---:|---|
| `PROVED` | `0` | `oath.core` checked every required proof and Blood's evaluator confirmed a normal return on a concrete witness. |
| `REFUTED` | `1` | Blood's evaluator reproduced a violation. Frozen refutations also prove domain membership and, for wrong answers, the expected result. |
| `UNKNOWN` | `2` | Evidence was insufficient, the program used unsupported features, or a resource limit was reached. |

- **[Supported combinations](docs/SUPPORT.md):** Scalar entries (≤ 64 input bits) support guarded arithmetic, direct calls, a restricted Boolean scan, or direct recursion with scalar or internal pair returns. Nested and sequential `while` loops can carry [owned local byte arrays](docs/BRIDGE.md#owned-byte-arrays). [Read-only entries](docs/BRIDGE.md#immutable-library-entries) take `[u32]`, `[u32; N]`, and `u32`/`u64` words, with one optional loop and one verified midpoint helper. Mutable inputs, dynamic storage, mutual recursion and effects give `UNKNOWN`.
- **Proved in Lean 4 and rechecked by `nanoda`:** [Calculus consistency, checker soundness, and modular relocation](lean/README.md#what-is-proved), plus [BIR execution, substitution, and refusal theorems](docs/PROGRESS.md#proved-in-lean) for the modeled fragments. The theorems require successful proof checking and independent validation of the program binding.
- **Compiled Lean validation:** [Every distributed pair](lean/README.md#certification-coverage) gets independent replay. Separate tests validate 20 BIR files, four substitutions and five counterexamples.
- **Opt-in kernel certification:** `--external --full-artifacts` adds Lean kernel and `nanoda` checks for selected tables, the immutable library, eight scalar programs, and two scalar comparisons. Prime and slice programs get compiled validation in both modes.
- **Tested:** [1,827 Blood↔Lean differential pairs](docs/PROGRESS.md#tested), fourteen deliberately incorrect translations, altered proofs and programs, evaluator sweeps, and stock and embedded compiler tests. Local run: **111/111 VM, 311/311 native, zero lint findings**.
- **Still trusted:** The ordinary CLI relies on Blood's lowering, BIR translation, evaluator, `oath.core` implementation, and runtime. Independent checks rely on the formal BIR model, input selection, and their own implementations. LLVM and WebAssembly code generation remain [outside the proof](DESIGN.md#trust-boundaries).

## Reproduce full verification

The first command runs the patched build, distribution checks, lint, both test engines, and [benchmarks](docs/BENCHMARKS.md). The second requires [Lean 4.37.1](lean/README.md) and GNU `time`. It runs the independent proofs, compiled validation, differential tests, small kernel examples, and `nanoda`:

```sh
blood run integration/verify.blood
(cd lean && lean --run Verify.lean --external ../build/bin/proofs ../build/bin/blood-oath)
```

For the [additional per-artifact proofs](lean/README.md#real-proofs-by-lean-kernel-reduction), add `--full-artifacts` after `--external`.

## What's next

1. **Bitwise operations (`0.5.0`).** Pack odd candidates into a bitset and prove the sieve agrees with trial division across `0..10,000,000`.
2. **Proof-directed optimization (`0.6.0`).** Remove redundant checks in BIR, validate each rewrite independently and explain the decision with `--explain-opt`.
3. **Everyday sequential Blood (`0.7.0`–`0.10.0`).** Prove the exact error offset in a scalar [UTF-8 validator](#why-oath) with typed `fails`. Add signed arithmetic, exclusive `mut` borrows, collection contracts, a [stable index](math/index.proof) and `needs`/`provide` effect traces.
4. **Stable release (`1.0.0`).** Freeze certificate formats and CLI/JSON interfaces, publish a migration guide and test the complete offline workflow on standard-library and external package code.

[Open an issue](https://github.com/komplexkonjugat/blood-oath/issues/new) with a small Blood function, its intended behavior, and a broken version to suggest a verification target. Blood Oath is unaffiliated with Anomaly and uses the [MIT License](LICENSE).
