<div align="center">

# Blood Oath

**Every promise has a proof, written in Blood.**

[Website](https://blood-oath.bloodpkgs.org) · [Why Oath](#why-oath) · [Worked example](#a-worked-example) · [Binary search](#reuse-the-proof-in-binary-search) · [Algorithm substitution](#check-an-algorithm-substitution) · [Prime sieve](#count-primes-with-a-mutable-array) · [Get started](#get-started) · [Trust boundary](#guarantees-and-trust-boundary) · [Report](docs/PROGRESS.md)

</div>

> [!WARNING]
> **Experimental, unaudited pre-alpha software.** Version `0.5.0` targets [Blood 0.0.23](https://github.com/anomalyco/blood/tree/v0.0.23). Proofs cover programs in Blood's intermediate representation. Translation from source and generation of native or WebAssembly code remain [outside the proof](docs/PROGRESS.md#still-trusted).

Blood Oath checks that a [Blood](https://github.com/anomalyco/blood) function terminates, avoids traps and returns the promised result **on every permitted input**. Write a **contract** on the function, or pin the promise outside the code as an [Oath](docs/FROZEN.md). With an Oath, whoever rewrites the code can replace every proof without weakening the promise.

The dependent-type Proof Kernel checks each certificate from scratch. Running Blood Oath requires no solver or Lean installation.

*Does all this dependent type theory talk confuse you because you just wanted an auth library? You're probably looking for [baronunread/blood-oath](https://github.com/baronunread/blood-oath).*

- **Counterexample:** A [wrong bit mask](docs/PRIMES.md#the-wrong-mask) counts **5** primes through 9, where there are only **4**.
- **Verified substitution:** A [packed sieve](#count-primes-with-a-mutable-array) agrees with trial division on all **10,000,001** inputs.
- **Verified reuse:** [Binary search](#reuse-the-proof-in-binary-search) reuses the midpoint proof for slices of up to **2³²−1** elements.
- **Proof Kernel:** [704 lines of code](kernel/core/) in pure Blood check portable certificates with no package dependencies or user axioms.

[Independent soundness proofs](lean/README.md) in Lean 4, rechecked by `nanoda`, explain why the formal checking rules imply the promised behavior.

| Directory | Contents |
|---|---|
| [`kernel/core/`](kernel/core/) | Proof Kernel |
| [`oath/`](oath/) | Command-line verifier for contracts, Oaths and substitutions |
| [`proof/`](proof/) and [`math/`](math/) | Proof language and mathematical library |
| [`examples/`](examples/) | Loops, recursion, [binary search](docs/SLICES.md) and [prime counting](docs/PRIMES.md) |
| [`lean/`](lean/README.md) | Independent checker and soundness proofs |
| [`docs/`](docs/PROGRESS.md) | [Supported programs](docs/SUPPORT.md), [writing proofs](docs/PROOFS.md), [offline guide](docs/OFFLINE.md) and [measurements](docs/BENCHMARKS.md) |

## Why Blood?

Blood puts [ownership](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ownership.md#call-sites) and [typed effects](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/effects.md#signatures) directly in function signatures. Take the [UTF-8 validator](https://github.com/anomalyco/blood/blob/v0.0.23/std/bytes.blood#L1998-L2009) in Blood's standard library:

```rust
pub fn std.bytes.validate_utf8(bytes: [u8]) fails { std.Malformed }
```

Blood guarantees `validate_utf8` only reads `bytes` and that callers handle or propagate `std.Malformed`. The error carries an `at` field for the first invalid byte offset: for `[0x41, 0x42, 0xFF]`, `at` must be `2`.

## Why Oath?

A validator that returns `at: 0` for every error passes those same type, ownership, and effect checks.

Blood tests its fast validator, which uses SIMD and lookup tables, against a short loop. One test sweeps 65,536 two-byte combinations in a 72-byte buffer. There are 2<sup>576</sup> possible inputs of that length alone.

Our goal: **review a simple implementation, optimize it beyond recognition, and keep the original correctness guarantee.** Today you can check that a binary search agrees with a linear scan on every sorted `u32` slice whose length fits in `u32`. Byte slices and SIMD are still ahead.

## A worked example

Run these commands in order from the repository root with `build/bin` on `PATH`. [Get started](#get-started) covers installation. The examples that find a bug exit with status 1.

### A midpoint for binary search

Both ends of this interval fit in a byte. So does their midpoint. The [function's contract](examples/midpoint.blood#L12-L17) says which inputs are permitted (`requires`) and what the result must satisfy (`ensures`). Can the addition still overflow?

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

The [same proof argument](docs/BRIDGE.md#both-linked-midpoints) covers both widths. It accounts for every input pair, including those rejected by the precondition:

| Function | Admitted (`lo < hi`) | Excluded | Certificate (`.ocp`) |
|---|---:|---:|---:|
| [`midpoint`](docs/goals/midpoint.txt) (`u8`) | 32,640 | 32,896 | 15,218 B |
| [`midpoint_u32`](docs/goals/midpoint_u32.txt) (`u32`, all 2⁶⁴ pairs) | 9,223,372,034,707,292,160 | 9,223,372,039,002,259,456 | 15,362 B |

[`singleton`](docs/goals/singleton.txt) returns `lo` and proves the exact average by requiring `hi - lo == 1`. That leaves just 255 byte pairs. Check the precondition as carefully as the result. The `--emit-bir` option saves the program in Blood's intermediate representation (BIR) for [independent Lean validation](docs/BRIDGE.md#independent-scalar-validation).

### Reuse the proof in binary search

Where should `1` go in `[1,1]`? [Change `<` to `<=`](examples/binary_search.blood#L5-L23) and the insertion position moves from `0` to `2`. Both loops are safe. Only the first meets the [lower-bound specification](examples/slices/search.proof).

Use the midpoint certificate you just made. The [Oath manifest](examples/slices/lower.oath) selects the definition to check. Pin the [Oath hash](docs/FROZEN.md#review-the-oath) independently after reviewing it. The CLI calls these inputs `--frozen` and `--expect-claim`.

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

For the individual search, you can use the [10-line attachment](examples/slices/lower_short.proof). `attach entry := …` proves the Oath for the whole domain. `attach live := …` proves a particular input is allowed. The verifier reconstructs both obligations and runs that input, the **admission witness**, to rule out an empty domain. The longer file above also proves `swap` for helper substitution.

```sh
blood-oath prove examples example.binary_search --frozen "$s/lower.oath" \
  --expect-claim "$lower" --proof "$s/lower_short.proof" --callee-proof build/midpoint_u32.ocp \
  --budget 0 --costs --json > build/search-costs.json
```

[`costs.checking.work`](docs/PROOFS.md#inspect-proof-costs) reports the work needed to check the certificate. `costs.elaboration` gives the cost of turning the sources into proof terms. The short form cuts [three attachments from 119 to 35 lines](docs/BENCHMARKS.md#attachment-size-and-cost) while producing byte-identical certificates.

### Check an algorithm substitution

Can a single addition replace a loop that runs a million times? [Review the Oath](examples/frozen/spec.proof): for every `x` from 0 through 1,000,000 the answer must be `2*x`. `claim` prints a candidate Oath hash. Pass the independently approved value to `equiv`:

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

Both `equiv` commands return `PROVED`. Replay relinks both functions, checks the combined certificate and runs both admission witnesses. The loop and the addition return the same answer across all **1,000,001 inputs**. A [faulty `x + 1` variant](docs/FROZEN.md#refute-a-wrong-result) gives `REFUTED` at `5`: **expected 10, observed 6**.

### Count primes with a mutable array

The [packed sieve](examples/primes/packed.blood) counts 2 separately and stores one bit per odd number. Each byte covers a block of 16 integers. For each unmarked odd `p`, cross out its odd multiples starting at `p*p`:

```rust
let m = p * p
while m <= n {
    a[m.to_u64() / 16] = a[m.to_u64() / 16] | (1u8 << ((m.to_u64() / 2) % 8).to_u8())
    m += 2 * p
}
```

Change the write mask to use `m % 8`. At 9 that sets bit 1, which belongs to 3. The sieve has already counted 3. When it reaches 9 it reads bit 4, finds it clear and counts a fifth prime. Both accesses are in bounds.

The [pointwise proof](examples/primes/nine.proof) establishes that 9 is permitted and the answer is 4. Blood's evaluator reproduces 5. Both commands return `REFUTED` and exit 1:

```sh
p=examples/primes
full=50f2ff71d46ba4babba4d3de760abe4215d2a88dea2b18613197bac6ebc23430
blood-oath prove "$p/mask.blood" demo.mask --frozen "$p/mask.oath" \
  --expect-claim "$full" --counterexample 9:4 --proof "$p/nine.proof" --budget 0 --out build/mask.ocv
blood-oath replay "$p/mask.blood" demo.mask build/mask.ocv \
  --frozen "$p/mask.oath" --expect-claim "$full"
```

Keep the [same Oath](examples/primes/spec.proof) and compare the corrected sieve with trial division:

```sh
blood-oath equiv "$p/trial.blood" demo.trial "$p/packed.blood" demo.packed \
  --frozen "$p/trial.oath" --right-frozen "$p/packed.oath" --expect-claim "$full" \
  --left-proof "$p/trial.proof" --right-proof "$p/packed.proof" --budget 0 --out build/trial-packed.ogp
blood-oath equiv "$p/trial.blood" demo.trial "$p/packed.blood" demo.packed \
  --frozen "$p/trial.oath" --right-frozen "$p/packed.oath" --expect-claim "$full" \
  --replay build/trial-packed.ogp
```

`PROVED`: both terminate and return the exact prime count through **10,000,000**. The [proof](docs/PRIMES.md#what-each-bit-means) shows that each write preserves even the other seven bits in the same byte. The largest odd candidate fits at byte 624,999, bit 7. The [one-byte-per-integer sieve](docs/PRIMES.md#what-each-byte-means) has a separate Oath through 1,000,000, so it cannot replace either program here.

## What works today

| Capability | Example |
|---|---|
| **[Compare two slices](docs/SLICES.md#compare-two-slices)** | [`first_diff`](examples/first_diff.blood) finds the first mismatch or returns the shorter length. A one-sided test fails on `[1,3]` and `[1,2]`: **expected 1, observed 2**. |
| **[Attach your own proof](docs/PROOFS.md#short-attachments)** | [`count_lt`](docs/SLICES.md#count-matches-in-arbitrary-order) counts matches in any order. Run `--dump-obligations`, supply terms with `--proof FILE.proof` and [inspect a mismatch](docs/PROOFS.md#read-a-failed-conversion) with `--json`. |
| **[Loops](docs/BRIDGE.md#scalar-loops)** | [`countdown`](examples/countdown.blood) terminates at zero for every positive byte. [`first`](examples/first.blood) scans a local Boolean array. The prime counters use nested loops. |
| **[Fixed-width words](docs/BRIDGE.md#fixed-width-words)** | Narrow an integer, combine unsigned words with AND or OR, or shift left or right. Shifting a byte by eight places [traps](lean/Checks/words/count.blood). |
| **[Direct recursion & pair returns](docs/BRIDGE.md#direct-recursion)** | [`recede`](examples/recede.blood) proves a recursive contract; [`bisect`](examples/frozen/bisect.blood) ↔ [`split`](examples/frozen/split.blood) proves a 2-way recursive function agrees with a tuple-returning helper across `0..1,000,000`. |
| **[Pinned Oaths](docs/FROZEN.md)** | Keep the Oath hash fixed while changing implementations, proofs or private lemmas. |
| **[Modular imports](docs/PROOFS.md#modular-imports)** | Share checked dependencies across files. The [combined library](math/combined.proof) uses 27 modules. |

<a id="types-that-depend-on-values"></a>

### Pure mathematics

The same [Proof Kernel](kernel/RULES.md) checks dependent types and modular libraries: [length-indexed vectors](math/foundations.proof), [stable mergesort](math/sorting.proof), [logarithmic binary-search bounds](math/search.proof), [exact stable lookup](math/index.proof), [fixed-width words](math/words.proof), [prime counting](math/primes.proof) and [the sum of the first million squares](math/compute.proof).

```sh
blood-oath proof check math/foundations.proof
blood-oath proof bench math/combined.proof --dag
```

<a id="measured-proof--replay-costs"></a>

### Standalone Check and source Replay

**Standalone Check** verifies a certificate (`.ocp` or `.ogp`) against the selected statement file (`.ocs` or `.ogs`) without invoking the Blood compiler or a solver. The Blood Proof Kernel and our independent Lean reference checker read identical bytes.

**Source Replay** recompiles and links the Blood program. For a certificate, it reconstructs the obligations, checks the proof and runs the program on the admission witness. For a counterexample (`.ocv`), it reproduces the violation in Blood's evaluator (`blood.eval`). The [counterexample timings](docs/BENCHMARKS.md#linked-source-replay) include that run.

| Program | Certificate | Blood Check | Source Replay | Independent Lean reference checker |
|---|---:|---:|---:|---:|
| [Byte midpoint](docs/goals/midpoint.txt) | 15,218 B | 1.64 ms | 561 ms | 8.18 ms |
| [`u32` midpoint](docs/goals/midpoint_u32.txt) | 15,362 B | 1.73 ms | 551 ms | 7.74 ms |
| [Boolean scan](docs/goals/first.txt) | 17,731 B | 1.74 ms | 545 ms | 8.48 ms |
| [Loop ↔ addition](examples/frozen/repeated.blood) | 36,943 B | 3.10 ms | 885 ms | 17.98 ms |
| [Recursive substitution](examples/frozen/bisect.blood) | 40,845 B | 3.89 ms | 898 ms | 22.72 ms |
| [Trial division](examples/primes/trial.blood) | 57,647 B | 6.05 ms | 557 ms | 40.15 ms |
| [Byte sieve](examples/primes/sieve.blood) | 68,492 B | 6.60 ms | 575 ms | 44.15 ms |
| [Packed sieve](examples/primes/packed.blood) | 96,958 B | 11.42 ms | 552 ms | 78.06 ms |
| [Trial ↔ packed](docs/PRIMES.md#check-the-full-domain-substitution) | 105,914 B | 13.90 ms | 933 ms | 93.76 ms |
| [Two-slice comparison](examples/first_diff.blood) | 80,050 B | 6.87 ms | 555 ms | 44.62 ms |
| [Binary search](examples/binary_search.blood) | 89,856 B | 8.09 ms | 560 ms | 54.98 ms |
| [Midpoint substitution](docs/SLICES.md#substitute-a-helper) | 91,742 B | 8.69 ms | 941 ms | 56.57 ms |

Local medians on Linux x86-64 (Ryzen 9 9950X3D), including process startup. We ran seven fresh processes per command after one warm-up, reversing order each round. [Full measurements](docs/BENCHMARKS.md#whole-process-measurements) cover all 24 modules, 27 graphs and 29 source reports. Certificate sizes exclude the companion statement file.

<a id="replay-a-proof-offline"></a>

## Get started

For prebuilt Linux x86-64 archives, see [GitHub Releases](https://github.com/komplexkonjugat/blood-oath/releases). The `0.5.0` build produces `blood-oath-0.5.0-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz` with a companion `.sha256`. It includes `bin/blood-oath`, `bin/std-store-oath` and [130 files](docs/PROGRESS.md#reproduction) containing statements, certificates, counterexamples and BIR. Follow the [offline guide](docs/OFFLINE.md) to check them without a build.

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

**Upgrading from `0.4.2`?** Existing Oath hashes carry over. The compiler image changes, so regenerate linked certificates and counterexamples in a fresh [evidence cache](docs/PROGRESS.md#build-history-and-replay) (`--cache`). For explicit contract proofs, [refresh the subject labels](docs/PROOFS.md#a-compound-precondition). Blood keeps its separate workspace cache outside the checkout (`BLOOD_CACHE_DIR` must be absolute).

## Guarantees and trust boundary

Review the contract or pinned Oath. The proof author, proof search and cache have no authority to weaken it. Every `PROVED` verdict, even a `--budget 0` cache hit, reconstructs the obligations and runs a fresh `oath.core` check from the [fixed signature](kernel/core/signature.blood). Use `replay` or `equiv --replay` to bind a certificate to Blood code. Standalone `proof replay` checks the mathematics alone.

| Linked verdict | Exit | Meaning |
|---|---:|---|
| `PROVED` | `0` | The certificate covers every permitted input. Blood's evaluator confirmed a normal return on the admission witness. |
| `REFUTED` | `1` | Blood's evaluator reproduced a violation. Under an Oath, the counterexample also proves domain membership and, for a wrong answer, the expected result. |
| `UNKNOWN` | `2` | No proof or confirmed violation, an unsupported feature, or an exhausted resource limit. |

[Supported combinations](docs/SUPPORT.md) include unsigned words, loops with owned local byte arrays, direct recursion and read-only `u32` slices. Mutable parameters, dynamic storage, signed shifts, mutual recursion and effects give `UNKNOWN`.

| Boundary | Scope |
|---|---|
| **Proved** | The selected BIR program meets its contract or Oath, including termination and safety. Substitution also proves equality on the whole permitted domain. |
| **Formal rules proved sound** | Lean 4 and `nanoda` check [independent soundness proofs](docs/PROGRESS.md#formal-rules-proved-sound) for the calculus, checker and BIR execution rules. Applying them to a program requires a checked proof, a validated program binding and an interpretation of the promise. |
| **Tested** | [Local runs](docs/PROGRESS.md#tested): 111/111 VM, 318/318 native, zero lint findings, 1,877 Blood and Lean comparisons and 22 deliberately incorrect translations. Compiled Lean validates 22 BIR files, five substitutions and six counterexamples. |
| **Trusted** | The [ordinary CLI](DESIGN.md#trust-boundaries) relies on source lowering, BIR translation, the Blood Proof Kernel implementation, evaluator and runtime. Independent checks rely on the BIR model, input selection and their checkers. LLVM and WebAssembly code generation remain outside the proof. |

## Reproduce full verification

The first command runs the patched build, distribution checks, lint, both test engines, and [benchmarks](docs/BENCHMARKS.md). The second requires [Lean 4.37.1](lean/README.md) and GNU `time`. It runs the independent proofs, compiled validation, differential tests, small kernel examples, and `nanoda`:

```sh
blood run integration/verify.blood
(cd lean && lean --run Verify.lean --external ../build/bin/proofs ../build/bin/blood-oath)
```

For [additional Lean kernel reductions](lean/README.md#real-proofs-by-lean-kernel-reduction), add `--full-artifacts` after `--external`. These cover selected proof tables, eight scalar programs, two substitutions and the literal bytes of the eight word controls. Both modes use compiled validation for the distributed prime and slice programs.

## What's next

1. **Proof-directed optimization.** Use proofs to remove redundant runtime checks, validate each rewrite independently and explain each decision.
2. **More Blood programs.** Extend support to signed arithmetic, exclusive `mut` borrows, collection contracts and typed failures. One target is the exact error offset in a scalar [UTF-8 validator](#why-oath).

[Open an issue](https://github.com/komplexkonjugat/blood-oath/issues/new) with a small Blood function, its intended behavior, and a broken version to suggest a verification target. Blood Oath is unaffiliated with Anomaly and uses the [MIT License](LICENSE).
