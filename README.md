<div align="center">

# Blood Oath

**Every promise has a proof… written in Blood.**

[Get started](#get-started) · [Worked example](#a-worked-example) · [What works today](#what-works-today) · [Trust boundary](#guarantees-and-trust-boundary) · [Verification report](docs/PROGRESS.md)

</div>

Blood Oath checks whether a [Blood](https://github.com/anomalyco/blood) function terminates, avoids traps and returns the promised result **on every permitted input**. Give it a contract or a [separate specification](docs/FROZEN.md). You can save the proof, replay a counterexample, or prove that two implementations agree.

> [!WARNING]
> **Experimental, unaudited software.** Version 0.3.3 supports a [small, pure subset](#guarantees-and-trust-boundary) of Blood 0.0.23. Proofs concern Blood's intermediate representation (BIR). Source lowering and native or WebAssembly code generation remain outside the proofs.

<a id="replay-a-proof-offline"></a>

## Get started

For offline use, see the [archive and replay guide](docs/OFFLINE.md). To build from a clean checkout, install [Blood 0.0.23](https://github.com/anomalyco/blood/tree/v0.0.23#get-started), Git, tar, gzip, curl and Blood's native build tools. We tested on Linux x86-64 with Clang and LLD 21. Verification with `blood-oath` needs no external solver or Lean installation.

<details>
<summary>Install the pinned Linux x86-64 Blood binary locally</summary>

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

The [build](integration/build.blood) verifies the Blood source archive, applies a [49-line patch](integration/blood-0.0.23.patch) and builds a separate executable and standard library. `prove examples` checks all four functions marked `@oath`. To keep a function compatible with stock Blood, omit the marker and select it by name.

**Upgrading?** Use a clean checkout and regenerate linked evidence. Blood now keeps its workspace database in the user cache. If you set `BLOOD_CACHE_DIR`, use an absolute path outside the checkout. Oath's `--cache` stores proof files [separately](docs/PROGRESS.md#build-history-and-replay).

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

The sum reaches 256 before the division can bring it back to 128. Run `blood-oath replay examples example.naive build/naive.ocv` to reproduce the trap in Blood's evaluator. Both commands exit 1.

### Fix the arithmetic

Halve the distance first. The range check alone would let us return `lo` every time, so add a second postcondition for the exact average, computed in a wider type.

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

The [same symbolic argument](docs/BRIDGE.md#both-linked-midpoints) proves both widths. It accounts for every input pair, including those rejected by the entry precondition:

| Function | Admitted (`lo < hi`) | Excluded |
|---|---:|---:|
| [`midpoint`](docs/goals/midpoint.txt) (`u8`) | 32,640 | 32,896 |
| [`midpoint_u32`](docs/goals/midpoint_u32.txt) (`u32`) | 9,223,372,034,707,292,160 | 9,223,372,039,002,259,456 |

By comparison, [`singleton`](docs/goals/singleton.txt) returns `lo`. It proves the exact average by requiring `hi - lo == 1`, which admits just 255 byte pairs.

Keep the `.ocs` statements and `.ocp` proofs together. The byte midpoint proof is [15,218 bytes](docs/BENCHMARKS.md#repeatable-costs). Linked replay recompiles the source, reconstructs the obligations and checks the entire proof. `--emit-bir` also saves the exact program bytes for [independent validation](docs/BRIDGE.md#independent-scalar-validation).

## What works today

| Task | Example |
|---|---|
| [Attach a proof](docs/PROOFS.md#attaching-a-proof-to-a-blood-function) | [`remaining`](examples/remaining.blood) safely computes `60 - x - y` whenever `x + y ≤ 60`. Start with `blood-oath prove examples/remaining.blood demo.remaining --dump-obligations`, then fill the holes and pass `--proof FILE.proof`. |
| [Check a loop](docs/BRIDGE.md#scalar-loops) | [`countdown`](examples/countdown.blood) terminates at zero for every positive byte. [`first`](examples/first.blood) finds the first true flag in a local array, or returns 8 if none is set. |
| [Check recursion](docs/BRIDGE.md#direct-recursion) | [`recede`](examples/recede.blood) excludes zero at entry, satisfies the precondition at each recursive call and returns 1 for every positive byte. |
| [Freeze the specification](docs/FROZEN.md) | Four ordinary Blood functions must return `2*x` for `0 ≤ x ≤ 1,000,000`. A faulty `x + 1` is refuted at 5: **expected 10, observed 6**. |
| [Prove two implementations agree](docs/FROZEN.md#check-a-substitution) | Compare a [loop](examples/frozen/repeated.blood) with [one addition](examples/frozen/double.blood), or [two recursive calls](examples/frozen/bisect.blood) with a [recursive helper returning a pair](examples/frozen/split.blood). |

### Check an algorithm substitution

Review the [domain and result](examples/frozen/spec.proof) and [interface](examples/frozen/repeated.oath) before approving a Claim digest. Keep it independently: accepting a new digest on every run could silently approve a smaller domain.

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

Replay uses the combined `.ogs` and `.ogp` files. It relinks both functions, checks all eight modules and confirms a concrete admission for each side. The equality proof covers all 1,000,001 inputs.

<a id="types-that-depend-on-values"></a>

### Pure mathematics

The same [kernel](kernel/RULES.md) checks dependent types and [modular imports](docs/PROOFS.md#modular-imports). The library proves that [appending vectors](math/foundations.proof) of lengths `n` and `m` gives length `n + m`. It also covers [stable sorting](math/sorting.proof), [logarithmic comparison bounds for binary search](math/search.proof) and the [sum of the first million squares](math/compute.proof). These are theorems about the mathematical definitions in `.proof` files.

```sh
blood-oath proof check math/foundations.proof
blood-oath proof bench math/combined.proof --dag
```

## Guarantees and trust boundary

| Linked verdict | Exit | Meaning |
|---|---:|---|
| `PROVED` | 0 | `oath.core` checked every required proof and Blood's evaluator confirmed a normal return on a witness. |
| `REFUTED` | 1 | The evaluator reproduced a violation. Frozen refutations also prove domain membership and, for a wrong result, the expected answer. |
| `UNKNOWN` | 2 | Evidence was insufficient, the program used unsupported features, or a resource limit was reached. |

The consumer chooses the contract or specification. Even a `--budget 0` cache hit requires a fresh check from the [fixed signature](kernel/core/signature.blood), with no user axioms. Raw `proof replay` checks only the supplied mathematics. Use linked `replay` or `equiv --replay` to connect a certificate to code.

- **Scope:** Pure scalar entries with at most 64 input bits, branches, guarded arithmetic, direct calls and either one structured loop, a restricted Boolean scan or one directly recursive function. Frozen mode supports nonnegative `i64`. General slices, nested loops, mutual recursion and effects are outside the [supported fragment](docs/BRIDGE.md).
- **Proved in Lean:** [Consistency and checker soundness](lean/README.md#what-is-proved), [execution properties for eight serialized programs](lean/README.md#scalar-bir-adequacy) and both comparisons above. A second kernel, `nanoda`, checks the exported proofs.
- **Tested:** [Blood and Lean replay](docs/PROGRESS.md#tested), altered proofs and programs, evaluator results and native execution with both compilers.
- **Trusted:** The ordinary CLI relies on Blood's lowering, the BIR translator, evaluator, proof checker and runtime. The independent execution proofs bypass the Blood translator for those eight judgments. They still depend on the chosen inputs, the formal BIR model and the checking kernels. See [DESIGN.md](DESIGN.md#trust-boundaries).

## Reproduce full verification

The first command builds and tests the distribution, runs lint, both test engines and the [benchmarks](docs/BENCHMARKS.md). The second requires [Lean 4.37.1](lean/README.md) and runs the independent checks.

```sh
blood run integration/verify.blood
(cd lean && lean --run Verify.lean --external ../build/bin/proofs ../build/bin/blood-oath)
```

## Why Oath?

[Blood's UTF-8 validator](https://github.com/anomalyco/blood/blob/v0.0.23/std/bytes.blood#L1998-L2009) reports the first invalid byte. An implementation that always reports offset zero could have the same type. Our long-term goal is to **review a simple reference and prove a faster implementation agrees** even for programs like that validator. Today the doubling example demonstrates this on scalars. [Verified calls and richer data structures](DESIGN.md#calls-across-a-verification-boundary) are next.

[Suggest a verification target](https://github.com/komplexkonjugat/blood-oath/issues/new) with a small function, its intended behavior and a broken version. Blood Oath is unaffiliated with Anomaly and uses the [MIT License](LICENSE).
