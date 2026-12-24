<div align="center">

# Blood Oath

**Every promise has a proof… written in Blood.**

[Worked example](#a-worked-example) · [Get started](#get-started) · [Linked goals](docs/BRIDGE.md) · [Mathematical proofs](docs/PROOFS.md) · [Lean certification](lean/README.md) · [Guarantees](#what-a-proof-guarantees) · [Design](DESIGN.md)

</div>

Blood Oath is an experimental extension of [Blood](https://github.com/anomalyco/blood) for proving that functions meet their contracts on **every permitted input**. It works with ordinary `requires` and `ensures` clauses. When a function breaks a promise, Blood Oath can give you an input and the expression that trapped.

**Blood Oath 0.2.2 uses one proof kernel.** The same [718 lines of Blood](docs/PROGRESS.md#code-to-review) check proofs for a [stable index over arbitrary finite lists](math/index.proof), two [executable midpoint functions](examples/midpoint.blood) and a [bounded loop](examples/first.blood). The verifier derives the function claims from linked Blood intermediate representation (BIR). Every positive result, including a cache hit, requires fresh `oath.core` checking of every definition and proof.

The `u32` midpoint proof classifies **all 2⁶⁴ input pairs**. It proves exactly which pairs pass the precondition, checks each intermediate arithmetic bound and shows that every admitted call returns the floor average. [Inspect the complete goal](docs/goals/midpoint_u32.txt).

### How to check these results

From a clean checkout with [Blood 0.0.22 and native tools](#get-started):

```sh
blood run integration/verify.blood
```

This builds the verifier with a [49-line compiler patch](integration/blood-0.0.22.patch), checks the extracted distribution offline, runs both test engines and lint, and [measures proof costs](docs/BENCHMARKS.md). The tests cover forged evidence, changed contracts and actual native returns and traps. The [mathematical counterexamples](docs/PROOFS.md#checking-defective-implementations) include 14 constructive refutations and 13 false claims tested with fresh, matching digests.

For the independent check, install the [pinned Lean 4 toolchain](lean/lean-toolchain) and run after the Blood command:

```sh
(cd lean && lean --run Verify.lean --external ../build/bin/proofs ../build/bin/blood-oath)
```

The [Lean proofs](lean/README.md) establish sound acceptance for a separate checker and consistency under transparent and opaque extensions. The standalone Lean executable replays all 21 pairs, including the index and both midpoints. Lean's kernel also checks ten decoded modules by reduction, including both midpoints and the scan. The Rust kernel nanoda checks the exported theorem dependencies.

Normal Blood Oath builds and use require no Lean installation. The formal results concern the core calculus and decoded terms. Source lowering, BIR translation and native code generation remain [outside the proof](docs/PROGRESS.md#still-trusted).

## Why Blood?

Blood puts [ownership](https://github.com/anomalyco/blood/blob/v0.0.22/docs/guide/ownership.md#call-sites) and [typed effects](https://github.com/anomalyco/blood/blob/v0.0.22/docs/guide/effects.md#signatures) in function signatures. Take the [UTF-8 validator](https://github.com/anomalyco/blood/blob/v0.0.22/std/bytes.blood#L1993-L2004) in Blood's standard library:

```blood
pub fn std.bytes.validate_utf8(bytes: [u8]) fails { std.Malformed }
```

Blood checks that `validate_utf8` borrows `bytes` for reading and that callers handle or propagate `std.Malformed`. The error has an [`at` field](https://github.com/anomalyco/blood/blob/v0.0.22/std/num.blood#L118-L124) for the byte offset. For `[0x41, 0x42, 0xFF]`, the first two bytes spell `AB` and the third is invalid, so `at` should be `2`.

## Why Oath?

A validator that reports `at: 0` for every error passes those same compiler checks.

Blood's [fast implementation](https://github.com/anomalyco/blood/blob/v0.0.22/std/bytes.blood#L2082-L2186) uses SIMD and lookup tables. Its tests compare it with a [short loop](https://github.com/anomalyco/blood/blob/v0.0.22/std/bytes_tests.blood#L608-L622) that checks one UTF-8 sequence at a time.

[One test](https://github.com/anomalyco/blood/blob/v0.0.22/std/bytes_tests.blood#L1212-L1228) tries all 65,536 combinations of the two bytes at offsets 19 and 20 in a 72-byte buffer. There are 2<sup>576</sup> possible buffers of that length alone.

We want you to be able to **review the simple version and ship the fast one**. A [future verifier](#roadmap) could check that the optimized code accepts exactly the same inputs as the loop, reports the same error offsets and never reads out of bounds. Today's [supported fragment](#scope-and-trust) is much smaller. The midpoint example shows how it works.

## A worked example

If both ends of a range fit in a byte, so does the midpoint. Why does this overflow?

### A midpoint for binary search

Given a nonempty range `[lo, hi)`, [our function](examples/midpoint.blood#L12-L17) promises to return an index inside it. Let's pick the middle.

```blood
fn naive(lo: u8, hi: u8) -> u8
    requires lo < hi
    ensures { result => lo <= result && result < hi }
{
    (lo + hi) / 2
}
```

When `lo` starts at zero, the sum fits. What happens after the first step? Ask [Blood Oath](#get-started) to check the function:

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

### Fix the arithmetic

The midpoint is `128`, but the sum reaches `256` before we divide. To reproduce the trap, run `blood-oath replay examples example.naive build/naive.ocv`. Both commands exit with code 1. Blood's evaluator must agree on the input, trap and source location.

```text
index           2             128             254
               |---------------|---------------|
offset         0              126             252
```

Halve the distance, then add `lo` back: `2 + (254 - 2) / 2 = 128`.

### Strengthen the contract

Simply returning `lo` would [satisfy the range clause](DESIGN.md#midpoint-verification). We promised *an index*. We never promised *the middle*.

The [second `ensures` clause](examples/midpoint.blood#L3-L10) asks for the average rounded down. It uses `u16` so the sum fits.

```blood
@oath
fn midpoint(lo: u8, hi: u8) -> u8
    requires lo < hi
    ensures { result => lo <= result && result < hi }
    ensures { result => result.to_u16() == (lo.to_u16() + hi.to_u16()) / 2 }
{
    lo + (hi - lo) / 2
}
```

`@oath` marks the function for verification. Write the five characters together, once, without arguments: `@ oath` and `@oath()` are errors. Prove the two calculations agree, then replay the proof:

```sh
blood-oath prove examples example.midpoint --out build/midpoint.ocp
blood-oath replay examples example.midpoint build/midpoint.ocp --dump
blood-oath prove examples example.midpoint_u32 --out build/midpoint_u32.ocp
blood-oath replay examples example.midpoint_u32 build/midpoint_u32.ocp --dump
```

```text
PROVED  example.midpoint
  ...
  proof       32640 of 65536 inputs admitted; 32896 excluded
  core        7803 nodes, 271253 fuel, 6968 peak; 7948 OCS / 15218 OCP bytes
```

### Which inputs does the proof cover?

Both [linked goals](docs/BRIDGE.md#both-linked-midpoints) use one derivation for widths `w ≥ 2`. The contract widens to `u16` or `u64` before addition. The proof shows that the subtraction, both additions and both divisions are safe on their respective paths. Each function has a separate checked return witness `(0,1)`.

| Inputs | All pairs | Admitted: `lo < hi` | Excluded |
|---|---:|---:|---:|
| [Two `u8`s](docs/goals/midpoint.txt) | 65,536 | 32,640 | 32,896 |
| [Two `u32`s](docs/goals/midpoint_u32.txt) | 18,446,744,073,709,551,616 | 9,223,372,034,707,292,160 | 9,223,372,039,002,259,456 |

We [ran every byte pair](#testing-the-verifier) to double-check. The original addition overflowed on 16,256 admitted pairs. The `u32` proof is symbolic; its counts follow from the ordered domain.

[Require a single-element range](examples/midpoint.blood#L19-L26) and `lo` really is the midpoint. [That proof](docs/goals/singleton.txt) covers just 255 pairs.

## Get started

You'll need [Blood 0.0.22](https://github.com/anomalyco/blood/tree/v0.0.22#get-started) on `PATH`, Git, tar, gzip, curl and Blood's native build tools. We've tested the build on Linux x86-64 with Clang and LLD 21.

**Upgrading from 0.2.1:** start with a clean checkout so the build can install the new compiler sources. Update any explicit Blood toolchain pins to `0.0.22`. Rebuild the executable and its standard library together, then regenerate linked proofs and caches. Both releases use BIR v31, but linked proofs also bind the compiler image and standard library. The [18 mathematical proof pairs](integration/proofs.sha256) are unchanged.

<details>
<summary>Install Blood locally</summary>

```sh
mkdir -p build
curl -fsSLo build/install-blood.sh \
  https://raw.githubusercontent.com/anomalyco/blood/v0.0.22/tools/install/install.sh
sh build/install-blood.sh --version 0.0.22 --root "$PWD/build/toolchain"
export PATH="$PWD/build/toolchain/bin:$PATH"
```

</details>

From the repository root:

```sh
blood run integration/build.blood -- --release
export PATH="$PWD/build/bin:$PATH"
blood-oath prove examples
```

The last command proves the four marked functions in the [example package](examples/): `example.first`, `example.midpoint`, `example.singleton` and `example.midpoint_u32`. Follow the [worked example](#a-worked-example) to reproduce an overflow and replay the proof of the corrected function.

The [build](integration/build.blood) verifies the upstream source archive, applies a [small compiler patch](integration/blood-0.0.22.patch) and builds `blood-oath` alongside its own standard library. Your installed `blood` stays unchanged.

For a development build, run `blood run integration/build.blood`. For an offline build, put the [pinned source archive](https://codeload.github.com/anomalyco/blood/tar.gz/refs/tags/v0.0.22) at `build/blood-0.0.22.tar.gz` first. The build reuses the extracted packages only if they still match the patched sources.

### Check a mathematical proof

```sh
blood-oath proof check math/foundations.proof
blood-oath proof certify math/sorting.proof --out build/sorting.ocp
blood-oath proof replay math/sorting.proof build/sorting.ocp
blood-oath proof check math/index.proof
```

The [sorting proof](math/sorting.proof) covers arbitrary finite lists, including duplicate keys and records with distinct payloads. The [binary searches](math/search.proof) take at most `ceil(log₂(n+1))` pivot comparisons. Traversing a linked list to reach a pivot takes additional work.

The [index theorem](math/index.proof) combines the two results. For every small record type `T`, finite list `records`, pure total `key : T -> Nat` and query `target`, it proves:

```text
lookup(T,build_index(T,records,key),target)
    == filter(T,fn(x) => same(key(x),target),records)
```

For example, looking up key `2` in an index built from `[(2,7), (1,5), (2,8)]` gives `[(2,7), (2,8)]` in that order. [Try the example](math/examples.proof) with either sort. The [proof guide](docs/PROOFS.md) shows how to write a theorem, inspect a goal, export statements separately and check evidence offline.

### Select functions and reuse proofs

`blood-oath` accepts Blood's ordinary `check`, `build`, `run` and `test` commands. You can ask `prove` to check every marked function or name a function directly, including one with no marker.

```sh
blood-oath prove examples --cache build/proofs --json
blood-oath prove examples example.midpoint --cache build/proofs --budget 0 --json
```

The first command caches evidence for all four marked functions. The second checks the cached midpoint proof with no search budget. An unrelated edit can leave the proof reusable. Changes to a linked function, its contract, the compiler image or the pinned definitions invalidate it. Every cache hit goes through replay.

The path can be a standalone file, package or workspace. With no arguments, `prove` looks in the current directory. `--json` returns an array for marked targets and one object for a named function. Domain counts are decimal strings. `--budget` bounds new search from 0 to 200,000; the [kernel limits](kernel/RULES.md#ordered-modules) apply independently. `--dump` prints the checked linked goals. See `blood-oath prove --help` for the full syntax.

### Replay a proof offline

Run `blood run integration/build.blood -- --dist` to package the verifier, standard library, mathematical sources, specifications and evidence, plus the linked examples and reports. The build extracts the archive and replays every packaged proof before saving the archive and checksum in `build/`. It keeps a copy of the replayed pairs in `build/bin/proofs/`. From the extracted `blood-oath/` directory, run:

```sh
sha256sum -c proofs/SHA256SUMS proofs/LINKED.sha256
bin/blood-oath replay examples example.midpoint proofs/midpoint.ocp --json
bin/blood-oath replay examples example.midpoint_u32 proofs/midpoint_u32.ocp --dump
bin/blood-oath replay examples example.first proofs/first.ocp
bin/blood-oath proof replay math/index.proof proofs/index.ocp
bin/blood-oath proof replay proofs/index.ocs proofs/index.ocp --json
```

The [offline guide](docs/OFFLINE.md) explains what to review. Standalone `proof replay` needs just the executable, chosen `.ocs` statements and `.ocp` evidence. Source `replay` additionally links the selected function and compares all reconstructed statements. Keep the two files together. Regenerate older `OATH1` certificates with `prove`; they cannot authorize a verdict.

## What a proof guarantees

If the [trusted base](DESIGN.md#trust-boundaries) is correct, you can rely on a proved contract **without reading the proof or trusting its author**. You still need to review the contract and the definitions it uses.

### Mathematical proofs

The `proof` commands check pure terms against dependent types. Replay starts with the [fixed signature](kernel/core/signature.blood), checks every definition and theorem in order, and accepts no user axioms. The kernel checks the proof even if the certificate has the right checksum.

The consumer chooses the claims. When relying on `.proof` source, you also rely on the frontend to translate the intended statements and definitions correctly. An independently supplied `.ocs` bypasses that translation during replay. Both paths rely on the [kernel](kernel/RULES.md#closed-dependent-terms) and the correct execution of the checker itself.

### Blood contracts

For `prove` and `replay`, Blood Oath checks **total correctness** at the level of Blood's intermediate representation (BIR). For every permitted input, the function must terminate without trapping, meet the preconditions of every function it calls, and satisfy all its postconditions.

A false entry precondition excludes an input. A trap while evaluating that precondition is a violation. A proof also needs a concrete input that returns normally. Contradictory preconditions cannot yield `PROVED`.

| Verdict | Exit | Meaning |
| --- | ---: | --- |
| **Proved** | `0` | The kernel accepted the proof and Blood confirmed the normal return. |
| **Refuted** | `1` | Blood reproduced a violation at the reported location. |
| **Unknown** | `2` | The verifier could establish neither result. The report explains why. |

A batch reports every selected function and exits with the highest code. Invalid usage also exits with `2`. Only `0` passes a required check.

### Scope and trust

The [linked fragment](docs/BRIDGE.md#control-flow-and-arithmetic) supports pure scalar programs over `()`, `bool`, `u8`, `u16`, `u32` and `u64`, with up to 64 input bits. It handles branches, acyclic direct calls, comparisons, guarded arithmetic, unsigned widening and explicit unsigned wrapping addition and subtraction. It also supports [one bounded loop](docs/BRIDGE.md#one-bounded-loop) over an immutable local Boolean array. Recursion, other cycles, multiplication, signed arithmetic, exhausted budgets and rejected proofs yield `UNKNOWN`. Ordinary Blood code outside the selected closure can use the rest of the language.

The verifier links the selected function and its callees, [symbolically executes](oath/trace.blood) the BIR and [constructs core statements](oath/bridge.blood). [Replay](oath/replay.blood) rebuilds the goals, checks the [evidence](kernel/RULES.md#what-the-consumer-checks) and runs concrete witnesses in Blood's evaluator. The optional [Boolean proof producer](prover/README.md) has its own 32-bit search limit. The verifier has no dependency on it.

**The program guarantee stops at BIR.** It depends on faithful lowering of source and contracts, the symbolic model and its path coverage, the [Blood checker](kernel/core/module.blood) and the evaluator. The core accepts no user axioms. See the [trust report](docs/PROGRESS.md) for the Lean assumptions, scan frame and index checks, and compiler and runtime boundary.

## Types that depend on values

Blood has `Vec<T>`. In `.proof` files, `Vector<T, n>` has exactly `n` elements. This definition from [foundations.proof](math/foundations.proof) recurses on the left vector:

```text
def append(T: Type, n: Nat, m: Nat, xs: Vector<T, n>, ys: Vector<T, m>)
    -> Vector<T, n + m> {
    induction xs {
        Nil => ys
        Cons(k, x, tail, ih) => Cons(T, k + m, x, ih)
    }
}
```

Appending vectors of lengths `2` and `3` would give you a `Vector<T, 5>`. The same type would also allow the five elements in reverse order.

The [dependent core](kernel/RULES.md#closed-dependent-terms) rejects the [off-by-one version](math/rejected/append_length.proof). The theorem `append_order` proves the ordered fold law for every result type, step, and seed. `fold_rebuild` shows that such a fold can recover the complete vector. These results concern the definitions in `.proof` source. The compiler does not yet connect them to executable Blood functions.

## Roadmap

1. **End-to-end proof checking (first alpha).** Check proofs and counterexamples against linked Blood functions. Validate the [midpoint example](DESIGN.md#midpoint-verification) by exhaustive execution and check length-indexed `append` in a small dependent core.
2. **Mathematical foundations (alpha.2).** Check [indexed vectors](#types-that-depend-on-values), stable sorting, binary search and exact lookup in a dependent source language. See [validation and limits](docs/PROGRESS.md).
3. **One calculus (0.2.2).** Check [linked Blood goals](docs/BRIDGE.md) and pure mathematics in the same core. Certify the checking algorithm in Lean and independently replay both kinds of proof.
4. **Verified standard library.** Formalize the BIR translation, scale checked imports and extend the loop model to slices and mutable data. Prove that Blood's [optimized UTF-8 validator](#why-oath) agrees with its scalar reference on every input.
5. **Ownership and effects.** Develop [specifications for services and linear resources](DESIGN.md#computation-ownership-and-effects) so programs can prove guarantees about allocation, filesystem access, and cleanup.
6. **Verified compilation.** Carry proofs from Blood source through optimization and code generation to [executable machine code](DESIGN.md#from-source-to-machine-code). Ultimately, verify Blood's own compiler.

We want verification to stay fast and incremental for [agents](DESIGN.md#agent-first-verification), and optimized executables to remain competitive with ordinary Blood builds.

## Testing the verifier

From the repository root:

```sh
blood run integration/verify.blood
```

The [Blood workflow](.github/workflows/verify.yml) runs this command, verifies both manifests and saves the goals and seven samples per benchmark. The [Lean workflow](.github/workflows/lean.yml) generates its own release pairs. See the [reproduction guide](docs/PROGRESS.md#reproduction) and [measurements](docs/BENCHMARKS.md) for phase timings, whole-process replay, memory use and certificate sizes.

The [exhaustive tests](oath/exhaustive_tests.blood) compare the symbolic execution with Blood's evaluator on all 65,536 inputs to each of nine midpoint variants: **589,824 executions**, including excluded inputs. One variant fails only on `(254, 255)`. A separate test checks byte arithmetic and its fault conditions for every operand pair.

The [integration suite](integration/cli_tests.blood) checks independent-process replay and compatibility with Blood's unmodified `blood_core` package. [Native tests](integration/native_tests.blood) run the two midpoints and the scan with both stock and marked Blood in development and release profiles.

## Contributing

[Open an issue](https://github.com/komplexkonjugat/blood-oath/issues/new) to discuss a [design question](DESIGN.md#open-research-questions) or suggest an example. Include a small Blood function, what it should do, and a version that gets it wrong. If both versions satisfy the contract, tell us what's missing.

## Project affiliation

Blood Oath is unaffiliated with Anomaly.

## License

[MIT License](LICENSE)
