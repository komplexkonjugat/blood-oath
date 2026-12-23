<div align="center">

# Blood Oath

**Every promise has a proof… written in Blood.**

[Worked example](#a-worked-example) · [Get started](#get-started) · [Mathematical proofs](docs/PROOFS.md) · [Proof guarantees](#what-a-proof-guarantees) · [Design](DESIGN.md) · [Roadmap](#roadmap)

</div>

Blood Oath is an experimental, agent-first extension of [Blood](https://github.com/anomalyco/blood) for proving that functions meet their existing contracts on **every permitted input**. Our long-term goals include [full dependent type theory](DESIGN.md#dependent-core) and [verified compilation](DESIGN.md#from-source-to-machine-code).

> [!NOTE]
> **0.1.0-alpha.2 — Mathematical Foundations** adds a [dependent proof language](docs/PROOFS.md). `oath.core` checks theorems about pure `.proof` definitions. `oath.kernel` checks Boolean goals for [acyclic Blood intermediate code](#scope-and-trust) with at most 32 input bits. Neither verifies compiled machine code.
> [Build from source](#get-started) to [check the stable index](#check-a-mathematical-proof) or [find and fix an integer overflow](#a-worked-example). See [milestone status](docs/PROGRESS.md) for validation and limits.

Blood already gives us executable contracts, ownership, and typed effects. Blood Oath builds on those foundations, with the goal of making correctness proofs as natural to write, check, and reuse as Blood programs themselves.

We've written the extension in Blood and integrated it with Blood's compiler and tools. Our goal is a **strict superset**: every valid Blood program should work unchanged, so you can keep using your packages and the standard library.

- **Machine-checked proofs.** An agent can write a function and its contract, then ask Blood Oath to find a proof. Anyone can [replay the check independently](DESIGN.md#reproducible-evidence) with a small, deterministic [proof kernel](kernel/RULES.md) written in Blood.
- **Fast feedback for agents.** The verifier can [reuse proofs](#select-functions-and-reuse-proofs) after unrelated edits and report counterexamples with source locations in JSON. We want the compiler to point agents to the source of each [machine-readable proof obligation](DESIGN.md#agent-first-verification).
- **Dependent types.** The [mathematical checker](#types-that-depend-on-values) verifies that appending vectors of lengths `n` and `m` gives the elements in order with length `n + m`.
- **Effects and ownership.** With [formal specifications for effects](DESIGN.md#computation-ownership-and-effects), you could prove that an upload writes only inside its assigned directory and closes every file it opens, even if a write fails.
- **Verified compilation.** A proof about a Blood function should hold for [the machine code the compiler generates](DESIGN.md#from-source-to-machine-code).

## Why Blood?

Blood puts [ownership](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/ownership.md#call-sites) and [typed effects](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/effects.md#signatures) in function signatures. Take the [UTF-8 validator](https://github.com/anomalyco/blood/blob/v0.0.19/std/bytes.blood#L1907-L1918) in Blood's standard library:

```blood
pub fn std.bytes.validate_utf8(bytes: [u8]) fails { std.Malformed }
```

Blood checks that `validate_utf8` borrows `bytes` for reading and that callers handle or propagate `std.Malformed`. The error has an [`at` field](https://github.com/anomalyco/blood/blob/v0.0.19/std/num.blood#L114-L120) for the byte offset. For `[0x41, 0x42, 0xFF]`, the first two bytes spell `AB` and the third is invalid, so `at` should be `2`.

## Why Oath?

A validator that reports `at: 0` for every error passes those same compiler checks.

Blood's [fast implementation](https://github.com/anomalyco/blood/blob/v0.0.19/std/bytes.blood#L1996-L2100) uses SIMD and lookup tables. Its tests compare it with a [short loop](https://github.com/anomalyco/blood/blob/v0.0.19/std/bytes_tests.blood#L608-L622) that checks one UTF-8 sequence at a time.

[One test](https://github.com/anomalyco/blood/blob/v0.0.19/std/bytes_tests.blood#L1212-L1228) tries all 65,536 combinations of the two bytes at offsets 19 and 20 in a 72-byte buffer. There are 2<sup>576</sup> possible buffers of that length alone.

We want you to be able to **review the simple version and ship the fast one**. The loop could serve as the specification for every optimization an agent tries. A [future verifier](#roadmap) could check that the optimized code accepts exactly the same inputs as the loop, reports the same error offsets, and never reads out of bounds.

If the fast path and the loop disagree on even one input, a [sound checker](DESIGN.md#trust-boundaries) can't accept the equivalence proof. Nobody has to think of that test case first. Proving that the loop itself implements UTF-8 correctly is a separate step.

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

This works on the first step of every search because `lo` starts at zero. Ask [Blood Oath](#get-started) to check **every range**:

```sh
blood-oath prove examples example.naive
```

```text
REFUTED  example.naive
  ...
  input       lo = 128, hi = 192
  trap        integer_overflow
  at          examples/midpoint.blood:16:5 in example.naive: (lo + hi)
```

### Fix the arithmetic

The midpoint is `160`, but the sum reaches `320` before we divide. The trick is to **make every range start at zero**.

```text
index         128             160             192
               |---------------|---------------|
offset         0               32              64
```

Halve the distance, then add `lo` back: `128 + (192 - 128) / 2 = 160`.

### Strengthen the contract

Simply returning `lo` would [pass verification too](oath/replay_tests.blood#L73-L78). We promised *an index*. We never promised *the middle*.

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
blood-oath prove examples example.midpoint --out build/midpoint.oath
blood-oath replay examples example.midpoint build/midpoint.oath
```

```text
PROVED  example.midpoint
  ...
  proof       5508 steps checked; 32640 of 65536 inputs admitted
```

### Which inputs does the proof cover?

**All 32,640 pairs where `lo < hi`.** We [ran them all](#testing-the-verifier) to double-check. The original function overflowed on 16,256 of them.

[Require a single-element range](examples/midpoint.blood#L19-L28) and `lo` really is the midpoint. That proof covers just 255 pairs.

## Get started

You'll need [Blood 0.0.19](https://github.com/anomalyco/blood/tree/v0.0.19#get-started) on `PATH`, Git, tar, curl and Blood's native build tools. We've tested the build on Linux x86-64 with Clang and LLD 21.

<details>
<summary>Install Blood locally</summary>

```sh
mkdir -p build
curl -fsSLo build/install-blood.sh \
  https://raw.githubusercontent.com/anomalyco/blood/v0.0.19/tools/install/install.sh
sh build/install-blood.sh --version 0.0.19 --root "$PWD/build/toolchain"
export PATH="$PWD/build/toolchain/bin:$PATH"
```

</details>

From the repository root:

```sh
blood run integration/build.blood -- --release
export PATH="$PWD/build/bin:$PATH"
blood-oath prove examples
```

The last command proves both functions marked `@oath` in the [example package](examples/midpoint.blood): `example.midpoint` and `example.singleton`. Follow the [worked example](#a-worked-example) to reproduce an overflow and replay the proof of the corrected function.

The [build](integration/build.blood) verifies the upstream source archive, applies a [small compiler patch](integration/blood-0.0.19.patch) and builds `blood-oath` alongside its own standard library. Your installed `blood` stays unchanged.

For a development build, run `blood run integration/build.blood`. For an offline build, put the [pinned source archive](https://codeload.github.com/anomalyco/blood/tar.gz/refs/tags/v0.0.19) at `build/blood-0.0.19.tar.gz` first. The build reuses the extracted packages only if they still match the patched sources.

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

The first command caches proofs for both marked functions. The second checks the cached midpoint proof with no search budget. An unrelated edit can leave the proof reusable. Changes to a linked function or its contract invalidate it. Every cache hit goes through replay.

The path can be a standalone file, package or workspace. With no arguments, `prove` looks in the current directory. `--json` returns an array for marked targets and one object for a named function. `--budget` limits decision diagram forks and proof steps during search, up to 200,000 each. See `blood-oath prove --help` for the full syntax.

### Replay a proof offline

Run `blood run integration/build.blood -- --dist` to package the verifier, standard library, mathematical sources, standalone specifications and evidence, plus the midpoint example and report. The build extracts the archive and replays every packaged proof before saving the archive and checksum in `build/`. From the extracted `blood-oath/` directory, run:

```sh
bin/blood-oath replay examples example.midpoint midpoint.oath --json
sha256sum -c proofs/SHA256SUMS
bin/blood-oath proof replay math/index.proof proofs/index.ocp
bin/blood-oath proof replay proofs/index.ocs proofs/index.ocp --json
```

The [offline guide](docs/OFFLINE.md) explains what to review. Standalone mathematical replay needs only the executable and the chosen `.ocs` and `.ocp` files.

## What a proof guarantees

If the [trusted base](DESIGN.md#trust-boundaries) is correct, you can rely on a proved contract **without reading the proof or trusting its author**. You still need to review the contract and the definitions it uses.

### Mathematical proofs

The `proof` commands check pure terms against dependent types. Replay starts with the [fixed signature](kernel/core/signature.blood), checks every definition and theorem in order, and accepts no user axioms. The kernel checks the proof even if the certificate has the right checksum.

The consumer chooses the claims. When relying on `.proof` source, you also rely on the frontend to translate the intended statements and definitions correctly. An independently supplied `.ocs` bypasses that translation during replay. Both paths rely on the [kernel](kernel/RULES.md#closed-dependent-terms) and the correct execution of the checker itself.

### Blood contracts

For `prove` and `replay`, Blood Oath checks **total correctness** at the level of Blood's intermediate representation (BIR). For every permitted input, the function must terminate without trapping, meet the preconditions of every function it calls, and satisfy all its postconditions.

A false entry precondition excludes an input. A trap while evaluating that precondition is a violation. A proof also needs a concrete input that returns normally. Contradictory preconditions give `UNKNOWN` with a vacuity diagnostic.

| Verdict | Exit | Meaning |
| --- | ---: | --- |
| **Proved** | `0` | The kernel accepted the proof and Blood confirmed the normal return. |
| **Refuted** | `1` | Blood reproduced a violation at the reported location. |
| **Unknown** | `2` | The verifier could establish neither result. The report explains why. |

A batch reports every selected function and exits with the highest code. Invalid usage also exits with `2`. Only `0` passes a required check.

### Scope and trust

The finite verifier supports pure, loop-free, nonrecursive functions over `()`, `bool`, `u8` and `u16`, with up to 32 input bits. Blood's reporting ABI admits `bool`, `u8` and `u16` entry arguments; `()` can be a result or a helper argument. The [model](oath/model.blood) handles branches, direct calls, comparisons, addition, subtraction, division, remainder and unsigned widening. Unsupported operations such as multiplication, [exhausted budgets](kernel/RULES.md#blood-evidence-files) and rejected evidence yield `UNKNOWN`. Ordinary Blood code outside the selected functions and their callees can use the rest of the language.

The verifier links the selected function and its callees, then symbolically executes the BIR to build a Boolean circuit. The [prover](prover/search.blood) uses decision diagrams to find a proof or a counterexample. [Replay](oath/replay.blood) rebuilds the circuit, checks the [evidence](kernel/RULES.md#blood-evidence-files) and runs concrete witnesses in Blood's evaluator.

**The guarantee stops at BIR.** The trusted base includes Blood's translation of source and contracts, the symbolic model and its path coverage, the [kernel](kernel/check.blood) and the evaluator. Proof search is outside that boundary. This alpha accepts no user axioms. Native code generation and the runtime remain outside the proof.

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
3. **Proposed alpha.3.** Reuse checked imports within a verification session and test a first [refinement from linked BIR to mathematics](docs/BRIDGE.md) on the scalar midpoint example.
4. **Verified standard library.** Extend verification to loops, slices, and mutable data. Prove that Blood's [optimized UTF-8 validator](#why-oath) agrees with its scalar reference on every input.
5. **Ownership and effects.** Develop [specifications for services and linear resources](DESIGN.md#computation-ownership-and-effects) so programs can prove guarantees about allocation, filesystem access, and cleanup.
6. **Verified compilation.** Carry proofs from Blood source through optimization and code generation to [executable machine code](DESIGN.md#from-source-to-machine-code). Ultimately, verify Blood's own compiler.

We want verification to stay fast and incremental for [agents](DESIGN.md#agent-first-verification), and optimized executables to remain competitive with ordinary Blood builds.

## Testing the verifier

After building from source, run these commands from the repository root:

```sh
blood test kernel proof prover --engine vm --timeout 120
blood test kernel proof proofcli prover oath integration --engine native --timeout 240
blood lint kernel proof proofcli prover oath integration --all-errors
blood run integration/bench.blood
```

The [CI workflow](.github/workflows/verify.yml) runs these checks on a release build, verifies the packaged [proof digests](integration/proofs.sha256), and saves seven benchmark samples per workload. The [benchmark runner](integration/bench.blood) enforces limits on fuel, live terms, module nodes and encoded bytes. See the [release measurements](docs/BENCHMARKS.md) for phase timings, memory use and certificate sizes.

The [exhaustive tests](oath/exhaustive_tests.blood) compare the circuit with Blood's evaluator on all 65,536 inputs to each of nine midpoint variants: **589,824 executions**, including excluded inputs. One variant fails only on `(254, 255)`. A separate test checks byte arithmetic and its fault conditions for every operand pair. Enumeration runs only in the tests.

The [integration suite](integration/cli_tests.blood) checks proof replay in separate processes, runtime traps in development and release builds, and compatibility with Blood's unmodified `blood_core` package.

## Contributing

[Open an issue](https://github.com/komplexkonjugat/blood-oath/issues/new) to discuss a [design question](DESIGN.md#open-research-questions) or suggest an example. Include a small Blood function, what it should do, and a version that gets it wrong. If both versions satisfy the contract, tell us what's missing.

## Project affiliation

Blood Oath is unaffiliated with Anomaly.

## License

[MIT License](LICENSE)
