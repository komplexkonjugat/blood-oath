<div align="center">

# Blood Oath

**Every promise has a proof… written in Blood.**

[Worked example](#a-worked-example) · [Get started](#get-started) · [Proof guarantees](#what-a-proof-guarantees) · [Design](DESIGN.md) · [Roadmap](#roadmap)

</div>

Blood Oath is an experimental, agent-first extension of [Blood](https://github.com/anomalyco/blood) for proving that functions meet their existing contracts on **every permitted input**. Our long-term goals include [full dependent type theory](DESIGN.md#dependent-core) and [verified compilation](DESIGN.md#from-source-to-machine-code).

> [!NOTE]
> **The first alpha** supports a [small subset of Blood](#scope-and-trust).
> [Build it from source](#get-started) to find an overflow, prove the fix, and replay both results in the [worked example](#a-worked-example).

Blood already gives us executable contracts, ownership, and typed effects. Blood Oath builds on those foundations, with the goal of making correctness proofs as natural to write, check, and reuse as Blood programs themselves.

We've written the extension in Blood and integrated it with Blood's compiler and tools. Our goal is a **strict superset**: every valid Blood program should work unchanged, so you can keep using your packages and the standard library.

- **Machine-checked proofs.** An agent can write a function and its contract, then ask Blood Oath to find a proof. Anyone can [replay the check independently](DESIGN.md#reproducible-evidence) with a small, deterministic [proof kernel](kernel/RULES.md) written in Blood.
- **Fast feedback for agents.** The verifier can [reuse proofs](#select-functions-and-reuse-proofs) after unrelated edits and report counterexamples with source locations in JSON. We want the compiler to point agents to the source of each [machine-readable proof obligation](DESIGN.md#agent-first-verification).
- **Dependent types.** If you [append two vectors](#types-that-depend-on-values) of lengths `n` and `m`, the compiler would know the result has length `n + m`.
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

How can we check the verifier's answers? We can't try every possible input to the UTF-8 validator. For a binary search midpoint with `u8` endpoints, we can [run all 65,536 pairs through Blood's evaluator](#testing-the-verifier) and compare each result with the verifier's model.

To follow along, [build Blood Oath](#get-started) and start in the repository root. The [example package](examples/midpoint.blood) includes both the failing and corrected functions.

### A midpoint for binary search

Our reference calculation is the average of `lo` and `hi`, rounded down. Let's start with a weaker guarantee: the pivot must fall inside `[lo, hi)` so that discarding it shrinks the search range.

In this [Blood contract](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/language.md#functions-failures-closures), `requires` says the caller must pass a nonempty range. `ensures` says the function must return an index inside it. Blood checks the contract at runtime, one call at a time. Blood Oath asks whether it holds for **every permitted input**.

```blood
fn naive(lo: u8, hi: u8) -> u8
    requires lo < hi
    ensures { result => lo <= result && result < hi }
{
    (lo + hi) / 2
}
```

### Fix the arithmetic

The midpoint of `[200, 250)` is `225`. The [addition overflows](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/perf.md#budgets-and-overflow) before the division runs because `450` doesn't fit in a `u8`. Ask Blood Oath to find a failing input on its own:

```sh
blood-oath prove examples example.naive --out build/naive.oath
blood-oath replay examples example.naive build/naive.oath
```

Both commands exit with status `1` and report the same counterexample. Here's the relevant part:

```text
REFUTED  example.naive
  ...
  input       lo = 128, hi = 192
  trap        integer_overflow
  at          examples/midpoint.blood:16:5 in example.naive: (lo + hi)
```

Blood Oath found a different pair: `128 < 192` satisfies the precondition, but `128 + 192 = 320` still overflows. We can avoid the overflow by adding half the distance between the endpoints to `lo`:

```blood
lo + (hi - lo) / 2
```

Since `lo < hi`, the subtraction is safe. Adding half the distance keeps the result below `hi`, so the addition is safe too. For `[200, 250)`, you get `225`.

### Strengthen the contract

Blood Oath can prove the range contract for the corrected implementation. But what if the function just returned `lo`? You'd still get `PROVED`. The contract lets the function return `200` for `[200, 250)`, which could leave 49 of the 50 candidates to search.

Now [add a second postcondition](https://github.com/anomalyco/blood/blob/v0.0.19/compiler/syntax/parse/signature.blood#L3-L15) that compares the result with our reference calculation. The sum fits in a `u16`, so the contract can compute the average directly while the implementation uses only `u8`. For `[200, 250)`, only `225` passes.

Here's the complete [`example.midpoint`](examples/midpoint.blood#L3-L10). `@oath` selects it for `blood-oath prove examples` and preserves Blood's runtime checks.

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

Ask Blood Oath to prove both postconditions, then replay the saved proof in a separate process:

```sh
blood-oath prove examples example.midpoint --out build/midpoint.oath
blood-oath replay examples example.midpoint build/midpoint.oath
```

Both commands exit with status `0` and report:

```text
PROVED  example.midpoint
  ...
  proof       5508 steps checked; 32640 of 65536 inputs admitted
```

The proof covers all **32,640** pairs where `lo < hi`. For each one, the function returns the exact midpoint, rounded down. `prove` checks the proof before saving it. `replay` recompiles the example and checks all 5,508 steps again without an agent or proof search.

### Try it with Blood

To see the runtime checks with stock Blood, create a project in an empty directory:

```sh
blood new oath_demo
cd oath_demo
```

Paste the [`naive` function](#a-midpoint-for-binary-search) at the end of `main.blood` and add this test:

```blood
test "midpoint contract" {
    let _ = naive(200u8, 250u8)
}
```

Run `blood test --engine vm` after each edit. The test ignores the return value. [Blood's runtime checks](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/traps.md#runtime-traps) decide whether it passes.

1. The original body triggers `integer_overflow`.
2. Replace the body with `lo + (hi - lo) / 2`. The test passes.
3. Replace the body with `lo`. The test still passes.
4. Keep `lo` and add the [second `ensures` clause](#strengthen-the-contract) below the first. The test triggers `ensures_violation`.
5. Restore `lo + (hi - lo) / 2` and keep both postconditions. The test passes.

This test exercises one pair of inputs. To check the same edits for **every** pair satisfying `lo < hi`, run `blood-oath prove . oath_demo.naive` from `oath_demo` after each edit. In step 3 you get `PROVED`. In step 4, changing only the contract gives you `REFUTED`.

### Which inputs does the proof cover?

Keep both postconditions and return `lo`. For `(0, 2)` the exact midpoint is `1`, so the function fails its contract. Now change only the precondition:

```blood
requires lo < hi && hi - lo == 1
```

Only 255 of the original 32,640 pairs pass the new check. For each of them, `lo` is the exact midpoint. That leaves out exactly the 32,385 pairs where returning `lo` was wrong.

Back in the repository, compare the [narrower function and its caller](examples/midpoint.blood#L19-L28):

```sh
blood-oath prove examples example.singleton
blood-oath prove examples example.caller
```

`singleton` is proved for 255 inputs. `caller` is refuted. Its call to `singleton(200u8, 250u8)` violates `lo < hi && hi - lo == 1`. The report points to both the call and the failed clause. The proof for `singleton` cannot establish the original contract.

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

### Select functions and reuse proofs

`blood-oath` accepts Blood's ordinary `check`, `build`, `run` and `test` commands. You can ask `prove` to check every marked function or name a function directly, including one with no marker.

```sh
blood-oath prove examples --cache build/proofs --json
blood-oath prove examples example.midpoint --cache build/proofs --budget 0 --json
```

The first command caches proofs for both marked functions. The second checks the cached midpoint proof with no search budget. An unrelated edit can leave the proof reusable. Changes to a linked function or its contract invalidate it. Every cache hit goes through replay.

The path can be a standalone file, package or workspace. With no arguments, `prove` looks in the current directory. `--json` returns an array for marked targets and one object for a named function. `--budget` limits decision diagram forks and proof steps during search, up to 200,000 each. See `blood-oath prove --help` for the full syntax.

### Replay a proof offline

Run `blood run integration/build.blood -- --dist` to package the verifier, standard library, example source, proof and report. The build replays the proof from a fresh extraction before saving the archive and checksum in `build/`. From the extracted `blood-oath/` directory, run:

```sh
bin/blood-oath replay examples example.midpoint midpoint.oath --json
```

## What a proof guarantees

If the [trusted base](DESIGN.md#trust-boundaries) is correct, you can rely on a proved contract **without reading the proof or trusting its author**. You still need to review the contract and the definitions it uses.

Blood Oath checks **total correctness** at the level of Blood's intermediate representation (BIR). For every permitted input, the function must terminate without trapping, meet the preconditions of every function it calls, and satisfy all its postconditions.

A false entry precondition excludes an input. A trap while evaluating that precondition is a violation. A proof also needs a concrete input that returns normally. Contradictory preconditions give `UNKNOWN` with a vacuity diagnostic.

| Verdict | Exit | Meaning |
| --- | ---: | --- |
| **Proved** | `0` | The kernel accepted the proof and Blood confirmed the normal return. |
| **Refuted** | `1` | Blood reproduced a violation at the reported location. |
| **Unknown** | `2` | The verifier could establish neither result. The report explains why. |

A batch reports every selected function and exits with the highest code. Invalid usage also exits with `2`. Only `0` passes a required check.

### Scope and trust

This alpha supports pure, loop-free, nonrecursive functions over `()`, `bool`, `u8` and `u16`, with up to 32 input bits. The [model](oath/model.blood) handles branches, direct calls, comparisons, addition, subtraction, division, remainder and unsigned widening. Unsupported operations such as multiplication, exhausted budgets and rejected evidence yield `UNKNOWN`. Ordinary Blood code outside the selected functions and their callees can use the rest of the language.

The verifier links the selected function and its callees, then symbolically executes the BIR to build a Boolean circuit. The [prover](prover/search.blood) uses decision diagrams to find a proof or a counterexample. [Replay](oath/replay.blood) rebuilds the circuit, checks the [evidence](kernel/RULES.md#blood-evidence-files) and runs concrete witnesses in Blood's evaluator.

**The guarantee stops at BIR.** The trusted base includes Blood's translation of source and contracts, the symbolic model and its path coverage, the [kernel](kernel/check.blood) and the evaluator. Proof search is outside that boundary. This alpha accepts no user axioms. Native code generation and the runtime remain outside the proof.

## Types that depend on values

Blood has `Vec<T>`. With dependent types, you could also have a `Vector<T, n>` with exactly `n` elements. Here's the proposed source syntax:

```blood
fn append<T, n: Nat, m: Nat>(
    move left: Vector<T, n>,
    move right: Vector<T, m>
) -> Vector<T, n + m>
```

Appending vectors of lengths `2` and `3` would give you a `Vector<T, 5>`. The same type would also allow the five elements in reverse order.

The [dependent core](kernel/RULES.md#closed-dependent-terms) is a separate experiment in the same kernel. It checks that [`append`](prover/append.blood) returns a vector of length `n + m` for arbitrary natural numbers `n` and `m`, and rejects a claim of `n + m + 1`. A [separate test](prover/append_tests.blood) checks that `[1, 2] ++ [3, 4, 5]` gives `[1, 2, 3, 4, 5]`. A general proof of element order and compiler support for the syntax above remain future work.

## Roadmap

1. **End-to-end proof checking (first alpha).** Check proofs and counterexamples against linked Blood functions. Validate the [midpoint example](DESIGN.md#midpoint-verification) by exhaustive execution and check length-indexed `append` in a small dependent core.
2. **Dependent types.** Introduce types indexed by values, inductive families, and reusable proofs. Make the [`Vector<T, n>` example](#types-that-depend-on-values) a working Blood Oath program.
3. **Verified standard library.** Extend verification to loops, slices, and mutable data. Prove that Blood's [optimized UTF-8 validator](#why-oath) agrees with its scalar reference on every input.
4. **Ownership and effects.** Develop [specifications for services and linear resources](DESIGN.md#computation-ownership-and-effects) so programs can prove guarantees about allocation, filesystem access, and cleanup.
5. **Verified compilation.** Carry proofs from Blood source through optimization and code generation to [executable machine code](DESIGN.md#from-source-to-machine-code). Ultimately, verify Blood's own compiler.

We want verification to stay fast and incremental for [agents](DESIGN.md#agent-first-verification), and optimized executables to remain competitive with ordinary Blood builds.

## Testing the verifier

After building from source, run these commands from the repository root:

```sh
blood test kernel prover --engine vm --timeout 120
blood test kernel prover --engine native --timeout 120
blood test oath --engine native --timeout 240
blood test integration --engine native --timeout 120
blood lint kernel prover oath integration --all-errors
```

The [exhaustive tests](oath/exhaustive_tests.blood) compare the circuit with Blood's evaluator on all 65,536 inputs to each of nine midpoint variants: **589,824 executions**, including excluded inputs. One variant fails only on `(254, 255)`. A separate test checks byte arithmetic and its fault conditions for every operand pair. Enumeration runs only in the tests.

The [integration suite](integration/cli_tests.blood) checks proof replay in separate processes, runtime traps in development and release builds, and compatibility with Blood's unmodified `blood_core` package.

## Contributing

[Open an issue](https://github.com/komplexkonjugat/blood-oath/issues/new) to discuss a [design question](DESIGN.md#open-research-questions) or suggest an example. Include a small Blood function, what it should do, and a version that gets it wrong. If both versions satisfy the contract, tell us what's missing.

## Project affiliation

Blood Oath is unaffiliated with Anomaly.

## License

[MIT License](LICENSE)
