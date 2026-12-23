<div align="center">

# Blood Oath

**Every promise has a proof… written in Blood.**

[Worked example](#a-worked-example) · [Try it with Blood](#try-it-with-blood) · [Design](DESIGN.md) · [Roadmap](#roadmap)

</div>

Blood Oath is an experimental, agent-first extension of [Blood](https://github.com/anomalyco/blood) for proving that functions meet their existing contracts on **every permitted input**. Our long-term goals include [full dependent type theory](DESIGN.md#dependent-core) and [verified compilation](DESIGN.md#from-source-to-machine-code).

> [!NOTE]
> **Blood Oath is still in the design stage.** There's no extension to install yet.
> `@oath` and `blood-oath prove` are proposals. You can run the contract tests with Blood 0.0.19.

Blood already gives us executable contracts, ownership, and typed effects. Blood Oath builds on those foundations, with the goal of making correctness proofs as natural to write, check, and reuse as Blood programs themselves.

We plan to write the extension in Blood and build it into the existing compiler and tools. Our goal is a **strict superset**: every valid Blood program should work unchanged, so you can keep using your packages and the standard library.

- **Machine-checked proofs.** An agent could write a function, its contract, and its proof. Anyone could [replay the check independently](DESIGN.md#reproducible-evidence) with a small, deterministic kernel written in Blood.
- **Fast feedback for agents.** Incremental checks would reuse proofs unaffected by an edit. The compiler would point agents to the source of each [machine-readable proof obligation](DESIGN.md#agent-first-verification) and give them counterexamples they can replay.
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

We want you to be able to **review the simple version and ship the fast one**. The loop could serve as the specification for every optimization an agent tries. For each version, Blood Oath would [check a proof](DESIGN.md#reproducible-evidence) that the optimized code accepts exactly the same inputs as the loop, reports the same error offsets, and never reads out of bounds.

If the fast path and the loop disagree on even one input, a [sound checker](DESIGN.md#trust-boundaries) can't accept the equivalence proof. Nobody has to think of that test case first. Proving that the loop itself implements UTF-8 correctly is a separate step.

## A worked example

How can we check the verifier's answers? We can't try every possible input to the UTF-8 validator. For a binary search midpoint with `u8` endpoints, we can [test all 32,640 pairs](DESIGN.md#midpoint-verification) where `lo < hi`.

### A midpoint for binary search

Our reference calculation is the average of `lo` and `hi`, rounded down. Let's start with a weaker guarantee: the pivot must fall inside `[lo, hi)` so that discarding it shrinks the search range.

In this [Blood contract](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/language.md#functions-failures-closures), `requires` says the caller must pass a nonempty range. `ensures` says `midpoint` must return an index inside it. Blood checks the contract at runtime, one call at a time. `@oath` would ask for a proof that it holds for **every permitted input**.

```blood
@oath
fn midpoint(lo: u8, hi: u8) -> u8
    requires lo < hi
    ensures { result => lo <= result && result < hi }
{
    (lo + hi) / 2
}
```

### Fix the arithmetic

The midpoint of `[200, 250)` is `225`. The [addition overflows](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/perf.md#budgets-and-overflow) before the division runs because `450` doesn't fit in a `u8`.

```text
$ blood-oath prove midpoint

REFUTED  midpoint
  compiler    Blood 0.0.19
  model       BIR, checked u8 arithmetic
  input       lo = 200, hi = 250
  requires    200 < 250 holds
  overflow    lo + hi = 450 exceeds the u8 maximum of 255
```

Change the body to add half the distance between the endpoints to `lo`:

```blood
lo + (hi - lo) / 2
```

Since `lo < hi`, the subtraction is safe. The result stays below `hi`, so the addition is safe too. For the same input, you get `225`.

```text
$ blood-oath prove midpoint

PROVED   midpoint
  compiler    Blood 0.0.19
  model       BIR, checked u8 arithmetic
  requires    lo < hi
  axioms      none
  execution   terminates without traps
  ensures     lo <= result && result < hi
  evidence    proof accepted by the independent checker
```

### Strengthen the contract

Try returning just `lo`. You'd still get `PROVED`. The contract lets `midpoint(200, 250)` return `200`, which could leave 49 of the 50 candidates to search.

Now [add a second postcondition](https://github.com/anomalyco/blood/blob/v0.0.19/compiler/syntax/parse/signature.blood#L3-L15) that compares the result with our reference calculation:

```blood
ensures { result =>
    result.to_u16() == (lo.to_u16() + hi.to_u16()) / 2
}
```

The sum fits in a `u16`, so the contract can compute the average directly. That way you don't have to repeat the `u8` arithmetic you're checking. For `[200, 250)`, only `225` passes.

### Try it with Blood

On a [supported Linux or macOS system](https://github.com/anomalyco/blood/tree/v0.0.19#get-started), run these commands in an empty directory to install Blood 0.0.19 locally and create a project:

```sh
curl -fsSLo install-blood.sh \
  https://raw.githubusercontent.com/anomalyco/blood/v0.0.19/tools/install/install.sh
sh install-blood.sh --version 0.0.19 --root "$PWD/toolchain"
export PATH="$PWD/toolchain/bin:$PATH"
blood new oath_demo
cd oath_demo
```

Paste the [first `midpoint` function](#a-midpoint-for-binary-search) at the end of `main.blood`. Leave out `@oath` and add this test:

```blood
test "midpoint contract" {
    let _ = midpoint(200u8, 250u8)
}
```

Run `blood test --engine vm` after each edit. The test ignores the return value. [Blood's runtime checks](https://github.com/anomalyco/blood/blob/v0.0.19/docs/guide/traps.md#runtime-traps) decide whether it passes.

1. The original body triggers `integer_overflow`.
2. Replace the body with `lo + (hi - lo) / 2`. The test passes.
3. Replace the body with `lo`. The test still passes.
4. Keep `lo` and add the [second `ensures` clause](#strengthen-the-contract) below the first. The test triggers `ensures_violation`.
5. Restore `lo + (hi - lo) / 2` and keep both postconditions. The test passes.

This test exercises one pair of inputs. A proof would cover every pair satisfying `lo < hi`.

### Which inputs does the proof cover?

Keep both postconditions and return `lo`. For `(0, 2)` the exact midpoint is `1`, so the function fails its contract. Now change only the precondition:

```blood
requires lo < hi && hi - lo == 1
```

Only 255 of the original 32,640 pairs pass the new check. For each of them, `lo` is the exact midpoint. That leaves out exactly the 32,385 pairs where returning `lo` was wrong.

The [checker](DESIGN.md#proofs-and-specifications) should accept a valid proof of this narrower contract. Now `midpoint(200, 250)` triggers `requires_violation`. A caller that always makes this call can't prove `250 - 200 == 1`.

## What a proof guarantees

If the [trusted base](DESIGN.md#trust-boundaries) is correct, you should be able to rely on a proved contract **without reading the proof or trusting its author**. You still need to read the contract, the specifications and definitions it uses, and the assumptions the build reports.

The [first experiment](DESIGN.md#checking-blood-contracts) covers pure functions on fixed-width integers and booleans, with no loops or recursion. The preconditions must be safe to evaluate and allow at least one input.

We want to prove **total correctness**. For every permitted input, the function must finish without trapping, meet the preconditions of every function it calls, and satisfy all its postconditions.

| Verdict | Meaning |
| --- | --- |
| **Proved** | An independent checker accepted the proof under the listed assumptions. |
| **Refuted** | A replayable counterexample demonstrates a violation. |
| **Unknown** | The verifier has neither an accepted proof nor a counterexample. The report explains why. |

You could start with one `@oath` or require proofs by default. Only **Proved** would pass a required check. A program that fails the check can still be valid Blood.

The first proofs would cover Blood's intermediate representation (BIR). They would rely on correct translation from source and stop before native code generation.

For a [verified executable](DESIGN.md#verified-executables), the long-term goal is to rule out undefined behavior, including memory errors, for every input and task schedule. Under the stated assumptions about the target system, the executable would have to meet `main`'s contract, including any promises about traps and termination.

## Types that depend on values

Blood has `Vec<T>`. With dependent types, you could also have a `Vector<T, n>` with exactly `n` elements. Here's what `append` might look like:

```blood
fn append<T, n: Nat, m: Nat>(
    move left: Vector<T, n>,
    move right: Vector<T, m>
) -> Vector<T, n + m>
```

`n` and `m` are natural numbers. Append vectors of lengths `2` and `3` and the result has type `Vector<T, 5>`. You'd need a separate proof that `append` keeps the elements in order.

## Roadmap

1. **End-to-end proof checking.** Build a dependent core and proof kernel in Blood, integrate them with Blood's compiler, and verify the [midpoint example](DESIGN.md#midpoint-verification) against exhaustive execution.
2. **Dependent types.** Introduce types indexed by values, inductive families, and reusable proofs. Make the [`Vector<T, n>` example](#types-that-depend-on-values) a working Blood Oath program.
3. **Verified standard library.** Extend verification to loops, slices, and mutable data. Prove that Blood's [optimized UTF-8 validator](#why-oath) agrees with its scalar reference on every input.
4. **Ownership and effects.** Develop [specifications for services and linear resources](DESIGN.md#computation-ownership-and-effects) so programs can prove guarantees about allocation, filesystem access, and cleanup.
5. **Verified compilation.** Carry proofs from Blood source through optimization and code generation to [executable machine code](DESIGN.md#from-source-to-machine-code). Ultimately, verify Blood's own compiler.

Throughout, we want existing Blood programs to work unchanged, verification to remain fast and incremental, and optimized executables to stay competitive with ordinary Blood builds.

## Contributing

[Open an issue](https://github.com/komplexkonjugat/blood-oath/issues/new) to discuss a [design question](DESIGN.md#open-research-questions) or suggest an example. Include a small Blood function, what it should do, and a version that gets it wrong. If both versions satisfy the contract, tell us what's missing.

## Project affiliation

Blood Oath is unaffiliated with Anomaly.

## License

[MIT License](LICENSE)
