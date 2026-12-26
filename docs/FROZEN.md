# Checking a function against a pinned Oath

Suppose you want twice the input for every integer from 0 through
1,000,000. A candidate function can return `x + 1` without trapping on
any of those inputs. An overflow check alone would miss the error.
An **Oath** is a promise kept outside the implementation. The consumer
chooses the mathematical function and its domain independently of the
Blood source and the proof author. Pin the Oath hash once and require it
on every rewrite.

This guide covers scalar inputs. A scalar entry may keep local mutable
bytes: see [prime counting](PRIMES.md) for a byte sieve and a packed sieve.
For read-only `[u32]` and `[u32;N]`
arguments see [Verifying read-only slices](SLICES.md). Its version 2
Oath manifest keeps a safety domain and a result bound separate from the
condition for exactness. For example, an unsorted input still has to
terminate and stay in bounds.

## Review the Oath

After [building](../README.md#get-started), run the examples below from
the repository root with `build/bin` on `PATH`. The example has three
inputs to review:

- The [Blood function](../examples/frozen/double.blood) is ordinary
  `demo.double(x: i64) -> i64`. No marker or runtime contract is required.
- The [specification](../examples/frozen/spec.proof) imports the pinned
  [machine library](../math/machine.proof). `D(x) = le(x,1000000)` and
  `S(x) = 2*x` are transparent definitions over mathematical naturals.
  The signed interpretation represents exactly `0..2^63-1`.
- The [Oath manifest](../examples/frozen/double.oath) selects the functions,
  word types and an admission witness: one permitted input on which the
  verifier must establish a normal return.

```json
{
  "version": 1,
  "mode": "frozen",
  "model": "oath-bir-v4",
  "target": "demo.double",
  "inputs": ["i64"],
  "result": "i64",
  "spec": "spec.proof",
  "domain": "D",
  "function": "S",
  "witness": [5]
}
```

The Oath manifest is strict UTF-8 JSON, at most 16 KiB, with exactly these
fields. The specification is a sibling `name.proof`; `domain` and
`function` name definitions in that module. Each takes one `Nat` per
argument, in order, and returns `Bool` and `Nat` respectively. The
interface accepts one or more `u8`, `u16`, `u32`, `u64` or nonnegative
`i64` inputs totaling at most 64 bits, and one result of those word
types. The admission witness supplies one representable natural per input.

```sh
blood-oath claim examples/frozen/double.oath --json
```

This checks the definitions and prints a **candidate Oath hash**.
Approve it only after reviewing the definitions, domain, interface and
interpretation. Keep the approved Oath hash in a policy the producer cannot
edit. Automatically using the output of `claim` on each submission would
also approve changes such as `x ≤ 999999`.

## Prove and Replay

Use `--frozen` for the Oath manifest and `--expect-claim` for the reviewed
Oath hash. The following commands use Bash.

```bash
src=examples/frozen/double.blood
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
policy=(--frozen examples/frozen/double.oath --expect-claim "$approved")
blood-oath prove "$src" demo.double "${policy[@]}" --dump-obligations
blood-oath prove "$src" demo.double "${policy[@]}" \
  --proof examples/frozen/double.proof --budget 0 \
  --out build/double.ogp --emit-bir --cache build/cache --json
blood-oath replay "$src" demo.double build/double.ogp "${policy[@]}" --dump
blood-oath prove "$src" demo.double "${policy[@]}" --cache build/cache --budget 0
```

`--dump-obligations` gives a template with holes. For this function the
consumer requires two obligations, shown here with shorter names:

```text
entry(x : Nat) :
  OnDomain(D(x), fn(r : Nat) => r == S(x),
    guard(I64NatBool(x), guard(I64NatBool(x+x), returned(x+x))))
live :
  Admitted(D(5), guard(I64NatBool(5), guard(I64NatBool(5+5), returned(5+5))))
```

`OnDomain(d,P,t)` means `Holds(d) → (Holds(normal(t)) ∧ P(value(t)))`.
It quantifies over **all** natural inputs with representability guarded
inside the run. A domain that includes an unrepresentable input cannot
silently shrink to the machine range. On the approved domain the actual
linked computation must return normally and equal `S`. This includes
every intermediate [arithmetic guard](BRIDGE.md#control-flow-and-arithmetic)
on the executed path. Outside `D` the Oath imposes no conditions. A failed
entry requirement is a trap under an Oath. The [ordinary contract mode](BRIDGE.md#domain-safety-and-result)
continues to require exact admission and exclusion.

`Admitted` requires both `D` and normal return at the admission witness. The verifier
also runs Blood's evaluator at that input and compares the returned value
to its own model. Counts for a pinned domain are reported as `unavailable`.

### Writing an attachment

Start the specification with `import machine` and the attachment with
`import spec`. The verifier supplies both names. For a [loop](#prove-a-loop),
also import `loops` immediately after `spec`. For
[recursion](#prove-a-recursive-function), import `spec`, `loops` and
`recursion` in that order. The attachment can then
import ordinary sibling modules. The example uses
[bounds.proof](../examples/frozen/bounds.proof) for the intermediate
bounds and the equality `x+x == 2*x`. In the
[attachment](../examples/frozen/double.proof), `goal.entry(5,h)` reuses
the universal result to discharge the normal-return part of `live`.
Using a lemma such as `within(x,h)` keeps conversion symbolic even at a
large admission point.

For explicit theorems, keep the names, order and signatures as printed.
Bound variables can be renamed. Alternatively use
[short attachments](PROOFS.md#short-attachments) in the final module.
For `double`, keep both imports, start with `attach entry := fn(x,h) =>`
and reuse the `rw` expression. Write `attach live :=` before the `let h`
expression. Qualify names like `machine.add`,
`spec.S` and `goal.entry` to resolve collisions. Private lemmas must
type-check, including their proofs and transitive imports. Put these
lemmas in imported modules. Only `entry` and `live` belong in the root.
The [source and graph limits](PROOFS.md#modular-imports) still apply.

`--proof` bypasses cache reads. Proving an Oath does no proof search.
Keep the two output files, `.ogs` and `.ogp`, together. Replay needs
the Blood source, compiler and matching store, Oath manifest, specification
sources and approved Oath hash. The producer's private sources can be
removed. Standalone Check (`blood-oath proof replay build/double.ogs build/double.ogp --dag`)
checks the supplied mathematics. Use `replay` to verify its connection
to the selected program.

`--emit-bir` also writes `build/double.bir`. The [independent scalar
check](../lean/README.md#scalar-bir-adequacy) uses the packaged example's
v31 envelope and relocated graph. It pins the two definition bodies,
proves their mathematical meanings and derives a normal return of `2*x`
for every `x ≤ 1000000`, including `10` at the admission witness. The
consumer still selects the intended Oath and approves its hash.

### Prove a bit test

Setting bit 1 must leave bit 0 unchanged. The [function](../lean/Checks/words/flag.blood)
computes `(n | 2) & 1` with unsigned words. The [Oath](../lean/Checks/words/odd.proof)
asks for 1 on odd inputs and 0 on even inputs, across all nonnegative
`i64` values. Place the [word library](../math/words.proof) beside the
private proof modules. Only the Oath manifest and its specification need
to stay beside the source for Replay.

```bash
w=lean/Checks/words
mkdir -p build/flag
cp math/words.proof "$w/flag.proof" "$w/flag_rule.proof" build/flag/
pin=cc44a48152cce702d7da3ddc7319bb6f4afea9ae60ab93fce8f6ae363eac6719
opts=(--frozen "$w/flag.oath" --expect-claim "$pin")
blood-oath prove "$w/flag.blood" demo.flag "${opts[@]}" --dump-obligations
blood-oath prove "$w/flag.blood" demo.flag "${opts[@]}" \
  --proof build/flag/flag.proof --budget 0 --out build/flag.ogp
blood-oath replay "$w/flag.blood" demo.flag build/flag.ogp "${opts[@]}"
```

The template spells out a width-dependent `NatElim` for each bitwise
operation. The [attachment](../lean/Checks/words/flag.proof) starts with
`rw(band_fold(64),bor_fold(64),flag_total)`. The first two equalities
replace those expressions with `bit_zip` at the same width. The
[proof](../lean/Checks/words/flag_rule.proof) can then reason about bit 0
without expanding 64 steps.

For a loop, keep the arguments inside `bit_zip` in the same form as in
the template. For example, the [packed sieve](../examples/primes/packed_bits.proof)
uses `a(quotient(t,16))` inside the fold. A helper that abbreviates the
index can force the checker to unfold the entire bit operation to compare
the two terms. For `x >> 1` on a positive word, `shr_decreases` supplies
the strict decrease needed by the [loop proof](#prove-a-loop).

## Prove a loop

The [second implementation](../examples/frozen/repeated.blood) starts
at zero and adds two `x` times. The [Oath manifest](../examples/frozen/repeated.oath)
selects `demo.repeated` and admission witness 3. It uses exactly the same
`D` and `S` as `demo.double`, so the approved Oath hash stays the same.

```bash
f=examples/frozen
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
loop=("$f/repeated.blood" demo.repeated)
loop_policy=(--frozen "$f/repeated.oath" --expect-claim "$approved")
blood-oath prove "${loop[@]}" "${loop_policy[@]}" --dump-obligations
blood-oath prove "${loop[@]}" "${loop_policy[@]}" --proof "$f/repeated.proof" \
  --budget 0 --out build/repeated.ogp --emit-bir
blood-oath replay "${loop[@]}" build/repeated.ogp "${loop_policy[@]}" --dump
```

The printed template starts with `import spec` and `import loops`.
These direct imports fix the slots of the specification and the pinned
loop definitions. Additional modules can follow. See the [attachment](../examples/frozen/repeated.proof)
and [private lemmas](../examples/frozen/induction.proof).

The consumer [recovers the state and step](BRIDGE.md#scalar-loops) from
the linked blocks. Write `run(x,k)` for the guarded execution with `k`
visits available at the header. `entry` requires that for every `x` with
`Holds(D(x))` there exists a `k` such that `run(x,k)` returns normally
with value `S(x)`. `live` requires `D(3)` and normal return at 3 for
some visit count. The proof uses `x+1` visits, including the final test.
The invariant, decreasing measure and choice of visit count occur only
in the derivation. No loop fields are added to the Oath manifest. For an
in-domain wrong result, the [pointwise refutation](#refute-a-wrong-result)
workflow works for loops too.

For the packaged example, [Lean](../lean/LoopSemantics.lean) reconstructs
the loop from `repeated.bir` and checks `repeated.ogs` and `repeated.ogp`.
It proves termination and the result `2*x` for every `x ≤ 1000000`,
including `3 → 6`. Lean checks all private lemmas in the graph. The
execution theorem requires no separate invariant or decreasing measure.

For [nested and sequential loops](BRIDGE.md#scalar-loops), one `k` must
suffice for each invocation. A nested loop starts with the original `k`;
on exit it can resume the enclosing loop with its remaining visits.
The [byte sieve](PRIMES.md#what-each-byte-means) carries the current array
through both transfers and into a separate counting pass. Its public
interface and Oath manifest are still scalar. The [packed sieve](PRIMES.md#what-each-bit-means)
counts during the outer loop and uses a separate bit for each odd number.

## Prove a recursive function

The [bisect](../examples/frozen/bisect.blood) implementation divides
`n` into `m = n/2` and `n-m`. For `n ≥ 2`, both parts are smaller than
`n`. Its helper adds the two recursive results and the entry doubles
the sum. The [split](../examples/frozen/split.blood) implementation
recursively computes `(m,2*m)`, uses the second component and `n%2`
to recover `n`, and calls another helper to double it. The entry
selects the second field. Both use the same Oath and admission witness `5`.

```bash
f=examples/frozen
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
for name in bisect split; do
  target=("$f/$name.blood" "demo.$name")
  recursive_policy=(--frozen "$f/$name.oath" --expect-claim "$approved")
  blood-oath prove "${target[@]}" "${recursive_policy[@]}" --dump-obligations
  blood-oath prove "${target[@]}" "${recursive_policy[@]}" --proof "$f/$name.proof" \
    --budget 0 --out "build/$name.ogp" --emit-bir
  blood-oath replay "${target[@]}" "build/$name.ogp" "${recursive_policy[@]}"
done
compare=(equiv "$f/bisect.blood" demo.bisect "$f/split.blood" demo.split
         --frozen "$f/bisect.oath" --right-frozen "$f/split.oath" --expect-claim "$approved")
blood-oath "${compare[@]}" --left-proof build/bisect.ogp --right-proof build/split.ogp \
  --budget 0 --out build/bisect-split.ogp
blood-oath "${compare[@]}" --replay build/bisect-split.ogp
```

In the [reconstructed obligations](BRIDGE.md#direct-recursion), `k`
bounds recursive call depth. Prove a relation between the argument
and each successful result, using `rec_total` from the pinned
[recursion library](../math/recursion.proof). See the
[scalar proof](../examples/frozen/bisection.proof) for two uses of
the induction hypothesis and the [pair proof](../examples/frozen/parts.proof)
for an ordered result. Both derivations choose `n` as the measure.
Neither the measure nor intermediate lemmas appear in the Oath manifest.

The combined graph has 11 modules. Its final imports `[1,2,3,7,9]`
select the specification, loop and recursion libraries, and the two
ordered roots. [Lean](../lean/CallSemantics.lean) checks this graph
against both linked envelopes and proves the common result on the
whole domain.

## Check a substitution

`equiv` proves agreement on the entire approved domain. Here the left
side counts up in a loop; the right side adds `x+x` in one block.
The two functions may live in independent projects, even with identical
qualified names. Omit `--right-frozen` to use the same Oath manifest for both.

```bash
f=examples/frozen
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
compare=(equiv "$f/repeated.blood" demo.repeated "$f/double.blood" demo.double
         --frozen "$f/repeated.oath" --right-frozen "$f/double.oath" --expect-claim "$approved")
blood-oath "${compare[@]}" --left-proof "$f/repeated.proof" --right-proof "$f/double.proof" \
  --budget 0 --out build/equiv.ogp --cache build/cache --dump
blood-oath "${compare[@]}" --replay build/equiv.ogp
blood-oath "${compare[@]}" --cache build/cache --budget 0 --json
blood-oath proof replay build/equiv.ogs build/equiv.ogp --dag
```

Each `--left-proof` or `--right-proof` may also name a linked `.ogp`
with its sibling `.ogs`. For example, after running both individual
proofs above:

```bash
blood-oath "${compare[@]}" --left-proof build/repeated.ogp --right-proof build/double.ogp \
  --budget 0 --out build/composed.ogp
cmp build/equiv.ogs build/composed.ogs
cmp build/equiv.ogp build/composed.ogp
```

Both Oath manifests must match `--expect-claim` and select the same
ordered specification modules, dependencies and declaration tables.
Two different specification layouts can describe the same Oath; this
command requires a common prefix. It accepts different private proof
libraries on each side. [Composition](../proof/compose.blood) identifies
each module by its ordered dependencies and local declarations, so two
different modules can share a filename. Conflicting proof streams for
one module identity are refused.

The [consumer](../oath/equiv.blood) reconstructs the following final
obligation, shown here with `L` and `R` standing for the two quoted runs:

```text
∀ x, Holds(D(x)) → EqualRuns(L(x), R(x))

EqualRuns(l, r) =
  Σ i, Σ j, Holds(normal(l(i))) ∧ Holds(normal(r(j))) ∧ value(l(i)) == value(r(j))
```

The [proof](../math/loops.proof) takes the two entry proofs at `x` and
uses equality to the same `S(x)` to derive equality to each other.
Each side supplies its own visit or depth bound. A straight-line run ignores
the count and uses zero. This argument needs a functional specification:
two results satisfying the same inequality need not be equal.

In the example, the eight modules in order are `machine`, `spec`,
`loops`, `bounds`, `induction`, the two implementation roots and the
equality. The last module imports `[1,2,5,6]` in that order. Identical
roots need only one import. The equality label carries all 256 bits of
the ordered `oath.equiv.v1` subject (Oath hash, left implementation,
right implementation) in unpadded Base32. The `evidence_id` field also
binds both admission inputs and both graph digests.

Fresh, explicit and cached checks [relink both programs](../oath/equiv_cli.blood),
reconstruct the specification, both `entry`/`live` pairs and the final
equality, then check every reachable declaration from the fixed
signature. Blood's evaluator must also confirm the admission witness on each
side, here `3 → 6` and `5 → 10`. `--replay` needs only the combined
pair, the consumer inputs and a matching verifier installation. Missing
or stale certificates yield `UNKNOWN`. Standalone `proof replay … --dag` and
the [independent Lean reference checker](../lean/README.md#graph-replay) check the
graph tables alone. Linking, loop translation and the evaluator checks
remain separate from that mathematical judgment.

The [independent execution proof](../lean/README.md#structured-loops-and-substitution)
uses the ordered pair `repeated.bir`, `double.bir`, the combined graph
and a consumer interpretation of `D` and `S`. It checks both admissions
and proves that both machines finish with the same `2*x` over the entire
domain. This theorem concerns the serialized programs. It does not
establish that a particular caller satisfies the domain. For a larger
comparison, [replace trial division with a packed sieve](PRIMES.md#check-the-full-domain-substitution)
on `0..10,000,000` while keeping the prime-counting Oath fixed.

## Refute a wrong result

Use `src` and `policy` from [Prove and Replay](#prove-and-replay) and
leave the original example unchanged:

```bash
sed 's/x + x/x + 1/' "$src" > build/wrong.blood
blood-oath prove build/wrong.blood demo.double "${policy[@]}" \
  --counterexample 5:10 --dump-obligations
blood-oath prove build/wrong.blood demo.double "${policy[@]}" \
  --counterexample 5:10 --proof examples/frozen/five.proof --out build/wrong.ocv
blood-oath replay build/wrong.blood demo.double build/wrong.ocv "${policy[@]}"
```

The last two commands return **exit 1**, `REFUTED`: the checked expectation
is 10 and the observed value is 6. The CLI syntax is
`--counterexample INPUT[,INPUT...]:EXPECTED`, using decimal naturals.
The [pointwise attachment](../examples/frozen/five.proof) contains:

```text
import spec
theorem domain -> Holds(D(5)) { num_le(5,1000000) }
theorem expected -> S(5) == 10 { num_mul(2,5) }
```

The following supplies the same terms against the consumer's two goals:

```text
import spec
attach domain := num_le(5,1000000)
attach expected := num_mul(2,5)
```

For `INPUT[,INPUT...]:trap`, provide only `domain`. An in-domain entry
precondition failure counts as a trap because the implementation owes a
normal return there. The verifier requires the same trap kind, function
and origin in the model and `blood.eval`. For a mismatch it requires
agreement on a normal result and checks that this result differs from the
proved expectation. Input and output widths and signedness must match.
The [counterexample file](../kernel/RULES.md#scalar-oath-counterexamples) carries the
pointwise graph and observation for replay.
Use `--emit-bir` with `--out NAME.ocv` to also export the linked
`Report` envelope. Both the [stride](PRIMES.md#the-wrong-stride) and
[mask](PRIMES.md#the-wrong-mask) examples include an independent Lean
check of the graph and the execution.

Without a checked domain theorem, even a genuine overflow is insufficient.
Two unverified programs disagreeing, a failed proof, a negative intermediate
outside the model, a false inferred guard, an evaluator gap or exhaustion
of the 100,000-step limit all give `UNKNOWN` (exit 2).

## What identifies the result

The [consumer](../oath/claim.blood) separates these identities in `--json`:

| Field | What it covers |
|---|---|
| `claim` | Oath hash: mode, model, ordered input and result types, numeric interpretation, required observations and transparent dependency closures of `D` and `S`. |
| `implementation` | Selected target, reachable definitions and their text, platform, compiler image, store, BIR version and envelope digest, linking configuration and evaluator limit. |
| `subject` | The binding of `claim` and `implementation`, computed before elaborating a proof. |
| `evidence_id` | Both identities, kind of evidence, concrete input, digests of the full `.ogs` and `.ogp`, and the `.ocv` digest for a refutation. |

Each reachable definition is identified by its checked type and body,
with local global references replaced by the corresponding declaration
digests. The traversal includes types and discarded arguments. Any
reachable opaque declaration is refused: a theorem of type `Nat` could
have different proofs of the same type. Unrelated declarations,
paths, target names, admission witnesses and producer-private proofs are
absent from the Oath hash. This is a syntactic identity; two extensionally
equal definitions can have different digests.

The [replay path](../oath/frozen_replay.blood) always reconstructs the
approved prefix and the exact theorem suffix from consumer inputs.
Between them it permits checked private modules. The root must import
`spec` first, preserving the prefix's slot numbers. `entry_` and `live_`
carry the two halves of the binding in hexadecimal. Each counterexample
role carries the full binding in unpadded Base32. All routes, including
cache hits, check the entire graph from the fixed signature.

The evidence cache distinguishes certificates from counterexamples for
each binding. Changing only the admission witness changes the required
`live` obligation. The Oath hash and implementation identity stay the
same. Supply a fresh attachment to replace the stale cache entry.
A different proof of the same obligations can change `evidence_id`.
Different private lemmas can also change the `.ogs` digest.

For example, upgrading from Blood Oath 0.4.2 to 0.5.0 preserves the approved
doubling and prime-counting Oath hashes. The word operations use the existing
arithmetic definitions, so the pinned library prefix and `oath-bir-v4`
stay the same. Regenerate linked certificates and counterexamples with
the new compiler image. An unchanged BIR digest alone cannot authorize
an old certificate.
