# Checking a function against a frozen specification

Suppose you want twice the input for every integer from 0 through
1,000,000. A candidate function can return `x + 1` without trapping on
any of those inputs. An overflow check alone would miss the error.
Here the consumer chooses the mathematical function and its domain
independently of the Blood source and the proof author.

## Review the claim

After [building](../README.md#get-started), run the examples below from
the repository root with `build/bin` on `PATH`. The example has three
inputs to review:

- The [Blood function](../examples/frozen/double.blood) is ordinary
  `demo.double(x: i64) -> i64`. No marker or runtime contract is required.
- The [specification](../examples/frozen/spec.proof) imports the pinned
  [machine library](../math/machine.proof). `D(x) = le(x,1000000)` and
  `S(x) = 2*x` are transparent definitions over mathematical naturals.
  The signed interpretation represents exactly `0..2^63-1`.
- The [manifest](../examples/frozen/double.oath) selects the functions,
  word types and an input at which the verifier must establish admission.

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

The manifest is strict UTF-8 JSON, at most 16 KiB, with exactly these
fields. The specification is a sibling `name.proof`; `domain` and
`function` name definitions in that module. Each takes one `Nat` per
argument, in order, and returns `Bool` and `Nat` respectively. The
interface accepts one or more `u8`, `u16`, `u32`, `u64` or nonnegative
`i64` inputs totaling at most 64 bits, and one result of those word
types. The witness supplies one representable natural per input.

```sh
blood-oath claim examples/frozen/double.oath --json
```

This checks the specification and prints a **candidate** digest.
Approve it only after reviewing the definitions, domain, interface and
interpretation. Keep the approved digest in a policy the producer cannot
edit. Automatically using the output of `claim` on each submission would
also approve changes such as `x ≤ 999999`.

## Prove and replay

Use the reviewed digest for this example. The following commands use Bash.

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
consumer requires two statements, shown here with shorter names:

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
on the executed path. Outside `D` the claim imposes no conditions. A failed
entry requirement is a trap in frozen mode. The [ordinary contract mode](BRIDGE.md#domain-safety-and-result)
continues to require exact admission and exclusion.

`Admitted` requires both `D` and normal return at the witness. The verifier
also runs Blood's evaluator at that input and compares the returned value
to its own model. Counts for a frozen domain are reported as `unavailable`.

### Writing an attachment

Start the specification with `import machine` and the attachment with
`import spec`. The verifier supplies both names. The attachment can
import ordinary sibling modules after `spec`. The example uses
[bounds.proof](../examples/frozen/bounds.proof) for the intermediate
bounds and the equality `x+x == 2*x`. In the
[attachment](../examples/frozen/double.proof), `goal.entry(5,h)` reuses
the universal result to discharge the normal-return part of `live`.
Using a lemma such as `within(x,h)` keeps conversion symbolic even at a
large admission point.

Keep the final module's theorem names, order and signatures exactly as
printed. Bound variables can be renamed. Qualify names like `machine.add`,
`spec.S` and `goal.entry` to resolve collisions. Private lemmas must
type-check, including their proofs and transitive imports. Put these
lemmas in imported modules. Only `entry` and `live` belong in the root.
The [source and graph limits](PROOFS.md#modular-imports) still apply.

`--proof` bypasses cache reads. Frozen mode does no proof search. Keep
the two output files, `.ogs` and `.ogp`, together. Linked replay needs
the Blood source, compiler and matching store, manifest, specification
sources and approved digest. The producer's private sources can be
removed. Raw `blood-oath proof replay build/double.ogs build/double.ogp --dag`
checks only the supplied mathematics. Use linked `replay` to verify its
connection to the selected program.

`--emit-bir` also writes `build/double.bir`. The [independent scalar
check](../lean/README.md#scalar-bir-adequacy) uses the packaged example's
v31 envelope and relocated graph. It pins the two definition bodies,
proves their mathematical meanings and derives a normal return of `2*x`
for every `x ≤ 1000000`, including `10` at the witness. The consumer still
selects the intended specification and approves its Claim digest.

## Refute a wrong result

Use the same Bash variables and leave the original example unchanged:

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

For `INPUT[,INPUT...]:trap`, provide only `domain`. An in-domain entry
precondition failure counts as a trap because the implementation owes a
normal return there. The verifier requires the same trap kind, function
and origin in the model and `blood.eval`. For a mismatch it requires
agreement on a normal result and checks that this result differs from the
proved expectation. Input and output widths and signedness must match.
The [OCV2 file](../kernel/RULES.md#frozen-counterexamples) carries the
pointwise graph and observation for replay.

Without a checked domain theorem, even a genuine overflow is insufficient.
Two unverified programs disagreeing, a failed proof, a negative intermediate
outside the model, a false inferred guard, an evaluator gap or exhaustion
of the 100,000-step limit all leave the claim `UNKNOWN` (exit 2).

## What identifies the result

The [consumer](../oath/claim.blood) separates these identities in `--json`:

| Field | What it covers |
|---|---|
| `claim` | Frozen mode, model, ordered input and result types, numeric interpretation, required observations and transparent dependency closures of `D` and `S`. |
| `implementation` | Selected target, reachable definitions and their text, platform, compiler image, store, BIR version and envelope digest, linking configuration and evaluator limit. |
| `subject` | The binding of `claim` and `implementation`, computed before elaborating a proof. |
| `evidence_id` | Both identities, kind of evidence, concrete input, digests of the full OGS and OGP, and the OCV2 digest for a refutation. |

Each reachable definition is identified by its checked type and body,
with local global references replaced by the corresponding declaration
digests. The traversal includes types and discarded arguments. Any
reachable opaque declaration is refused: a theorem of type `Nat` could
have different witnesses under the same statement. Unrelated declarations,
paths, target names, admission witnesses and producer-private proofs are
absent from the Claim. This is a syntactic identity; two extensionally
equal definitions can have different digests.

The [replay path](../oath/frozen_replay.blood) always reconstructs the
approved prefix and the exact theorem suffix from consumer inputs.
Between them it permits checked private modules. The root must import
`spec` first, preserving the prefix's slot numbers. `entry_` and `live_`
carry the two halves of the binding in hexadecimal. Each counterexample
role carries the full binding in unpadded Base32. All routes, including
cache hits, check the entire graph from the fixed signature.

The cache uses the binding and evidence kind. Changing only the witness
preserves the Claim and Implementation but changes the required `live`
statement. Supply a fresh attachment to replace the stale cache entry.
Changing only a private proof can preserve every statement and change
the evidence ID. Changing the private lemmas can also change the OGS
digest. Changing the compiler image requires fresh linked evidence.
