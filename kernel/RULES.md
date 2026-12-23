# Checking evidence

`oath_kernel` has no package dependencies or host capabilities. It exposes
two separate judgments. `oath.kernel.check` checks a finite Boolean goal
for the Blood verifier. `oath.core.check` checks a closed term against a
dependent type. In both cases the **consumer supplies the goal**.

## Finite goals

A [circuit](circuit.blood) numbers `false` and `true` as 0 and 1, then its
`n` input bits, then gates `ite(c, y, z)` in dependency order. A gate selects
`y` when `c` is true and `z` otherwise. Two wires specify the judgment:

```text
for every n-bit input x, safe(x) = true
for the supplied n-bit witness w, normal(w) = true
```

The [BIR model](../oath/model.blood) starts with every input at the entry
block. Branches partition the current path. A checked operation removes
faulting inputs from that path. A call continues only on paths returning
from the callee. `normal` is the union of normal entry returns; `safe` is
`normal` or a false entry precondition. A trap while computing a condition
and a failed callee precondition both fall outside `safe`. The checker
relies on this translation, including its coverage of paths and contracts.

### Decision diagrams

The [checker](check.blood) uses a separate numbering for diagrams. Terminals
0 and 1 have level `n`. Each subsequent row `fork(i, l, h)` has level `i < n`;
it selects `l` on bit `i = 0` and `h` on bit `i = 1`. Children must be earlier
rows at strictly greater levels. The first `n` forks are `fork(i, 0, 1)` in
input order. These checks give every row a meaning independent of the prover.

Each proof step establishes `ite(c, y, z) = r` on diagrams for all inputs.
The direct rules are:

```text
ite(0, y, z) = z             ite(1, y, z) = y
ite(c, y, y) = y             ite(c, 1, 0) = c
```

Otherwise split on the least level `i` among `c`, `y`, `z`. For each bit
value, replace every operand at level `i` by its corresponding child and
leave deeper operands unchanged. Both resulting triples must have earlier
derivations. If their results are `l` and `h`, require `r = fork(i, l, h)`,
or `r = l` when `l = h`. The two cases exhaust bit `i`. Induction on the
steps therefore justifies every accepted equation. Duplicate left sides
are refused.

Evaluate the original gates in order by looking up these equations. Every
gate needs a derivation and the `safe` result must be terminal 1. Evaluate
`normal(w)` directly in the circuit as a separate check. To count normal
inputs, assign sizes 0 and 1 to the terminals. At level `i`, sum each child's
size multiplied by `2^(child level - i - 1)` for skipped bits. Multiply the
root size by `2^(root level)` for the free prefix.

The limits are 32 input bits, 65,536 gates, 200,000 forks and 200,000 steps.
The [decoder](pack.blood) bounds both tables before reading their rows.

### Blood evidence files

[`OATH1`](../oath/evidence.blood) is five ASCII bytes, a 32-byte subject,
one `bind.Pack` claim, and a 32-byte `blood.digest("oath.evidence.v1", …)`
over all preceding bytes. The entire file must fit in 8 MiB. A claim is
either `Total(forks, steps, witness)` or `Violation(input)`. The checksum
detects damage. It carries no authority to establish the claim.

[Replay](../oath/replay.blood) recompiles the selected function, rebuilds
the [subject](../oath/link.blood) and reconstructs the circuit. Every
contract trap in the decoded BIR must match the kind and source span of a
declared clause, and every clause must have a matching trap. This check
still relies on Blood lowering each condition and its control flow correctly.

A positive claim also needs Blood's evaluator to return the modeled value
on the witness. A negative claim needs an unsafe input and a matching trap kind,
function and expression in Blood's evaluator. Any disagreement, unsupported
operation, exhausted budget or rejected proof leaves the verdict unknown.

## Closed dependent terms

[Terms](core/terms.blood) use de Bruijn indices: `0` refers to the innermost
binder. Write `U i` for universe `i`, `Π (x : A). B` for a dependent function
type and `A → B` when `B` ignores `x`. The [typing rules](core/check.blood)
are:

- `U i : U (i + 1)`. Universes are predicative and noncumulative.
- A variable at index `i` has its binder's domain lifted by `i + 1` to
  account for the binder itself and the intervening binders.
- Given `A : U i` and `B : U j` under `x : A`, the type `Π (x : A). B`
  inhabits `U (max i j)`.
- Given `A : U i` and `t : B` under `x : A`, the term `λ (x : A). t`
  has type `Π (x : A). B`.
- Given `f : Π (x : A). B` and `a` of type convertible to `A`, `f a`
  has type `B[a/x]`. Substitution avoids capture.
- A constant has precisely its type in the [fixed signature](core/signature.blood).

### Families and computation

Here `A : U 0`, `B : A → U 0`, `n : Nat`, `x y : A`. All arguments are
explicit. The following are the constructors and elimination rules:

| Family in `U 0` | Constructors | Eliminator result |
| --- | --- | --- |
| `Nat` | `Zero : Nat`, `Succ : Nat → Nat` | `NatElim P z s n : P n` |
| `Vector A n` | `Nil A : Vector A Zero`, `Cons A n x xs : Vector A (Succ n)` for `xs : Vector A n` | `VecElim A P z s n xs : P n xs` |
| `Id A x y` | `Refl A x : Id A x x` | `IdElim A x P d y p : P y p` for `p : Id A x y` |
| `Sigma A B` | `Pair A B x b : Sigma A B` for `b : B x` | For `p : Sigma A B`, `First A B p : A` and `Second A B p : B (First A B p)` |

```text
NatElim   P : Nat → U 0
          z : P Zero
          s : Π (k : Nat). P k → P (Succ k)

VecElim   P : Π (k : Nat). Vector A k → U 0
          z : P Zero (Nil A)
          s : Π (k : Nat) (x : A) (xs : Vector A k).
                P k xs → P (Succ k) (Cons A k x xs)

IdElim    P : Π (y : A). Id A x y → U 0
          d : P x (Refl A x)
```

[Conversion](core/convert.blood) compares weak-head forms recursively under
applications and binders. It uses β-reduction and these computation rules:

```text
NatElim P z s Zero                 ↦ z
NatElim P z s (Succ k)             ↦ s k (NatElim P z s k)
VecElim A P z s Zero (Nil A)       ↦ z
VecElim A P z s (Succ k) (Cons A k x xs)
                                    ↦ s k x xs (VecElim A P z s k xs)
IdElim A x P d x (Refl A x)        ↦ d
First A B (Pair A B x b)           ↦ x
Second A B (Pair A B x b)          ↦ b
```

An eliminator stuck on a variable stays stuck. There is no η-rule, equality
reflection, user-defined axiom, general recursion or call into Blood.
[Append](../prover/append.blood) uses `NatElim` to define addition by
recursion on its first argument and `VecElim` to prepend each left element.
The [tests](../prover/append_tests.blood) check its polymorphic length type
and a separate equality of concrete vectors.

### Term replay

`oath.core.replay` takes a separate statement and a file containing ASCII
`OCT`, byte `1`, and one `bind.Pack` vector of nodes. Each reference must
point to an earlier node in its own table. The last node is the root.
Starting in the empty context, the checker verifies that the statement is
a type, synthesizes the proof's type and checks conversion to the statement.

Files are limited to 128 KiB. Each input table admits at most 8,192 nodes
and universe levels 0 through 31. The combined table, including the
signature and intermediate terms, admits 65,536 nodes. A depth limit of
128 and 250,000 units of checking fuel bound traversal and reduction.
Exhaustion refuses the term, even when it would type-check with more fuel.
