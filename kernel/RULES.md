# Checking evidence

`oath_kernel` has no package dependencies or host capabilities. It exposes
two kinds of judgment. `oath.kernel.check` checks a finite Boolean goal
for the Blood verifier. `oath.core.check` checks a closed term against a
dependent type; `oath.core.check_module` checks an ordered sequence of
such judgments. In each case the **consumer supplies the goal**.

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

The model admits at most 1,024 registers and slots together per function,
32 active calls and 2,048 block visits across all symbolic paths. A frame
with 128 other paths pending in its invocation exceeds the path budget.
Loops and calls back into the active stack are unsupported. Rejoining a
branch still leaves distinct states: a linear chain of diamonds can exhaust
the visit budget exponentially quickly. Evaluator replay has its own
100,000-step limit, including nested calls. An exhausted evaluator cannot
confirm a counterexample or a normal-return witness.

The reporting ABI accepts Boolean and unsigned scalar entry parameters.
Unit can appear inside the linked computation. It has zero bits: equality
is true and inequality is false. Both operand widths must agree and match
the declared operand type. The counterexample binding format displays
values as unsigned integers.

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
| `Bool` | `True : Bool`, `False : Bool` | `BoolElim P t f b : P b` |
| `List A` | `Empty A : List A`, `Link A x xs : List A` for `xs : List A` | `ListElim A P z s xs : P xs` |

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

BoolElim  P : Bool → U i
          t : P True
          f : P False

ListElim  P : List A → U i
          z : P (Empty A)
          s : Π (x : A) (xs : List A). P xs → P (Link A x xs)
```

For the last two rules `i = 0` for `BoolElim` and `ListElim`, `i = 1`
for `BoolElim1` and `ListElim1`. These four constants have separate fixed
types. Level one permits a definition by cases returning a small type, for
example the proposition that a given list is ordered. The list constructors
are strictly positive and the only recursive call is on the tail. Plain
lists permit sequence induction without reindexing at every change of
parentheses. Indexed vectors still express exact length in the type.

[Conversion](core/convert.blood) compares weak-head forms recursively under
applications and binders. It can stop early at structurally identical
subterms. It uses β-reduction and these computation rules (the Boolean and
list rules apply to both motive levels, preserving the level recursively):

```text
NatElim P z s Zero                 ↦ z
NatElim P z s (Succ k)             ↦ s k (NatElim P z s k)
VecElim A P z s Zero (Nil A)       ↦ z
VecElim A P z s (Succ k) (Cons A k x xs)
                                    ↦ s k x xs (VecElim A P z s k xs)
IdElim A x P d x (Refl A x)        ↦ d
First A B (Pair A B x b)           ↦ x
Second A B (Pair A B x b)          ↦ b
BoolElim P t f True                ↦ t
BoolElim P t f False               ↦ f
ListElim A P z s (Empty A)         ↦ z
ListElim A P z s (Link A x xs)     ↦ s x xs (ListElim A P z s xs)
```

An eliminator stuck on a variable stays stuck. There is no η-rule, equality
reflection, user-defined axiom, general recursion or call into Blood.
These are reduction rules for typed terms. Application checking already
relates constructor parameters and indices to the eliminator's domain;
the reducer only extracts the indicated fields. An extra application to
an eliminator returning a function is handled by reducing its callee.
[Append](../prover/append.blood) uses `NatElim` to define addition by
recursion on its first argument and `VecElim` to prepend each left element.
The [tests](../prover/append_tests.blood) check its polymorphic length type
and a separate equality of concrete vectors.

### Intended scope

The signature is deliberately fixed. Neither Π nor Σ has judgmental η.
There is no general inductive declaration mechanism, proof irrelevance,
function extensionality, uniqueness of identity proofs, univalence, quotient
former or universe cumulativity. In particular a pair's projections are
available without a general dependent pair induction rule. The current
`NatElim`, `VecElim` and `IdElim` target `U 0` only. Level-one Boolean and
list elimination cover the type-valued predicates in this library. Keep
these two explicit level choices until a new workload warrants reviewing
level parameters, formation rules, reduction, wire compatibility and tests
together. Adding large eliminators one at a time is not the plan.

The conversion shortcuts compare literal de Bruijn syntax and use
congruence for applications with identical callees. They apply during
conversion of typed terms; they never replace scope or type checks. When
arguments differ the common callee may ignore them, so conversion still
tries head reduction. A fuel or depth refusal propagates. Scratch allocated
by conversion and sort checking can be dropped on return: only success or
a universe level escapes those judgments. After checking an argument, its
original term enters substitution; the temporary type can also be dropped.
No fuel is refunded. No inferred type is cached across binder contexts.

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

### Ordered modules

An [ordered module](core/module.blood) starts with the fixed primitive
signature and an empty global prefix `Δ`. For a slot `i < |Δ|`, the type of
`Global i` is `Δ[i].type`. A transparent definition also has the reduction
`Global i ↦ Δ[i].value`. An opaque theorem has no such reduction. The types
and transparent bodies are closed relative to the preceding global prefix.
Substitution under local binders never changes global slot numbers.

```text
Δ ; ∅ ⊢ A : U i      Δ ; ∅ ⊢ t : B      Δ ⊢ B ≡ A
---------------------------------------------------
Δ ⊢ def x : A := t      extends Δ by (A, Some t)
Δ ⊢ theorem x : A by t  extends Δ by (A, None)
```

The consumer supplies names, types and all transparent bodies. Exactly one
proof is consumed from the evidence for each theorem in order. The current
slot becomes available only after its whole judgment succeeds. Every edge
must be in range on load, including globals in unused nodes. The last node
is the root; each occurrence is typed under its own binders, even if it
shares syntax with an occurrence in another context. The kernel discards
scratch and opaque bodies after each declaration. The caller cannot supply
a checked prefix, a conversion cache or extra reduction rules.

[Framing](core/certificate.blood) uses Blood's positional `bind.Pack` codec:

- `OCS` + byte `1` + vector of `(name, statement table, optional definition table)`.
- `OCP` + byte `1` + SHA-256 of the encoded OCS + vector of proof tables +
  SHA-256 of all preceding OCP bytes.

Each table is a vector of `Node` in [declaration order](core/terms.blood).
Tags for the original OCT primitives are unchanged. OCT has no global prefix.
OCS and OCP have independent decoders; trailing bytes, nonminimal integer
encodings, unknown tags and excessive lengths fail. Labels are unique
ASCII identifiers matching `[A-Za-z_][A-Za-z_0-9]{0,63}`; global references
always use slot numbers. Digests serve identification and error detection.
Replay type-checks every declaration regardless of who produced either file.
Consumers must establish that their chosen OCS expresses the intended claims.

Module limits are 512 declarations, 64 bytes per nonempty unique name, 32,768
nodes across statements, definitions and evidence, 8,192 per table, 512 KiB
per file, 65,536 arena nodes, depth 128 and two million traversal/reduction
fuel units. Source parsing, elaboration and pretty-printing have additional
limits. None of these restricts the length quantified by a theorem.

The encoder, decoder and checker charge proof tables against the space
remaining **after** statements and definitions. At most 11 bytes per node
(one tag and two five-byte `u32`s) gives conservative maxima of 396,294
bytes for OCS and 361,542 for OCP, including framing. These bounds even
allow out-of-range references, which the checker will reject. The signature
plus a fully transparent prefix leaves over 24,576 arena nodes for scratch.
One substitution into a shared term can nevertheless expand past that
space. The arena limit then refuses conversion regardless of fuel.
