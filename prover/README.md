# Boolean proof production

`oath_prover` is an optional Blood library for small circuits. Neither
the verifier nor `oath_kernel` depends on it. The linked midpoint proofs
do not use it.

The consumer supplies a [circuit](circuit.blood) in wire order, with
constants 0 and 1 followed by the inputs and then `ite` gates. `safe` and
`normal` select wires. `goal.statements()` generates the following two
obligations over the original circuit:

```text
safe : Π (v : Nat → Bool). Id Bool (safe_wire v) True
live : Σ (v : Nat → Bool). Id Bool (normal_wire v) True
```

Only the first `inputs` indices of `v` are read. Every assignment of
those bits extends to a valuation. Safety must hold for every assignment;
one satisfying assignment suffices for `normal`.

The [search](search.blood) records ordered decision diagram operations.
The [compiler](compile.blood) turns the Apply steps into equality proofs:
at a split, abstract the top bit in the three operands and the result,
then use `BoolElim` with the high and low proofs. Each gate transports
the resulting equality along the incoming wire equalities. There is no
case split on an input unrelated to the step. The normal witness is a
function built with `NatElim`; the kernel computes the actual output
at that valuation. Two definitions and three helper lemmas are checked
anew in the same seven-declaration module.

The consumer can generate its OCS before search. Given a proposed
diagram `d`, use the ordinary core API:

```blood
let m = goal.statements()?
let terms = goal.compile(d)?
let bytes = m.certificate(terms)?
let usage = oath.core.replay_module(m,bytes.view_of())?
```

`compile` and `certificate` can produce incorrect candidates. Only the
last line checks the evidence. Neither diagram data nor a proposed
witness can choose the statements. A different valid witness changes
the OCP alone. An exhausted search or failed replay is inconclusive.
Search accepts at most 32 input bits. The compiler bounds its fork and
step tables at 8,192 entries each, and standard core limits apply to
the resulting module.

## Measured limits

Run the [small cases](compile_tests.blood) on either engine and the
[scaling tests](../integration/circuit_tests.blood) natively:

```sh
blood test prover --engine vm -k OBDD
blood test prover integration --engine native -k OBDD
```

The VM charges cumulative allocations and has a separate 64 MiB cap.
The scaling tests check exact sizes and usage through the first refusal.
Parity folds XOR over `n` bits to produce `x`, then proves `ite(x,x,True)`
with a witness for `x`. Addition compares the low `n` bits of `a+b` and
`b+a` using interleaved pairs of input bits and supplies a witness for
carry out. Nodes count statements, definitions and proof bodies.

| Circuit | Forks | Apply steps | Nodes | OCS B | OCP B | Blood fuel | Peak live nodes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Parity 1 | 1 | 3 | 353 | 431 | 646 | 6,146 | 714 |
| Parity 2 | 4 | 10 | 461 | 479 | 916 | 19,850 | 1,788 |
| Parity 3 | 9 | 18 | 574 | 527 | 1,278 | 53,159 | 3,243 |
| Parity 4 | 16 | 28 | 719 | 575 | 1,828 | 139,400 | 5,525 |
| Parity 5 | 25 | 40 | 896 | 623 | 2,546 | 361,731 | 9,363 |
| Parity 6 | 36 | 54 | 1,105 | 671 | 3,505 | 928,798 | 16,475 |
| Parity 7 | 49 | 70 | 1,346 | 719 | 4,531 | 2,000,000 exhausted | 30,079 |
| Addition 1 | 7 | 24 | 657 | 695 | 1,390 | 46,285 | 4,859 |
| Addition 2 | 22 | 64 | 1,129 | 971 | 3,073 | 278,225 | 14,846 |
| Addition 3 | 49 | 119 | 1,835 | 1,307 | 5,872 | 1,244,383 | 31,429 |
| Addition 4 | 88 | 192 | 2,758 | 1,687 | 9,679 | 2,000,000 exhausted | 54,815 |

Both refusals occur in `safe` (slot 5). To distinguish fuel from the
other limits, a temporary diagnostic repeated the declaration loop with
the same kernel operations and inspected the remaining fuel and live
node peak at refusal. The public API returns only the slot and `Limit`
on failure. The DAG encoding shares repeated syntax; inference still
checks each occurrence in context. A small diagram can therefore be
expensive to check. All nine successful pairs also replayed in the
standalone Lean CLI during development.
