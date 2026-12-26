# Checking evidence

`oath_kernel` contains only `oath.core` and has no package dependencies or
host capabilities. **The consumer supplies the goal.** `check` checks one
closed term against a type. `check_module` and `check_graph` repeat the
same declaration rule in order, starting with the fixed signature and an
empty prefix. All positive CLI verdicts require fresh checking, including
cache hits.
Decision diagram search lives in a separate package outside the verifier's
dependencies. Its [optional compiler](../prover/README.md) emits candidate
core terms. A diagram verdict, an old `OATH1` file or a checksum cannot
establish a judgment.

## What the consumer checks

For mathematics, the consumer supplies a proof source, a standalone OCS
or a [module graph](#checked-imports) in OGS. Checking `.proof` source uses declarations
and transparent definitions, skipping theorem bodies. Standalone Check establishes
precisely the statements in the selected specification.

For a Blood contract, the consumer [links](../oath/link.blood) the selected
source closure again, decodes its BIR, and [rebuilds](../oath/bridge.blood)
the required suffix. The prefix is pinned by the SHA-256 of its full OCS,
including the definitions. Two declaration labels bind the complete subject
digest. [Replay](../oath/replay.blood) compares the whole expected OCS byte
for byte and checks every definition and proof, including the prefix.
The core checks terms. Source lowering and [BIR translation](../oath/trace.blood)
are separate assumptions of linked Blood replay. A separate [Lean check](#independent-soundness-proofs)
relates selected judgments to the scalar and immutable BIR machines.
See the [linked goals](../docs/BRIDGE.md) for the precise subject fields,
prefix digests and examples of the generated terms.

For each assignment in range, the [run](../math/run.proof) must return
normally exactly when the specified domain holds, and be excluded exactly
when it fails. Only an entry precondition can exclude an input. An arithmetic
fault during a check, a failed promise or a failed callee precondition can
do neither. [Correct](../math/bridge.proof) also constrains the actual
returned value on admitted inputs. A separate `Admitted` theorem and
agreement with Blood's evaluator on that admission witness guard against vacuity.

For a [scalar Oath](../docs/FROZEN.md), the consumer separately
approves the typed domain and result function. It rejects every opaque
dependency of these definitions, including dependencies in their types.
The [Oath entry](../oath/frozen.blood) quantifies over naturals with
input representation checks inside the run. `OnDomain(d,P,t)` requires
normal return and `P(value(t))` wherever `d` holds. Here `P(r)` is
`r == S(x)`. There is no obligation outside the domain. `Admitted` and
evaluator agreement on a concrete normal return are still required.

The verifier pins the 202-declaration [machine](../math/machine.proof)
prefix by the digest of its complete OCS. It reconstructs the specification
modules from consumer sources and requires the root to import the
specification first. This fixes the global addresses used by the root
statements. Private modules may follow the specification in the root's
import order. [Linked replay](../oath/frozen_replay.blood) compares every
prefix module's dependencies and declaration tables, plus the exact
reconstructed root statements and labels. It checks all proofs, including
those in the prefix and private modules, with `check_graph` from scratch.

For [immutable inputs](../docs/SLICES.md), the consumer additionally pins
`loops` and `views` and approves four transparent definitions. For each
typed list or word argument, let `R` express representation (word widths,
lengths and fixed dimensions). The [reconstructed roles](../oath/view_terms.blood)
use the ordinary list, natural number and function types:

```text
safe(x)   = R(x) ∧ domain(x)
post(x,r) = r ≤ limit(x) ∧ (condition(x) → r = function(x))
entry     : ∀ x, Terminates(safe(x), post(x), run(x))
live      : Live(safe(w) ∧ condition(w), run(w))
```

With a scalar leaf, the open roles quantify over the run and its
`Midpoint` proof. The closed roles instantiate that run with a checked
definition in the [relocated leaf module](../docs/BRIDGE.md#from-a-scalar-proof-to-a-caller-proof).
`equiv` requires `EqualRuns` on `safe(x)`, even when `condition(x)` is
false. None of these roles adds a primitive or an axiom.

For a [scalar loop](../docs/BRIDGE.md#scalar-loops), the run takes a
natural visit count. At zero visits the header faults. An admitted input
requires some count giving a normal return and the requested result.
Contract exclusion is checked at zero, before any visit. The admission
theorem packages a count and `Admitted` for the chosen input. These
are [definitions and theorems](../math/loops.proof) in the existing
calculus. Contract replay pins 219 declarations. A loop root under an Oath
imports `spec` first and the 17-declaration extension of `machine` second.
For nested or sequential loops the same initial count is available at
each preheader. Each latch resumes its own continuation. A live local
[byte array](../docs/BRIDGE.md#owned-byte-arrays) contributes a function
`Nat → Nat` to the state. Stores use a conditional under a lambda;
loads apply the function. Every access requires a bound, including
inferred bounds. No equality of functions is required.

For [direct recursion](../docs/BRIDGE.md#direct-recursion), the count
bounds call depth. At zero a recursive call fails; at successor depth
its body binds successive results using the same smaller depth for each
sibling. The [library](../math/recursion.proof) uses ordinary induction
and dependent pairs. The measure and decrease proof stay private.
Contract replay pins 240 declarations. A recursive Oath root imports
`spec`, `loops`, then the 21 additional declarations in `recursion`.

An [equivalence graph](../docs/FROZEN.md#check-a-substitution) has an
additional root. Linked replay reconstructs both pairs of `entry` and
`live` declarations, the ordered imports and the equality statement
before checking the graph. The equality quantifies over the approved
domain, with independent visit or call-depth bounds and both normality proofs.
Both concrete admission points are replayed in the evaluator.

The bridge represents unsigned words by bounded naturals. A scalar Oath
also admits `i64` in `0..2^63-1`. Scalar division requires a positive
constant under an Oath; scalar remainder permits a variable divisor.
Checked and inferred addition, subtraction, multiplication, division and
remainder impose the same [path-specific guards](../docs/BRIDGE.md#control-flow-and-arithmetic).
For [unsigned word operations](../docs/BRIDGE.md#fixed-width-words),
`IntTrunc` and left shift reduce modulo the result capacity plus one.
Right shift is unsigned division by a power of two. Both shifts require
an in-range count even for inferred opcodes. AND and OR are closed
width-recursive terms over the pinned prefix. The kernel has no special
word rules. A read and a subsequent `Proved` store each have a bound.
Only contract mode permits unsigned wrapping addition and subtraction
using `wrap_add` and `wrap_sub`. The bridge checks both successors, the order and sites
of contract failures and coverage at returns. It trusts Blood's lowering
of the source expressions. Acyclic jumps to lower block numbers are
allowed. Mutual recursion, multiple recursive bodies and block cycles
outside the scalar loop and scan rules are refused.

The [scan rule](../oath/scan.blood) requires a straight-line preheader
that builds one immutable Boolean array from one to eight arguments in
order and initializes a `u64` cursor to zero. At the header only that
array and cursor survive. Each index projection, including `.Proved`,
emits a guard against the array length. A jump to the header calls a
continuation on the actual stored cursor. The consumer reconstructs a
transparent `visit` and requires a [progress theorem](../math/iteration.proof)
for arbitrary arrays. To use the continuation, prove both `Skipped`
(the cursor is bounded and every earlier flag is false) and a strict
decrease in `length − cursor`. Each exit must satisfy `FirstHit` and
the linked promises. The entry uses at most `length + 1` visits; running
out is a fault. This is ordinary natural-number induction in the core.

There are at most 64 input bits, 1,024 registers and slots per frame,
32 active calls, 2,048 block visits and 65,536 scalar expressions.
Reaching 128 pending alternatives at block entry exhausts the path budget.
Scalar loops permit eight headers and 128 step bodies across enclosing
continuations. The owned profile has one frame, up to 64 blocks, 64 slots,
256 registers and 1,048,576 elements per fixed byte array.
Literals above 64 use [binary notation](../docs/PROOFS.md#large-naturals)
in the machine prefix. The fixed signature and conversion rules are unchanged.

`OCV1` is a [counterexample-only format](../oath/evidence.blood): four
ASCII bytes, a 32-byte subject, a packed `Violation` with unsigned arguments
and SHA-256 of the preceding bytes. The file is limited to 16 KiB. Replay
requires the exact trap kind, function and site in Blood's evaluator,
including caller blame for failed preconditions. Evaluator gaps and the
100,000-step limit leave the concrete input unconfirmed. Refusing
a proof never establishes a counterexample.

### Scalar Oath counterexamples

The [OCV2 codec](../oath/counterexample.blood) accepts a single negative
record, at most 4,194,304 bytes including framing. `L(x)` is the canonical
unsigned varint length in bytes followed by exactly `x`:

```text
body = ASCII("OCV2") || L(header) || L(OGS1) || L(OGP1)
file = body || SHA256(body)
```

`header` is at most 1,024 bytes. Its `bind.Pack` fields in order are
the Oath hash and implementation digest (64 hexadecimal characters each),
the vector of one to eight typed inputs, the result word type, and an
observation. A word type contains its bit width and signedness. An input
contains the type followed by its natural value. A mismatch records the
expected and observed values; a trap records its kind, function index
and optional BIR origin. No trailing bytes are accepted. The embedded
[graph](#graph-framing) retains all its own checks and limits.

The consumer reconstructs `domain : Holds(D(x))` at the recorded input.
A mismatch also requires `expected : S(x) == v`. Each root label appends
the full Oath and implementation binding in unpadded Base32. Only after
checking the graph does the consumer compare the model's observation
with Blood's evaluator and the entire reproduced header with the supplied
one. A normal result must differ from the checked `v`. A trap must match
in kind, function and origin. An entry precondition failure on a proved
in-domain input violates `OnDomain`. An out-of-domain trap, an inferred
guard failure or a value outside the representation proves no violation.

### Structured counterexamples

[OCV3](../oath/view_counter.blood) uses the same three length-delimited
parts and trailing SHA-256 as OCV2, with magic `OCV3`, a 16,384-byte
header limit and the same 4,194,304-byte record limit. The header contains,
in order:

1. Oath hash and implementation digest, result type, observation, then an
   optional `(function, optional origin)` for the failed callee requirement.
   The trap observation itself records the blame site.
2. The argument count (1–64), followed by each type and value in order.
   Tags 0 and 1 denote `u32` and `u64` words; tag 2 denotes `[u32]`;
   tag 3 carries the `u32` dimension of `[u32;N]`. A sequence value
   contains a count and that many `u32` elements. The static length must
   match. The decoder checks all tags, counts, ranges and canonical
   varints against the requested signature before allocating the sequences.

The graph proves `safe(x)` for a trap. A mismatching result requires
`safe(x) ∧ condition(x)` and `function(x) == expected`. Disagreement
alone then contradicts exactness, independently of the upper bound.
Replay reconstructs the pointwise statements and checks the graph, executes
the selected closure and reproduces the header. The [Lean reader](../lean/Checks/Counter.lean)
compares the point and observation to independent inputs. Only the linked
Blood verifier reconstructs the source and image binding.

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

### Simultaneous substitution

The checker can implement successive β steps or dependent applications
by traversing the remaining body once. It collects actual arguments only
along the callee of an application. It can defer a substitution across
another visible λ (for reduction) or Π (for synthesis). It instantiates
each Π domain with the preceding arguments **before** checking the next
argument, including arguments the function ignores. It applies the pending
substitution before any other head computation or return to the caller.
Partial applications therefore yield the instantiated binder and its body.

For arguments `a₁ … aₖ` in application order, let `c` count the binders
crossed inside the term. In a binder's domain `c` stays fixed; in its
body it increases by one. Rewrite a local index `i` as follows:

| Index | Result |
|---|---|
| `i < c` | Keep `i` (bound locally). |
| `c ≤ i < c + k` | Use `aₖ` at `i = c`, then `aₖ₋₁`, down to `a₁`. Lift the selected term by `c`. |
| `i ≥ c + k` | Lower `i` by `k`. |

Every argument is already in the caller's context. A replacement is
never itself a target of the pending substitution: `((λ x. λ y. x) #0) z`
returns the caller's `#0`. Global slots do not move. The traversal and
any necessary lifts consume the same fuel as the surrounding judgment.
The [implementation](core/convert.blood) keeps only a temporary list of
node indices. Its length is bounded by the application depth, independently
of the six-argument limit on primitive computation rules.

### Standalone term checking

`oath.core.check` takes a statement table and a proof table in memory.
Each reference must point to an earlier node in its own table. The last node is the root.
Starting in the empty context, the checker verifies that the statement is
a type, synthesizes the proof's type and checks conversion to the statement.

Each input table admits at most 8,192 nodes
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
proof is consumed from the certificate for each theorem in order. The current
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
OCS and OCP have independent decoders; trailing bytes, nonminimal integer
encodings, unknown tags and excessive lengths fail. Labels are unique
ASCII identifiers matching `[A-Za-z_][A-Za-z_0-9]{0,63}`; global references
always use slot numbers. Digests serve identification and error detection.
Replay type-checks every declaration regardless of who produced either file.
Consumers must establish that their chosen OCS expresses the intended claims.

Module limits are 512 declarations, 64 bytes per nonempty unique name, 32,768
nodes across statements, definitions and proofs, 8,192 per table, 512 KiB
per file, 65,536 arena nodes, depth 128 and two million traversal/reduction
fuel units. Source parsing, elaboration and pretty-printing have additional
limits. None of these restricts the length quantified by a theorem.

The encoder, decoder and checker charge proof tables against the space
remaining **after** statements and definitions. At most 11 bytes per node
(one tag and two five-byte `u32`s) gives conservative maxima of 396,294
bytes for OCS and 361,542 for OCP, including framing. These bounds even
allow out-of-range references, which the checker will reject. In a standalone
module, the signature plus a fully transparent prefix leaves over 24,576
arena nodes for scratch. One substitution into a shared term can nevertheless
expand past that space. The arena limit then refuses conversion regardless
of fuel.

### Checked imports

[`check_graph`](core/graph.blood) takes a nonempty sequence of modules,
each with an ordered list of direct dependencies and its own proof stream.
The last module is the root. Visit direct dependencies from left to right,
skip already visited modules and emit each module after its dependencies
(depth-first postorder). This traversal from the root must reproduce the
entire input sequence. Every edge must point strictly backwards. Duplicate
edges from one module, duplicate modules, empty modules, cycles, unreachable
modules and other topological orders are refused. Within the core a module
is identified structurally by its ordered dependencies and local
specification. Names must be unique within each module.

Each module numbers globals from zero in **its own** postorder. Imported
declarations come first, then local declarations in source order. The
checker computes that postorder by concatenating its direct dependencies'
postorders, keeping the first occurrence of each module, then appending
the module itself. Let `start(M)` count the declarations before `M` in
the root's postorder. A reference to declaration `j` of `M` relocates to
`start(M) + j`. No relocation map comes from either file.

For example, `B` and `C` import `A`, `D` imports `[B,C]`, `E` imports
`[C,B]`, and the root imports `[D,E]`. With one declaration each before
`E`, the physical order starts `A,B,C,D,E`. The imports of `E` are
`A,C,B`, so their local indices `0,1,2` map to `0,2,1`. Its first local
declaration maps to `4`. No index in `E` can select `D` at `3`.

[Loading](core/check.blood) checks every `Global` in every statement,
definition and proof, including unused nodes. The index must have a
translation and the translated slot must already have been checked.
This second test excludes the current and later local declarations.
Local de Bruijn indices and table-relative child edges keep their meaning.
The checker visits each module once, extending a single environment.
Each module must supply exactly its own theorem witnesses.

#### Graph framing

The [graph codec](../proof/graph.blood) runs outside `oath.core`. Let
`U(n)` be minimal unsigned LEB128, `L(x) = U(byte_length(x)) || x`, and
`H(tag, context, frame) = SHA256(L(tag) || L(context) || L(frame))`.
Tags are ASCII. All IDs and bare digests occupy 32 raw bytes. `deps` is
the concatenation of the `k` direct dependency IDs in order.

```text
module_id = H("oath.module.v1", deps, OCS1)
proof_id  = H("oath.proof.v1", module_id, OCP1)

OGS1 = "OGS" || 0x01 || U(n)
       || n records (module_id || U(k) || deps || L(OCS1))
       || root_module_id
OGP1 = "OGP" || 0x01 || SHA256(OGS1) || U(n)
       || n records (module_id || L(OCP1) || proof_id)
```

The consumer reconstructs or pins the complete OGS, including its root.
The decoder requires unique recomputed module IDs, earlier dependencies,
the final module's ID as root and one matching OGP record per module in
the same order. It verifies the graph digest, each proof ID, the local
OCP checksum and its local OCS digest. Both files and every nested frame
must end exactly. A local OCS/OCP pair uses the unchanged standalone
encoding; interpreting its globals can require the surrounding graph.

Changing a label, statement, transparent value or dependency order changes
the module identity and hence the identities of its dependents. Paths
and opaque witnesses are absent from OGS. Replacing an opaque proof
changes its certificate while preserving the specification. **Opacity only
restricts conversion.** A theorem of type `Nat` can have witness `0` or
`1`. A transparent function returning that theorem can reduce to the
opaque slot; neither numeral is exposed. The graph digest identifies all
the chosen syntax, including auxiliary declarations. The consumer uses
a [separate Oath hash](../docs/FROZEN.md#what-identifies-the-result)
to authorize the domain and function independently of those auxiliaries.

#### Graph limits

| Resource | Per module | Whole graph |
|---|---:|---:|
| Modules, direct dependency edges, longest path including root | N/A | 32, 128, 16 |
| Encoded bytes | 512 KiB per OCS or OCP | 4 MiB for OGS and OGP together |
| Declarations | 512 | 4,096 |
| Serialized nodes, including proofs | 32,768 | 262,144 |
| Checking fuel | 2,000,000 | 16,000,000 |
| Live Blood arena nodes | 65,536 | 65,536 shared |

The 8,192-node table bound and traversal depth `< 128` still apply.
The decoder bounds lengths before reading tables and passes the remaining
declaration and node budgets to each local decoder. The checker recomputes
the syntax counts.

The byte limits protect the readers even on malformed inputs. The syntax
limits imply a smaller maximum: allow 11 bytes per node, 72 overhead bytes
per declaration including its proof table length, 179 per module for
headers, lengths and IDs, 32 per edge and 74 for the two outer headers and
root. This gives at most 3,188,394 bytes combined. The [boundary tests](../lean/Checks/Graph.lean)
use padding to reach 512 KiB per frame and 4 MiB per pair. At the limit
the decoder sees trailing bytes; one byte over, the size check refuses
the input first.

Each module receives `min(2,000,000, remaining fuel)`;
only unused allowance returns to the graph balance. Repeated unfolding
of a shared transparent definition still costs fuel. `conversion_fuel`
counts all non-synthesis ticks, including substitution, head reduction
and equality checks. The arena includes the signature, all retained
types and transparent bodies, the current proof and checking scratch.
Dropping scratch or an opaque body frees space without restoring fuel.
The arena limit counts term nodes, not total process memory.

## Independent soundness proofs

The [Lean model](../lean/README.md) proves confluence, typed preservation
and consistency for the empty environment and each valid extension. An
opaque slot has a checked witness for the consistency proof and remains
stuck in conversion. [`checkModule_sound`](../lean/Oath/Module.lean)
establishes that acceptance of bounded tables implies the ordered
derivation above. [`checkGraph_sound`](../lean/Oath/Graph.lean) establishes
admissibility, local table validity and an ordinary derivation of the
relocated declarations from the empty prefix. Neither theorem establishes
completeness on refusal.

The [default independent run](../lean/README.md#certification-coverage)
exports the universal soundness and BIR adequacy theorems, the mismatch
refusals and small bounded reductions for `nanoda`. The compiled Lean
checker reads every distributed pair independently. It also checks the
pointwise graphs inside OCV2 and OCV3; a separate validator relates the checked
statements to the selected serialized BIR.

With `--full-artifacts`, [kernel replay](../lean/KernelReplay.lean)
additionally proves acceptance and
derivability of eleven concrete standalone modules, the six-module
`unsigned` graph and the four-module `double` graph by ordinary Lean
kernel reduction. [Loop replay](../lean/LoopReplay.lean) checks a twelfth
module, `countdown`, and the `repeated` and `equiv` graphs.
[CallContract](../lean/CallContract.lean) checks the thirteenth module,
`recede`. [CallReplay](../lean/CallReplay.lean) and [PairReplay](../lean/PairReplay.lean)
check the `bisect`, `split` and `bisect-split` graphs.
[ViewReplay](../lean/ViewReplay.lean) checks the three-segment immutable
library used in linked proofs. [WordReplay](../lean/WordReplay.lean)
closes the eight word refusals on their literal BIR fixtures.
The concrete prime programs, slice callers
and slice comparisons receive compiled validation. Both
[segmented table expansion](../lean/Oath/Segments.lean) and
[segmented synthesis](../lean/Oath/Chunks.lean) recover the original
checker result with its exact remaining fuel.

For the [scalar BIR checks](../lean/README.md#scalar-bir-adequacy), Lean
additionally reduces its own v31 decoder on literal envelopes. The
ordered derivation supplies the meaning of the pinned definitions and
the two checked theorems. Agreement with the independently reconstructed
statements gives finite, unique machine executions for the selected
inputs. For [substitution](../lean/Oath/BIR/Equiv.lean), the derivation
also supplies two independent bounds, both admissions and the final
equality. The [loop comparison](../lean/LoopSemantics.lean) counts header
visits; the [recursive comparison](../lean/CallSemantics.lean) bounds
call depth. These are consequences of the existing rules.
Certificate byte decoding, file identification, source binding, agreement
with Blood's implementation and exact work accounting remain separate
obligations.
