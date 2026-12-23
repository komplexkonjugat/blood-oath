# Independent certification of `oath.core`

Lean 4.37.1, with only the libraries shipped with Lean. From this directory:

```sh
lake build
lake env lean Audit.lean
lake exe oath-tests
lake exe oath-replay /path/to/paths.ocs /path/to/paths.ocp
```

The verifier takes an independently selected statement file and a proof file.
Exit 0 means the decoded module passed `checkModule`; 1 means rejection;
2 means a usage or file error. `--fuel N` after the two paths sets the
shared gas budget (default 2,000,000). Zero always refuses. No invocation
of Blood, external hash program or proof server is required.

## What is proved

- [Syntax](Oath/Syntax.lean) fixes the 25 signatures. Local indices are
  relative to binders and global slots absolute. Universes are indexed by
  naturals; the wire format permits explicit levels 0–31, so `U 31 : U 32`.
- [Reduction](Oath/Reduction.lean) and [conversion](Oath/Conversion.lean)
  give parallel β/ι/δ a diamond and prove confluence, separation of rigid
  heads and injectivity. There is no η or equality reflection.
- [Typing](Oath/Typing.lean) takes the synthesized type modulo conversion.
  A declaration additionally checks formation of the specified type.
  [Preservation](Oath/Preservation.lean) recovers the parameters and
  indices omitted by the reducer via typed inversion, including the
  dependent second projection and based path induction.
- [Consistency](Oath/Consistency.lean) uses a unary logical relation on
  syntax. [Codes](Oath/Universe.lean) interpret each universe using only
  earlier levels. [Primitive realizability](Oath/Primitives.lean) covers
  the entire fixed signature. Each semantic extension can interpret even
  an opaque theorem by its checked witness; syntactic conversion can
  unfold only definitions. No derivable prefix has a closed inhabitant of
  `Id Bool True False`.
- [Checking](Oath/Module.lean) expands bounded acyclic tables, checks each
  occurrence in context, starts with an empty environment and consumes
  exactly one proof per opaque declaration. Successful operations carry
  erased derivations. `checkModule_sound fuel m proofs` proves that a
  `true` result implies `ModuleDerivable m proofs`. [The corollary](Oath.lean)
  supplies a consistent environment for the exact module.

`Audit.lean` prints the headline dependencies and fails on any axiom outside
`propext`, `Classical.choice` and `Quot.sound`. [Examples](Oath/Examples.lean)
include both kernel-computed acceptance and failed unfolding of an opaque
theorem. The definitions and proof use neither a native evaluation oracle
nor an added axiom.

## Cross-checks

Given a distribution's unpacked `proofs` directory:

```sh
export OATH_PROOFS=/path/to/blood-oath/proofs
lake exe oath-tests "$OATH_PROOFS"
lake env lean -s 65536 KernelReplay.lean
# Optionally send the very same files to the Blood checker too:
lake exe oath-tests "$OATH_PROOFS" /path/to/bin/blood-oath
```

The tests exercise the real mathematical modules and re-encode each pair
byte-for-byte. The three `counter_*` pairs contain valid refutations. The
test appends 13 mistaken claims one at a time, cites each earlier observation
as its proposed proof, recomputes both SHA-256 values and requires rejection
after decoding. Each conversion must also return a mismatch with gas left.
`KernelReplay.lean` reifies the decoded `paths` module as literal syntax and
proves its acceptance by ordinary kernel reduction. The CI job independently
compares the release files to [their pinned digests](../integration/proofs.sha256).

## Boundary

The mathematical results concern syntax. File identification, byte decoding,
SHA-256 and the reification step lie outside those proofs. Running the CLI
also relies on the Lean compiler and runtime. The Lean algorithm uses its
own gas counter and recursion bounds. It proves sound acceptance without a
claim of conversion completeness, identical resource refusals, correctness
of Blood arena operations or implementation equivalence. The user must
establish that the selected statements express the intended property.
This project does not formalize the Blood compiler, BIR extraction,
execution, or native semantics. The ordinary Blood build has no Lean dependency.
