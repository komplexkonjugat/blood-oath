# Blood Oath offline checks

Run these commands from the extracted `blood-oath/` directory. Keep the
binary together with its `bin/std-store-oath`. No network access, separate
Blood installation or Lean installation is required. `--version --json` should
report Blood Oath `0.2.3`, Blood `0.0.22` and BIR version `31`. Regenerate
linked proofs and caches when changing compiler images.

```sh
sha256sum -c proofs/SHA256SUMS proofs/LINKED.sha256 proofs/GRAPHS.sha256
bin/blood-oath --version --json
bin/blood-oath replay examples example.midpoint proofs/midpoint.ocp --dump
bin/blood-oath replay examples example.midpoint_u32 proofs/midpoint_u32.ocp --dump
bin/blood-oath replay examples example.first proofs/first.ocp --dump
bin/blood-oath proof check math/foundations.proof
bin/blood-oath proof replay math/index.proof proofs/index.ocp
bin/blood-oath proof replay proofs/index.ocs proofs/index.ocp --json
bin/blood-oath proof replay math/combined.proof proofs/combined.ogp --dag
bin/blood-oath proof replay proofs/combined.ogs proofs/combined.ogp --dag --json
```

The first three replays link the functions again and reconstruct their
statements. Both midpoints admit exactly `lo < hi` and return the floor
average in `[lo, hi)`. The `u32` claim classifies all 2⁶⁴ input pairs.
`first` returns the first true position, or 8 if all flags are false.
The dumps show all linked obligations after the indicated library prefix.
Use `--json` without `--dump` to reproduce the reports in `midpoint.json`,
`midpoint_u32.json` and `first.json`.

To see a counterexample, run the following commands separately. Both
should exit **1** and identify the overflowing addition in `example.naive`.
Exit **2** means the result is inconclusive or the invocation was invalid.

```sh
bin/blood-oath prove examples example.naive --out naive.ocv
bin/blood-oath replay examples example.naive naive.ocv
```

In `math/index.proof`, `lookup_build_index` states that a binary range
lookup on a stable sorted index recovers every matching original record
in input order. `lookup_insertion` uses the other sorting implementation.
For a concrete example see `math/examples.proof`. To inspect checking costs:

```sh
bin/blood-oath proof bench math/index.proof
```

`proofs/SHA256SUMS` covers the 18 mathematical specification (`.ocs`) and
evidence (`.ocp`) pairs, including the arithmetic and iteration libraries.
The three `counter_*` modules prove that specific defective implementations
fail their specifications. `math/rejected/append_length.proof` should
fail checking with exit 1. `proofs/LINKED.sha256` covers the three pairs
bound to this compiler image, store, sources and linked intermediate code.

`proofs/GRAPHS.sha256` covers five additional modular pairs (`.ogs`, `.ogp`):
`unsigned`, `mergesort`, `index`, `examples` and `combined`. Use `--dag`
for these pairs. The combined example imports both the search and execution
libraries, including two distinct declarations each named `Run`, `Fits`
and `done`. Check it with `bin/blood-oath proof bench math/combined.proof --dag`.
Replay from source reconstructs the ordered imports, statements and
transparent definitions. Raw replay needs an independently selected `.ogs`
and checks every reachable module once, starting from the fixed signature.

Review the definitions and claims in the source you intend to rely on.
`proof replay` with source skips theorem bodies. With an independently
chosen `.ocs`, it needs just the executable, that file and the matching
`.ocp`. The checksum list detects changed files; it cannot establish that
the claims match your intent or that the executable is trustworthy.

For example, `bin/blood-oath proof replay proofs/midpoint.ocs proofs/midpoint.ocp`
checks just the supplied core statements. Use `replay examples ...` above to
also establish their binding to the selected function. Both routes check
the whole module from scratch in `oath.core`. The source guarantee relies
on faithful compilation and translation of the linked intermediate code.
Native code generation remains outside the proof.
