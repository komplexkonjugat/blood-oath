# Blood Oath offline checks

Run these commands from the extracted `blood-oath/` directory. The binary
and its `bin/std-store-oath` belong together. No package download or local
Blood installation is required.

```sh
sha256sum -c proofs/SHA256SUMS
bin/blood-oath proof check math/foundations.proof
bin/blood-oath proof replay math/index.proof proofs/index.ocp
bin/blood-oath proof replay proofs/index.ocs proofs/index.ocp --json
bin/blood-oath replay examples example.midpoint midpoint.oath --json
```

In `math/index.proof`, `lookup_build_index` states that a binary range
lookup on a stable sorted index recovers every matching original record
in input order. `lookup_insertion` uses the other sorting implementation.
For a concrete example see `math/examples.proof`. To inspect checking costs:

```sh
bin/blood-oath proof bench math/index.proof
```

The `proofs/` directory contains separate specifications (`.ocs`) and
evidence (`.ocp`) for foundations, paths, sorting, ties, search, access,
probes, index, examples and the three `counter_*` modules. Each counterexample
module proves that specific defective code fails its specification. The
separate `math/rejected/append_length.proof` should fail checking with exit 1.

Review the definitions and claims in the source you intend to rely on.
`proof replay` with source skips theorem bodies. With an independently
chosen `.ocs`, it needs just the executable, that file and the matching
`.ocp`. The checksum list detects changed files; it cannot establish that
the claims match your intent or that the executable is trustworthy.

Mathematical proofs cover the pure definitions in `.proof` files. The
midpoint evidence separately checks linked Blood intermediate code for the
finite input domain. Neither result verifies native code generation.
