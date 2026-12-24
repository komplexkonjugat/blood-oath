# Blood Oath 0.2.0 measurements

The [u32 midpoint](goals/midpoint_u32.txt) covers 2⁶⁴ input pairs. Its
proof uses **7,947 nodes and 275,765 Blood fuel units**. Median replay
took **1.96 ms** against the supplied core statements and **375 ms**
starting from Blood source. The latter also rebuilds the linked program
and checks that the proof addresses that exact program. The
[index](../math/index.proof) took **8.93 ms** and **10.97 ms** respectively.
These are verification costs. The [comparison bound](PROOFS.md#reading-the-binary-search-and-index-proofs)
inside the search theorem counts pivot tests on a mathematical input.

## Reproduce the measurements

The measured implementation is `8dd28ec26b726cc4dbc85efeda276e8da0548c2a`.
Host: Linux x86-64, AMD Ryzen 9 9950X3D (16 cores, 32 threads), Blood
0.0.19, Clang and LLD 21.1.8. The verifier used the release profile.
From the repository root with the [native prerequisites](../README.md#get-started):

```sh
blood run integration/verify.blood
```

The [driver](../integration/verify.blood) builds and unpacks the archive,
checks the release proofs, runs lint and both test engines, then records
**105 samples**. To repeat only the measurements after the distribution
build, run these two commands in order:

```sh
blood run integration/bench.blood
blood run integration/replay.blood
```

The tables below use that separate run, with verdict caching disabled and
no other builds running. Each workload gets one unrecorded warm-up and
seven new processes. Each column gives its own median. Fresh processes
can still benefit from the OS file cache. The [Blood workflow](../.github/workflows/verify.yml)
saves `build/{bench,replay}.jsonl`, both `.md` summaries and `build/goals/`.
The raw files use nanoseconds and bytes. Times, heap and resident memory
are observations; CI gates the repeatable work counts and file sizes.

## Whole-process replay

The [runner](../integration/replay.blood) records 56 samples: four modules,
two modes, seven repetitions. It starts the release executable with only
`PATH=/nonexistent` in its environment, writes JSON to a file and stops the
clock when `wait4` reaps that child. It then compares the output byte for
byte with the successful warm-up. Proof production, zero-budget cache
checks, goal comparison and regeneration of the packaged pairs happen
outside the timer.

| Module | Input | Median ms | Range ms | Peak RSS MiB | GNU time RSS MiB |
|---|---|---:|---:|---:|---:|
| [midpoint](goals/midpoint.txt) | OCS | 1.837 | 1.755–6.615 | 9.56 | 9.51 |
| midpoint | source | 373.240 | 368.562–379.937 | 317.14 | 317.89 |
| [midpoint_u32](goals/midpoint_u32.txt) | OCS | 1.961 | 1.774–6.271 | 9.61 | 9.62 |
| midpoint_u32 | source | 375.338 | 362.642–378.287 | 317.62 | 314.86 |
| [first](goals/first.txt) | OCS | 2.002 | 1.936–2.491 | 9.63 | 9.50 |
| first | source | 374.544 | 366.024–378.104 | 317.79 | 317.68 |
| [index](../math/index.proof) | OCS | 8.932 | 8.676–10.184 | 10.17 | 10.19 |
| index | source | 10.970 | 10.635–11.317 | 12.95 | 12.85 |

- **OCS:** `proof replay FILE.ocs FILE.ocp` reads both files and checks
  the complete ordered module against the chosen specification.
- **Linked source:** `replay examples example.NAME FILE.ocp` also runs
  Blood's frontend and linker, reconstructs the specification from BIR,
  checks the program binding and evaluates the admission witness.
- **Index source:** `proof replay math/index.proof FILE.ocp` reconstructs
  the mathematical statements and definitions, skipping theorem bodies.

The RSS column uses Blood's `std.perf.wait4_rusage`. Linux can include
memory inherited before `exec`, which can raise the apparent peak for a
small child. The last column is a separate cross-check with a smaller
launcher: one warm-up and seven runs of the same commands with
`/usr/bin/time -f '%e %M'`, converting KiB to MiB. Those extra observations
are outside the 105 samples. For example:

```sh
env -i PATH=/nonexistent /usr/bin/time -f '%e %M' build/bin/blood-oath \
  replay examples example.midpoint_u32 build/bin/proofs/midpoint_u32.ocp --json
```

## Mathematical proof phases

The [phase runner](../integration/bench.blood) records 49 samples across
seven mathematical sources. Each row includes the entire import closure;
the rows overlap. Run `build/bin/blood-oath proof bench math/index.proof --json`
to inspect one report.

| Module | Elaborate ms | Check ms | Encode ms | Replay ms | Heap MiB | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|---:|
| foundations | 0.440 | 0.250 | 0.023 | 0.250 | 1.00 | 10.10 |
| paths | 0.201 | 0.071 | 0.011 | 0.068 | 0.43 | 9.27 |
| sorting | 4.064 | 3.071 | 0.133 | 2.989 | 10.43 | 11.95 |
| search | 5.495 | 4.013 | 0.172 | 4.164 | 14.26 | 12.57 |
| access | 6.784 | 5.025 | 0.199 | 5.200 | 18.24 | 12.96 |
| index | 9.463 | 7.409 | 0.264 | 7.740 | 22.56 | 13.50 |
| counter_index | 9.913 | 7.993 | 0.269 | 8.233 | 22.85 | 13.74 |

The [CLI](../proofcli/main.blood#L94-L146) reads source files before
starting the clock. Elaboration includes tokenization, parsing, type-directed
construction and export of term graphs. Check starts an empty kernel.
Encode constructs OCP, including the OCS digest and the evidence checksum.
Replay decodes that evidence against the in-memory specification and
rechecks the whole module in another empty kernel. The times exclude CLI
startup, file I/O and final report formatting.

Heap counts bytes allocated on the measuring thread during all four
phases, even if subsequently freed. RSS is the process high-water mark
sampled after replay. It includes code, runtime, input and other resident
pages. The CLI reports `null` where the OS counter is unavailable.

## Repeatable costs

These are the 21 distributed pairs. Nodes count the statement, transparent
definition and proof tables. Peak counts live Blood arena nodes, including
temporary terms. The checker discards opaque proof bodies after each
declaration. OCS and OCP sizes include framing. For the other mathematical
modules outside the seven timed rows, the counts come from individual
`proof bench` reports. Blood checking and replay agreed on fuel and peak
nodes. Lean uses its own traversal and reduction accounting; its column
is the minimum successful fuel in the [independent tests](../lean/Tests.lean#L128-L146).

| Module | Declarations | Proofs | Nodes | Blood fuel | Peak nodes | OCS B | OCP B | Lean fuel |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| midpoint | 128 | 83 | 7,803 | 271,253 | 6,968 | 7,948 | 15,218 | 281,091 |
| midpoint_u32 | 128 | 83 | 7,947 | 275,765 | 6,968 | 8,298 | 15,362 | 285,939 |
| first | 150 | 95 | 9,140 | 307,156 | 4,373 | 9,457 | 17,731 | 318,564 |
| bridge | 125 | 80 | 7,140 | 246,694 | 3,732 | 7,070 | 14,005 | 256,188 |
| iteration | 146 | 92 | 8,516 | 283,957 | 3,732 | 8,829 | 16,299 | 294,601 |
| flags | 4 | 3 | 142 | 1,872 | 345 | 296 | 198 | 1,966 |
| halves | 50 | 34 | 2,410 | 63,236 | 1,364 | 2,420 | 4,692 | 65,390 |
| unsigned | 82 | 54 | 4,846 | 197,785 | 3,732 | 4,481 | 9,913 | 206,203 |
| execution | 114 | 71 | 6,281 | 225,532 | 3,732 | 6,161 | 12,451 | 234,549 |
| foundations | 15 | 9 | 1,261 | 43,231 | 3,213 | 1,380 | 2,446 | 43,533 |
| paths | 5 | 3 | 445 | 11,803 | 1,386 | 573 | 799 | 11,895 |
| sorting | 143 | 89 | 13,904 | 668,047 | 12,283 | 13,181 | 31,029 | 672,637 |
| ties | 148 | 92 | 14,016 | 684,167 | 12,283 | 13,427 | 31,149 | 688,797 |
| search | 204 | 121 | 17,813 | 947,986 | 23,772 | 17,642 | 37,880 | 962,257 |
| access | 221 | 134 | 20,782 | 1,229,857 | 23,772 | 19,478 | 46,136 | 1,248,927 |
| probes | 228 | 139 | 20,964 | 1,324,766 | 23,772 | 19,863 | 46,355 | 1,343,872 |
| index | 282 | 169 | 28,595 | 1,801,226 | 27,062 | 27,160 | 64,474 | 1,825,012 |
| examples | 291 | 173 | 28,959 | 1,827,180 | 27,062 | 27,751 | 65,022 | 1,851,395 |
| counter_sorts | 180 | 105 | 14,945 | 747,727 | 12,283 | 15,507 | 32,130 | 752,961 |
| counter_search | 262 | 157 | 21,843 | 1,572,187 | 23,772 | 21,953 | 47,257 | 1,592,210 |
| counter_index | 289 | 171 | 28,811 | 1,934,331 | 27,062 | 27,617 | 64,704 | 1,958,359 |

The `midpoint` row here is the **linked u8 function**. The mathematical
source `math/midpoint.proof` belongs to the search library. The exported
`bridge` and `iteration` prefixes are already included in the applicable
linked rows. Each check starts from the fixed signature.

| Mathematical elaboration | Fuel | Peak nodes |
|---|---:|---:|
| foundations | 27,371 | 3,038 |
| paths | 4,145 | 1,622 |
| sorting | 467,625 | 12,872 |
| search | 796,828 | 28,627 |
| access | 1,015,315 | 28,627 |
| index | 1,469,164 | 31,043 |
| counter_index | 1,602,082 | 31,043 |

## Lean and nanoda

The [pinned Lean 4.37.1 driver](../lean/Verify.lean) ran from `lean/`
after extraction of the archive:

```sh
/usr/bin/time -f 'elapsed=%e maxrss=%M' lean --run Verify.lean --external \
  ../build/blood-oath/proofs ../build/bin/blood-oath
```

| Invocation | Wall seconds | Peak RSS KiB |
|---|---:|---:|
| Full clean `Verify.lean --external` | 247.38 | 5,151,788 |
| Separate `lake env leanexport` for the same roots | 0.78 | 1,754,456 |
| Separate `nanoda_bin` on that export | 121.51 | 1,482,284 |

These are individual GNU `time` observations. The first includes
`lake clean`, compilation, the audit of 1,187 declarations, 21 standalone
replays, refusal tests, 1,218 CLI comparisons, ten Lean kernel acceptance
proofs, export and both nanoda runs. The other rows repeat export and
positive checking in isolation. For a command with children, GNU `time`
reports the largest individual RSS high-water mark.

The [external check](../lean/External.lean) used nanoda 0.4.31, one thread
and a 256 MiB stack. The separate export contained 25,451,641 bytes.
Nanoda checked **61 theorem roots and their dependencies**, 3,764
declarations in total. The only allowed axioms were `propext`,
`Classical.choice` and `Quot.sound`. The driver's negative control removed
`Classical.choice` and required nanoda to reject the export.

For comparison, these are **standalone Lean CLI** medians for the raw
OCS/OCP pairs, outside the two Blood runners. Each invocation ran
`.lake/build/bin/oath-replay FILE.ocs FILE.ocp` with `PATH=/nonexistent`.
Wall time used a monotonic clock from process creation through `wait4`.
RSS used a separate GNU `time` pass because all four direct `wait4`
medians hit the launcher's 15,012 KiB floor. Each pass used one warm-up
and seven fresh processes per pair.

| Module | Wall ms | Peak RSS MiB |
|---|---:|---:|
| midpoint | 9.667 | 12.32 |
| midpoint_u32 | 7.821 | 12.25 |
| first | 8.865 | 12.21 |
| index | 39.028 | 14.23 |

The executable checks decoded statements. The [kernel reductions](../lean/README.md#real-proofs-by-lean-kernel-reduction)
also prove acceptance and derivability of literal tables for the three
linked modules and seven mathematical modules. `index` is covered by
executable replay. Neither check reconstructs the Blood source binding.

## Release build

Two checkouts with separate homes, stock Blood installations and build
databases produced a byte-identical **123,127,935-byte** archive with 153
members using GNU tar 1.35 and gzip 1.14. Both checked the archive and
the [mathematical and linked manifests](PROGRESS.md#reproduction).
The full Blood driver took 176.42 s with 7,015,036 KiB peak RSS on a
checkout with a populated build database and uncached test verdicts.

| File in this build | SHA-256 |
|---|---|
| `blood-oath-0.2.0-blood-0.0.19-x86_64-unknown-linux-gnu.tar.gz` | `d77d1211cdfbbf58a49611fa8c8257af533b284cc220f593386991a4f2caaa82` |
| `bin/blood-oath` | `3bc4e84ffda38bf10b8d0b4182852fba3bba09320a7d3f215f2c9f1c4c746200` |
| `proofs/SHA256SUMS` | `02a3b4a6c210d0b7f0dd3d8bdf9ec5cf9e746a426454dad38a6fa33758a146e3` |
| `proofs/LINKED.sha256` | `168c363a97db2e9342b530a52c2c2fd8667a3b4bf473760b9a56bc266669779f` |

The [mathematical hashes](../integration/proofs.sha256) are pinned in
the repository. The other digests identify this local build. The linked
subjects bind the compiler image and sealed standard library. Other builds
may therefore produce different labels and checksums for the same goals.

## Failure boundaries

- The [replay regression limits](../integration/replay.blood#L12-L23)
  for either midpoint are 8,400 nodes, 290,000 fuel, 7,400 peak nodes,
  8,800 OCS bytes and 16,200 OCP bytes. For `first` they are 9,600,
  323,000, 4,600, 10,000 and 18,700. For `index` they are 30,000,
  1,890,000, 28,400, 28,500 and 67,700. The
  [phase gates](../integration/bench.blood#L19-L46) also enforce separate
  elaboration limits, including 1,540,000 fuel and 32,600 peak nodes for
  `index`.
- The [kernel limits](../kernel/RULES.md#ordered-modules) apply independently.
  At 1,934,331 Blood fuel, `counter_index` leaves just 65,669 of two
  million units. The [mixed framing test](../lean/Checks/Framing.lean#L66-L76)
  fits five statements, one definition and 32,762 proof nodes exactly.
  A single extra node fails even though each table still fits individually.
- Every Lean pair passed at its measured fuel and failed one tick below it.
  The standalone CLI rejected all 21 at zero and treated a request for
  2,000,001 as a usage error. The 13 incorrect claims with fresh checksums
  failed type conversion with fuel left.
- During development, reducing an entire midpoint at once exceeded
  Lean's 8 GiB limit. The [segmented proof](../lean/Oath/Segments.lean)
  passes the exact environment and remaining fuel across boundaries,
  then checks the whole-module bounds. The scan also shares a transparent
  `u64_bits` definition to avoid repeated expansion of the numeral 64.
  The final reduction ran with `-M 8192 -j 1`. Blood limits are unchanged.
- In the optional [Boolean producer](../prover/README.md#measured-limits),
  parity 6 and three-bit addition passed. Parity 7 and four-bit addition
  exhausted module fuel at the safety theorem. The larger cases run in
  native tests because the Blood VM has a separate 64 MiB allocation cap.
- A resource refusal leaves the program claim open. To establish a
  [counterexample](BRIDGE.md#failure-and-trust), Blood must confirm the
  predicted trap and site within 100,000 evaluator steps.
