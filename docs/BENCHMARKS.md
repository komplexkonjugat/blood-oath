# Blood Oath 0.2.3 measurements

The [counter_index](../math/counter_index.proof) module took nearly the
entire two-million-tick budget in 0.2.2. With [simultaneous substitution](../kernel/RULES.md#simultaneous-substitution),
**both checkers now finish below half the budget**. They check the same
28,811 nodes, including the complete imported library. The 27,617-byte
specification and 64,704-byte proof file are unchanged.

| `counter_index` | 0.2.2 | 0.2.3 | Reduction |
|---|---:|---:|---:|
| Blood checking and replay, fuel per check | 1,934,331 | 894,219 | 53.8% |
| Lean checking, ticks | 1,958,359 | 928,867 | 52.6% |
| Blood checker, peak live nodes | 27,062 | 15,163 | 44.0% |
| Elaboration, fuel | 1,602,082 | 758,823 | 52.6% |
| Elaboration, peak live nodes | 31,043 | 15,847 | 49.0% |
| Cumulative Blood allocations, bytes across four phases | 24,003,856 | 23,414,848 | 2.5% |

In [alternating runs of both releases](#comparison-with-022), the median
Blood check of `counter_index` fell from **7.630 to 3.411 ms**. Standalone
Lean replay, including process startup and file I/O, fell from **41.395
to 30.222 ms**. The [comparison bound](PROOFS.md#reading-the-binary-search-and-index-proofs)
inside the search theorem counts pivot tests on a mathematical input.

## Reproduce the measurements

The timing tables use the code in commit `543fd6191dddc3b7ed423e716bb4e3ccb8dd4d16`
(tree `ef1a1a4ac330366c9ad7ac88876f578e9a8cbe9a`). The [verification
report](PROGRESS.md#reproduction) gives the checks for comparing a later
documentation revision with the measured sources.
Record the exact commit and tree for a repeat run with `git log -1 --format='%H %T'`.

Host: Linux x86-64, AMD Ryzen 9 9950X3D (16 cores, 32 threads), Blood
0.0.22, Clang and LLD 21.1.8. The verifier used the release profile.
From a clean checkout with the [native prerequisites](../README.md#get-started),
set the same compiler and runtime worker counts:

```sh
export BLOOD_JOBS=6 BLOOD_THREADS=6 BLOOD_NO_VERDICT_CACHE=1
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
| [midpoint](goals/midpoint.txt) | OCS | 1.540 | 1.386–6.931 | 9.54 | 9.24 |
| midpoint | source | 393.348 | 388.477–399.351 | 361.80 | 360.98 |
| [midpoint_u32](goals/midpoint_u32.txt) | OCS | 1.467 | 1.329–6.681 | 9.43 | 9.21 |
| midpoint_u32 | source | 395.031 | 385.494–401.144 | 360.96 | 362.44 |
| [first](goals/first.txt) | OCS | 1.554 | 1.503–1.839 | 9.65 | 9.28 |
| first | source | 397.210 | 388.224–407.188 | 360.37 | 360.18 |
| [index](../math/index.proof) | OCS | 4.735 | 4.581–4.900 | 9.64 | 9.92 |
| index | source | 6.430 | 6.321–6.965 | 12.92 | 13.14 |

- **OCS:** `proof replay FILE.ocs FILE.ocp` reads both files and checks
  the complete ordered module against the chosen specification.
- **Linked source:** `replay examples example.NAME FILE.ocp` also runs
  Blood's frontend and linker, reconstructs the specification from BIR,
  checks the program binding and evaluates the admission witness.
- **Index source:** `proof replay math/index.proof FILE.ocp` reconstructs
  the mathematical statements and definitions, skipping theorem bodies.

The RSS column uses Blood's [`std.perf.wait4_rusage`](https://github.com/anomalyco/blood/blob/v0.0.22/std/perf.blood#L584-L614).
On Linux, [memory inherited before `exec`](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/drive/profile/measure.blood#L174-L189)
can raise the apparent peak for a small child. The last column is a
separate cross-check with a smaller launcher: one warm-up and seven runs
of the same commands with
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
| foundations | 0.349 | 0.127 | 0.021 | 0.125 | 0.89 | 10.89 |
| paths | 0.160 | 0.043 | 0.012 | 0.049 | 0.37 | 10.03 |
| sorting | 2.735 | 1.354 | 0.134 | 1.488 | 10.48 | 12.83 |
| search | 3.657 | 1.904 | 0.166 | 2.094 | 12.89 | 13.06 |
| access | 4.156 | 2.299 | 0.185 | 2.566 | 17.06 | 13.46 |
| index | 5.854 | 3.269 | 0.260 | 3.626 | 22.01 | 14.15 |
| counter_index | 6.447 | 3.384 | 0.256 | 3.671 | 22.33 | 14.34 |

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

### Where the savings came from

We recorded `proof bench` at each step of development using the release
build of the mathematical CLI. The steps are cumulative. Each row for
`counter_index` below reproduced the same specification digest, proof
size and module size. The first and last rows also matched the two
packaged verifiers on these counts.

| Step | Elaboration fuel | Check fuel | Elaboration peak | Check peak | Heap B |
|---|---:|---:|---:|---:|---:|
| 0.2.2 | 1,602,082 | 1,934,331 | 31,043 | 27,062 | 24,003,856 |
| General rewrite | 1,602,082 | 1,934,331 | 31,043 | 27,062 | 24,003,856 |
| Batch β | 954,473 | 1,326,800 | 22,879 | 25,977 | 23,852,428 |
| Also batch application | 824,113 | 894,219 | 18,480 | 15,163 | 23,786,876 |
| Also batch elaboration | 758,823 | 894,219 | 15,847 | 15,163 | 23,414,848 |

Generalizing the rewrite while passing a single argument preserved fuel
use. Contracting consecutive lambdas saved 607,531 checking ticks.
Instantiating dependent applications together saved another 432,581.
The elaborator calls the kernel during construction, so it benefited
from both changes. Batching its own applications and displayed β steps
then saved 65,290 more elaboration ticks.

### Comparison with 0.2.2

We also ran both release executables on **all 18 mathematical modules**
on this host. The baseline was `a2b13c4` (the same tree as `1f580e7e`).
For each module, warm up each version once, then run seven rounds,
alternating which version runs first. Run the Blood and Lean comparisons
separately. Give each process only `PATH=/nonexistent` and use identical
inputs. For Blood, run `proof bench math/NAME.proof --json` and read the
elaboration and checking times and four-phase heap count. For Lean,
time `oath-replay FILE.ocs FILE.ocp` from process creation to exit.
These medians come from a separate run from the phase and replay tables.

| Module | Elab ms 0.2.2 | 0.2.3 | Check ms 0.2.2 | 0.2.3 | Lean ms 0.2.2 | 0.2.3 | Heap B 0.2.2 | 0.2.3 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| foundations | 0.381 | 0.330 | 0.196 | 0.102 | 2.905 | 2.830 | 1,044,856 | 930,016 |
| paths | 0.173 | 0.153 | 0.059 | 0.035 | 2.015 | 1.942 | 447,468 | 383,124 |
| sorting | 3.535 | 2.649 | 2.705 | 1.310 | 15.916 | 12.347 | 10,957,544 | 10,992,432 |
| search | 5.234 | 3.663 | 3.735 | 1.910 | 22.487 | 18.193 | 14,970,832 | 13,519,640 |
| access | 6.466 | 4.220 | 4.834 | 2.381 | 28.100 | 22.372 | 19,148,196 | 17,891,500 |
| index | 9.018 | 5.971 | 6.987 | 3.305 | 39.687 | 29.219 | 23,688,432 | 23,077,376 |
| counter_index | 9.625 | 6.189 | 7.630 | 3.411 | 41.395 | 30.222 | 24,003,856 | 23,414,848 |
| examples | 9.348 | 5.951 | 7.219 | 3.280 | 40.089 | 29.800 | 23,876,952 | 23,277,608 |
| bridge | 1.540 | 1.424 | 0.966 | 0.585 | 7.407 | 6.645 | 5,783,160 | 5,921,168 |
| iteration | 1.861 | 1.700 | 1.124 | 0.684 | 8.586 | 7.303 | 6,544,780 | 6,712,964 |
| counter_search | 7.385 | 4.723 | 5.880 | 2.749 | 34.356 | 24.457 | 20,576,812 | 19,398,484 |
| counter_sorts | 3.936 | 3.000 | 2.954 | 1.428 | 17.132 | 13.252 | 11,694,048 | 11,759,464 |
| ties | 3.799 | 2.667 | 2.709 | 1.318 | 16.286 | 12.269 | 11,031,392 | 11,070,248 |
| probes | 6.545 | 4.464 | 5.095 | 2.447 | 29.142 | 21.899 | 19,453,652 | 18,215,964 |
| flags | 0.126 | 0.115 | 0.017 | 0.015 | 1.666 | 1.741 | 170,728 | 172,456 |
| halves | 0.575 | 0.537 | 0.272 | 0.189 | 3.273 | 3.352 | 1,811,396 | 1,877,380 |
| unsigned | 1.292 | 1.069 | 0.757 | 0.455 | 5.961 | 5.242 | 4,657,112 | 4,746,576 |
| execution | 1.443 | 1.217 | 0.872 | 0.546 | 6.881 | 6.069 | 5,364,000 | 5,479,416 |

Blood elaboration, checking and in-memory replay medians fell on all
18 modules. For `counter_index`, replay fell from 7.808 to 3.761 ms.
Standalone Lean replay was faster on 16 modules in this run. The two
increases, for `flags` and `halves`, were each under 0.08 ms.

Peak live checker nodes fell on all 18 modules. Cumulative allocations
fell on nine and rose on nine. The largest relative changes were a
14.4% decrease for `paths` and a 3.6% increase for `halves`. Counting
live terms alone misses the cost of temporary argument lists and other
allocations outside the arena.

## Repeatable costs

These are the 21 distributed pairs. Nodes count the statement, transparent
definition and proof tables. Peak counts live Blood arena nodes, including
temporary terms. The checker discards opaque proof bodies after each
declaration. OCS and OCP sizes include framing. For mathematical
modules outside the seven phase benchmarks, the counts come from individual
`proof bench` reports. Blood checking and replay agreed on fuel and peak
nodes. Lean uses its own traversal and reduction accounting; its column
is the minimum successful fuel in the [independent tests](../lean/Tests.lean#L128-L150).

| Module | Declarations | Proofs | Nodes | Blood fuel | Peak nodes | OCS B | OCP B | Lean fuel |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| midpoint | 128 | 83 | 7,803 | 148,308 | 2,895 | 7,948 | 15,218 | 159,716 |
| midpoint_u32 | 128 | 83 | 7,947 | 151,092 | 2,951 | 8,298 | 15,362 | 162,836 |
| first | 150 | 95 | 9,140 | 168,307 | 3,586 | 9,457 | 17,731 | 180,806 |
| bridge | 125 | 80 | 7,140 | 136,609 | 2,625 | 7,070 | 14,005 | 147,037 |
| iteration | 146 | 92 | 8,516 | 157,704 | 3,335 | 8,829 | 16,299 | 169,311 |
| flags | 4 | 3 | 142 | 1,373 | 333 | 296 | 198 | 1,467 |
| halves | 50 | 34 | 2,410 | 40,433 | 1,099 | 2,420 | 4,692 | 42,679 |
| unsigned | 82 | 54 | 4,846 | 109,121 | 2,250 | 4,481 | 9,913 | 118,376 |
| execution | 114 | 71 | 6,281 | 124,395 | 2,250 | 6,161 | 12,451 | 134,254 |
| foundations | 15 | 9 | 1,261 | 20,902 | 1,176 | 1,380 | 2,446 | 21,381 |
| paths | 5 | 3 | 445 | 6,388 | 603 | 573 | 799 | 6,567 |
| sorting | 143 | 89 | 13,904 | 328,602 | 5,533 | 13,181 | 31,029 | 337,465 |
| ties | 148 | 92 | 14,016 | 333,594 | 5,533 | 13,427 | 31,149 | 342,497 |
| search | 204 | 121 | 17,813 | 485,939 | 6,732 | 17,642 | 37,880 | 506,468 |
| access | 221 | 134 | 20,782 | 620,333 | 7,789 | 19,478 | 46,136 | 650,720 |
| probes | 228 | 139 | 20,964 | 646,154 | 7,917 | 19,863 | 46,355 | 676,577 |
| index | 282 | 169 | 28,595 | 861,564 | 11,615 | 27,160 | 64,474 | 895,940 |
| examples | 291 | 173 | 28,959 | 870,736 | 11,615 | 27,751 | 65,022 | 905,541 |
| counter_sorts | 180 | 105 | 14,945 | 361,734 | 5,579 | 15,507 | 32,130 | 371,245 |
| counter_search | 262 | 157 | 21,843 | 720,834 | 8,107 | 21,953 | 47,257 | 752,175 |
| counter_index | 289 | 171 | 28,811 | 894,219 | 15,163 | 27,617 | 64,704 | 928,867 |

The `midpoint` row here is the **linked u8 function**. The mathematical
source `math/midpoint.proof` belongs to the search library. The exported
`bridge` and `iteration` prefixes are already included in the applicable
linked rows. Each check starts from the fixed signature.
The distribution includes the [singleton](goals/singleton.txt) source.
We generated its proof separately: 127 declarations, 82 proofs, 7,756
nodes, 145,996 Blood fuel, 3,017 peak live nodes, 7,637 OCS bytes and
15,513 OCP bytes.

| Mathematical elaboration | Fuel | Peak nodes |
|---|---:|---:|
| foundations | 15,437 | 1,738 |
| paths | 2,163 | 892 |
| sorting | 246,527 | 8,483 |
| search | 424,519 | 13,431 |
| access | 533,382 | 13,431 |
| index | 726,567 | 15,847 |
| counter_index | 758,823 | 15,847 |

## Lean and nanoda

The [pinned Lean 4.37.1 driver](../lean/Verify.lean) ran from `lean/`
after extraction of the archive:

```sh
/usr/bin/time -f 'elapsed=%e maxrss=%M' lean --run Verify.lean --external \
  ../build/blood-oath/proofs ../build/bin/blood-oath
```

We timed each command once while the Blood verification was running,
then repeated the sequence without competing builds. The isolated run
started with a fresh home, the same Lean sources and byte-identical
Blood artifacts. The standalone executables, all 28 `.olean` files and
the proof export matched across the two runs.

| Invocation | Concurrent s | Peak RSS KiB | Isolated s | Peak RSS KiB |
|---|---:|---:|---:|---:|
| Full clean `Verify.lean --external` | 338.19 | 4,017,540 | 206.23 | 4,017,480 |
| Separate `lake env leanexport` | 9.99 | 1,029,676 | 0.79 | 1,167,816 |
| Separate `nanoda_bin` | 223.36 | 1,272,960 | 100.36 | 1,274,728 |

These are individual GNU `time` observations. The first row includes
`lake clean`, compilation, the audit of 1,254 declarations, 21 standalone
replays, refusal tests, 1,256 CLI comparisons, ten Lean kernel acceptance
proofs, export and both nanoda runs. The other rows time the exporter
and positive kernel check separately. For a command with children,
GNU `time` reports the largest individual RSS high-water mark.

The [external check](../lean/External.lean) used nanoda 0.4.31, one thread
and a 256 MiB stack. The separate export contained 25,500,811 bytes
in 479,849 records. Nanoda checked **65 theorem roots and their dependencies**,
3,798 declarations in total. The only allowed axioms were `propext`,
`Classical.choice` and `Quot.sound`. The driver's negative control removed
`Classical.choice` and required nanoda to reject the export.

For comparison, these are **standalone Lean CLI** medians for the raw
OCS/OCP pairs, outside the two Blood runners. Each invocation ran
`.lake/build/bin/oath-replay FILE.ocs FILE.ocp` with `PATH=/nonexistent`.
Wall time used a monotonic clock from process creation through `wait4`.
RSS used a separate GNU `time` pass to avoid the launcher's inherited
memory floor. Direct `wait4` medians were all 23,156 KiB.
Each pass used one warm-up and seven fresh processes per pair.

| Module | Median ms | Range ms | Peak RSS MiB |
|---|---:|---:|---:|
| midpoint | 7.209 | 6.960–7.610 | 11.80 |
| midpoint_u32 | 7.127 | 6.908–7.433 | 11.90 |
| first | 7.792 | 7.557–8.352 | 11.84 |
| index | 29.247 | 28.844–30.212 | 13.79 |
| counter_index | 29.818 | 29.371–31.751 | 13.83 |

The executable checks decoded statements. The [kernel reductions](../lean/README.md#real-proofs-by-lean-kernel-reduction)
also prove acceptance and derivability of literal tables for the three
linked modules and seven mathematical modules. `index` is covered by
executable replay. Neither check reconstructs the Blood source binding.

## Release build

Two checkouts with separate homes, stock Blood installations and empty
build databases produced a byte-identical **130,747,626-byte** archive with 153
members using GNU tar 1.35 and gzip 1.14. Both checked the archive and
the [mathematical and linked manifests](PROGRESS.md#reproduction).
Both checkouts started with the pinned Blood source archive. The first
ran the full verification driver. The second ran
`blood run integration/build.blood -- --dist` before the clean Lean
command. These builds overlapped with each other and other validation
runs. Use the separate seven-sample measurements above for individual
replay costs.

| Invocation | Wall seconds | Peak RSS KiB |
|---|---:|---:|
| Blood verification | 976.54 | 9,760,908 |
| Distribution for Lean | 144.68 | 9,476,556 |

| File in this build | SHA-256 |
|---|---|
| `blood-oath-0.2.3-blood-0.0.22-x86_64-unknown-linux-gnu.tar.gz` | `3945342a6922d97ca740065249a41da7b1e47be84aca9f90d0feac0ada367152` |
| `bin/blood-oath` | `01b1de2bbbd646acc3e1e81f53e79b96d93d027a70c7e8c343e059aaf1ebb22c` |
| `proofs/SHA256SUMS` | `02a3b4a6c210d0b7f0dd3d8bdf9ec5cf9e746a426454dad38a6fa33758a146e3` |
| `proofs/LINKED.sha256` | `6bf0dbadb8fc83f4201203b13f56ab93d691cb50b976f1faff82916f8135ffef` |
| Standalone Lean `oath-replay` (built separately) | `c8b13dbcd26560c8630ae647cebc345f06b88a137e1dcc415efc8ace428c580b` |
| Uncompressed Lean export (65 roots) | `6043804a3b9c87ec2ed4d5e7513919c734ae40f7236e3655ddfe909cc37549ca` |

The [mathematical hashes](../integration/proofs.sha256) are pinned in
the repository. The other digests identify this local build. The
[workflow](../.github/workflows/verify.yml) pins the stock binary archive
to SHA-256 `f2189452575967f00d754e8a9c67dc6a915f9d8e8110b65514dcf52547e20b7b`.
The [bootstrap](../integration/build.blood#L6-L11) checks source SHA-256
`ea5e116076cce0174282de8d9c7b2ba24ef6f4e2511085ef8c5291ae9c4f0fcb`.

**Worker settings affect the archive checksum.** With both worker variables
unset and 32 CPUs available, a clean build produced a **130,743,416-byte** archive
(SHA-256 `9aa23d20b89e97405891e5b4cf076130ced3f7835f8a15c927badf9f1f64821d`).
With four CPUs, the archive matched the six-worker build.
Only [four sealed query files](PROGRESS.md#worker-settings) changed.
The executable, `compiler_image`, `std_store`, both proof manifests and
all 42 proof files matched. The next comparison holds both settings at six.

### Build identities

The [database reuse tests](PROGRESS.md#build-history-and-replay) compared
the same sources with different build histories. Reusing a copy of a
0.2.2 compiler database gave a **130,744,161-byte** archive. Repeating
the build with that database produced the same bytes.

In the table, `compiler` is the stage-based identity from `--version --json`.
`compiler_image` and `std_store` come from `replay --json`. Archive,
executable and manifest rows are SHA-256 file digests.

| Build | Field or file | Digest |
|---|---|---|
| Clean | `compiler` | `053cdbca5ec12c4a5f4dbfcdd4b69a47f091e33b4965965275669ba67f4479ad` |
| Clean | `compiler_image` | `1bcdf2744437b6894d7cb76f88efcbd267af57be01852dc3bafd854c1344bf42` |
| Clean | `std_store` | `a127fb03122bc7198050a31969e813a20543f79bc697daf60289dcb9d17df099` |
| Upgrade | `compiler` | `c9c47055118dd0ca1ab9053bd208c77d2e9e4d94086a41a5abcb48e0f3c1f6aa` |
| Upgrade | `compiler_image` | `48ecc3936082db1946641e5f4ce075fc59095819fc49a1f747b9ea1acb1ebeaa` |
| Upgrade | `std_store` | `dab06ad1e66da0bdd7a3a81ec0d62cc2c860d2aa668a4bf8da89d8ac19ecb258` |
| Upgrade | Archive | `1c124396013ccea8ce581892adcad4298bfdb64a6be6c99bb4c1f177e8cbb8ac` |
| Upgrade | `bin/blood-oath` | `97a1b59b63a60a6204cb206751a03c8bfecfdafbc582dd6eb35311ba759e0b2f` |
| Upgrade | `proofs/LINKED.sha256` | `54cb21b68d6461022b25f406f25e7f91dd62ed56527e798c816dd328856b991a` |

Blood 0.0.22 uses [cache format 34](https://github.com/anomalyco/blood/blob/v0.0.22/pkg/core/identity.blood#L121)
and [signature domain `b2.sig.v16`](https://github.com/anomalyco/blood/blob/v0.0.22/compiler/ir/sig.blood#L644-L646).
Both builds reported the same `store_vintage`:
`97d9c993fd85aa94af9904c25a0bf852b9fcb6dac3f8e206662109649dcb5229`.
Each sealed library had 375 source files and 18,830 rows.

Both images produced these [linked program digests](../oath/link.blood#L147-L166).
The `bir` field covers the entire BIR v31 envelope, including its frames.

| Function | Bytes | `bir` |
|---|---:|---|
| [midpoint](goals/midpoint.txt) | 1,392 | `668cae32727f08d046844b2299b84a20bcd209a1927590fadc027b1ae99c0caf` |
| [midpoint_u32](goals/midpoint_u32.txt) | 1,395 | `27c0d84d4716d2574928be21547c9572bff1f66677dd717fd5da07a044825289` |
| [singleton](goals/singleton.txt) | 1,606 | `261646e2dc14346135832acdc599b5f1821e090720a6c8f7a9e4eed6cdddf24b` |
| [first](goals/first.txt) | 1,466 | `b13470cc4ddc3becf9b0333f12523b25a13b4c09550694fd91d94ece96096884` |

## Failure boundaries

- For `counter_index`, the performance goals were at most 1,100,000
  ticks per checker, 18,000 live Blood checker nodes and 1,000,000
  elaboration ticks. The [measured regression limits](../integration/bench.blood#L38-L45)
  are tighter: 940,000 Blood fuel per check or replay and 16,000 peak
  nodes; 800,000 elaboration fuel and 16,650 peak nodes.
  [Lean](../lean/Tests.lean#L136-L143) separately requires a measured cost
  of at most 976,000 ticks and successful checking at 1,100,000.
- The [replay regression limits](../integration/replay.blood#L12-L23)
  for either midpoint are 8,400 nodes, 159,000 fuel, 3,100 peak nodes,
  8,800 OCS bytes and 16,200 OCP bytes. For `first` they are 9,600,
  177,000, 3,800, 10,000 and 18,700. For `index` they are 30,000,
  905,000, 12,200, 28,500 and 67,700. The
  [phase gates](../integration/bench.blood#L19-L46) also enforce separate
  elaboration limits, including 765,000 fuel and 16,650 peak nodes for
  `index`.
- The [kernel limits](../kernel/RULES.md#ordered-modules) apply independently.
  `examples` uses **28,959 of 32,768 nodes (88.4%)**, leaving 3,809.
  Substitution reduces work during checking; the module still includes
  the whole import closure. This motivates [checked imports](../DESIGN.md#scaling-proof-checking)
  as future work. The [mixed framing test](../lean/Checks/Framing.lean#L66-L76)
  fits five statements, one definition and 32,762 proof nodes exactly.
  A single extra node fails even though each table still fits individually.
- Every Lean pair passed at its measured fuel and failed one tick below it.
  The standalone CLI rejected all 21 at zero and treated a request for
  2,000,001 as a usage error. The 13 incorrect claims with fresh checksums
  failed type conversion with fuel left.
- The [segmented proof](../lean/Oath/Segments.lean)
  passes the exact environment and remaining fuel across boundaries,
  then checks the whole-module bounds. The scan also shares a transparent
  `u64_bits` definition to avoid repeated expansion of the numeral 64.
  The final reduction ran with `-M 8192 -j 1`. Blood limits are unchanged.
- For the [optional Boolean producer](../prover/README.md#measured-limits),
  Blood accepted parity through 8 inputs and addition through 4 bits.
  Parity 9 and addition 5 exhausted fuel at the safety theorem (slot 5).
  Lean accepted through 7 inputs and 3 bits. A separate count of the
  declaration checks for parity 8 and addition 4 gave 2,199,986 and
  2,095,770 Lean ticks. The public CLI refused both at 2,000,000.
  These optional circuits are outside the 21 distributed modules.
- A resource refusal leaves the program claim open. To establish a
  [counterexample](BRIDGE.md#failure-and-trust), Blood must confirm the
  predicted trap and site within 100,000 evaluator steps.
