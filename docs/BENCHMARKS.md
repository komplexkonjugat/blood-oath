# Blood Oath 0.2.1 measurements

The [u32 midpoint](goals/midpoint_u32.txt) covers 2⁶⁴ input pairs. Its
proof uses **7,947 nodes and 275,765 Blood fuel units**. Median replay
took **1.944 ms** against the supplied core statements and **402.367 ms**
starting from Blood source. The latter also rebuilds the linked program
and checks that the proof addresses that exact program. The
[index](../math/index.proof) took **8.253 ms** and **9.851 ms** respectively.
These are verification costs. The [comparison bound](PROOFS.md#reading-the-binary-search-and-index-proofs)
inside the search theorem counts pivot tests on a mathematical input.

## Reproduce the measurements

The timing tables use commit `a6be2e59ea3a7d39f1bc8d3735b211ab024a230c`
(tree `bad4ed1e2437b1dd28aec419c75b6a5f26d39ded`). Subsequent changes
cover only this report and [PROGRESS.md](PROGRESS.md#reproduction).
Record the exact commit and tree for a repeat run with `git log -1 --format='%H %T'`.

Host: Linux x86-64, AMD Ryzen 9 9950X3D (16 cores, 32 threads), Blood
0.0.21, Clang and LLD 21.1.8. The verifier used the release profile.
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
| [midpoint](goals/midpoint.txt) | OCS | 1.831 | 1.700–2.133 | 9.66 | 9.76 |
| midpoint | source | 401.702 | 393.922–411.537 | 360.96 | 356.97 |
| [midpoint_u32](goals/midpoint_u32.txt) | OCS | 1.944 | 1.868–2.315 | 9.61 | 9.54 |
| midpoint_u32 | source | 402.367 | 388.835–412.322 | 359.82 | 360.79 |
| [first](goals/first.txt) | OCS | 2.125 | 1.891–2.204 | 9.62 | 9.74 |
| first | source | 401.650 | 390.263–408.256 | 360.62 | 360.48 |
| [index](../math/index.proof) | OCS | 8.253 | 7.926–9.425 | 10.06 | 10.15 |
| index | source | 9.851 | 9.454–10.018 | 13.18 | 13.41 |

- **OCS:** `proof replay FILE.ocs FILE.ocp` reads both files and checks
  the complete ordered module against the chosen specification.
- **Linked source:** `replay examples example.NAME FILE.ocp` also runs
  Blood's frontend and linker, reconstructs the specification from BIR,
  checks the program binding and evaluates the admission witness.
- **Index source:** `proof replay math/index.proof FILE.ocp` reconstructs
  the mathematical statements and definitions, skipping theorem bodies.

The RSS column uses Blood's [`std.perf.wait4_rusage`](https://github.com/anomalyco/blood/blob/v0.0.21/std/perf.blood#L584-L614).
On Linux, [memory inherited before `exec`](https://github.com/anomalyco/blood/blob/v0.0.21/compiler/drive/profile/measure.blood#L174-L189)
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
| foundations | 0.354 | 0.184 | 0.021 | 0.187 | 1.00 | 11.17 |
| paths | 0.156 | 0.055 | 0.011 | 0.052 | 0.43 | 10.26 |
| sorting | 3.399 | 2.494 | 0.139 | 2.652 | 10.45 | 13.00 |
| search | 5.140 | 3.452 | 0.167 | 3.617 | 14.28 | 13.68 |
| access | 5.911 | 4.415 | 0.213 | 4.655 | 18.26 | 13.93 |
| index | 8.636 | 6.549 | 0.265 | 6.814 | 22.59 | 14.89 |
| counter_index | 8.741 | 6.880 | 0.269 | 7.250 | 22.89 | 14.89 |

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
The distribution includes the [singleton](goals/singleton.txt) source.
We generated its proof separately: 127 declarations, 82 proofs, 7,756
nodes, 268,313 Blood fuel, 5,920 peak live nodes, 7,637 OCS bytes and
15,513 OCP bytes.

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
| Full clean `Verify.lean --external` | 341.04 | 5,194,512 |
| Separate `lake env leanexport` for the same roots | 1.01 | 1,789,408 |
| Separate `nanoda_bin` on that export | 173.15 | 1,481,740 |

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
RSS used a separate GNU `time` pass to avoid the launcher's inherited
memory floor. Direct `wait4` medians ranged from 15,056 to 15,360 KiB.
Each pass used one warm-up and seven fresh processes per pair.

| Module | Wall ms | Peak RSS MiB |
|---|---:|---:|
| midpoint | 8.624 | 12.13 |
| midpoint_u32 | 8.233 | 12.22 |
| first | 9.376 | 12.16 |
| index | 39.253 | 14.15 |

The executable checks decoded statements. The [kernel reductions](../lean/README.md#real-proofs-by-lean-kernel-reduction)
also prove acceptance and derivability of literal tables for the three
linked modules and seven mathematical modules. `index` is covered by
executable replay. Neither check reconstructs the Blood source binding.

## Release build

Two checkouts with separate homes, stock Blood installations and empty
build databases produced a byte-identical **129,335,033-byte** archive with 153
members using GNU tar 1.35 and gzip 1.14. Both checked the archive and
the [mathematical and linked manifests](PROGRESS.md#reproduction).
The full Blood driver took 729.05 s with 9,298,968 KiB peak RSS, including
the source download. The second checkout used the pinned source archive
and ran `blood run integration/build.blood -- --dist` in 139.90 s with
9,123,524 KiB peak RSS before the clean Lean command. These workflow
runs overlapped with other builds. Use the
separate seven-sample measurements above for individual replay costs.

| File in this build | SHA-256 |
|---|---|
| `blood-oath-0.2.1-blood-0.0.21-x86_64-unknown-linux-gnu.tar.gz` | `15c22b4524ee386c0756d201ced7794b196de42e77e67462eb9fdcde9a62cd32` |
| `bin/blood-oath` | `56fdd5200c3ea123d81c7e2e593b4a9cd8757954dea0bceaf58cc66a1859c752` |
| `proofs/SHA256SUMS` | `02a3b4a6c210d0b7f0dd3d8bdf9ec5cf9e746a426454dad38a6fa33758a146e3` |
| `proofs/LINKED.sha256` | `b7a2f962d3945d668db6bd41b95f687cca64597507acd74529c9e0cf019cb1c1` |

The [mathematical hashes](../integration/proofs.sha256) are pinned in
the repository. The other digests identify this local build. The
[workflow](../.github/workflows/verify.yml) pins the stock binary archive
to SHA-256 `d04da5052614a835d88a8b8f8e6a49d1a0351bdb8d20b0428f71d397247ab53c`.
The [bootstrap](../integration/build.blood#L6-L11) checks source SHA-256
`2cacf1e623235352eae8961b144e359e2839106c75a905e5bcf6b4227dfcd4ee`.

**Worker settings affect the archive checksum.** At `388866f` two clean
six-worker builds reproduced the archive above. With both worker variables
unset and 32 CPUs available, a clean build produced **129,339,977 bytes**
(SHA-256 `e14b0f9b2f020b1495996c7d5a90e2679a34f90bfe4fbb542f897521dbb1d8b4`).
Only [four sealed query files](PROGRESS.md#worker-settings) changed.
The executable, `compiler_image`, `std_store`, both proof manifests and
all 42 proof files matched. The next comparison holds both settings at six.

### Build identities

The [database reuse tests](PROGRESS.md#build-history-and-replay) compared
the same commit with different build histories. Reusing the 0.2.1
database from `0bb1163` gave the clean result. Reusing the 0.2.0 database
from `8b492c2` gave a **129,333,353-byte** archive. In the table, `compiler_image`
and `std_store` are the identities reported by `replay --json`. Archive,
executable and manifest rows give SHA-256 file digests.

| Build | Field or file | Digest |
|---|---|---|
| Clean | `compiler_image` | `f51dfe255b34c331828933a8d0bd456334387ff1f5aa5235330fce5f7bbf9951` |
| Clean | `std_store` | `10662e73323b8879bf3c62d36e7d9869608f4caa0696d6e181a581a695b6dab2` |
| Upgrade | `compiler_image` | `49a922100e0310f4fc0327654efbeb94ab2df44d89a800b2b5822717c02c4458` |
| Upgrade | `std_store` | `e10d7505696c66de45eefebcc7850b30426b587797e9ebfbb402ecd9ffb20b19` |
| Upgrade | Archive | `6ad11f43095d867cd31e3d97cc071996618bccc49e18991f4f1517d1fff36eae` |
| Upgrade | `bin/blood-oath` | `20ef32c009f6420c4d242aa9df5f6ab6cbb9b0eb30ed9c8695fea60aeaa4c638` |
| Upgrade | `proofs/LINKED.sha256` | `ec98994af07c458cd0203c1a4a6d9178928f009a6abdcb01d5504ae3fa93c260` |
| Packaging | `compiler_image` | `8a12182034db29a0a20fcb8edebd9c6951b185c13ed304ac38ca18112f0551ea` |
| Packaging | `std_store` | `e902553b4cf7461398b409ecf5522e45877761d3abb5577a3a8416be4f4ce5bb` |
| Packaging | Archive | `7b3ef2063d240610f0e58a2467a9f619bc682b2c9d2cbda5c39ecaea87f4ab45` |
| Packaging | `bin/blood-oath` | `86f7afc3461c2fb2319d4796d9923ce250de5c8c711fa206056d974578b23743` |
| Packaging | `proofs/LINKED.sha256` | `0031715af66fe4a621bec53509a06d857e8045b17fd95eb86a1e5a355c1a50a7` |

The separate packaging experiment used Blood 0.0.21 for both builds.
The packaging rows describe the **129,333,296-byte** archive after restoring
the tracked build script. All three builds reported the same `store_vintage`:
`84dcf7445d8a47634e96467e03f39ebcd7bcd6cde9613bd79f09e4d38e971638`.

All three images produced these [linked program digests](../oath/link.blood#L147-L166).
The `bir` field covers the entire BIR v31 envelope, including its frames.

| Function | Bytes | `bir` |
|---|---:|---|
| [midpoint](goals/midpoint.txt) | 1,392 | `668cae32727f08d046844b2299b84a20bcd209a1927590fadc027b1ae99c0caf` |
| [midpoint_u32](goals/midpoint_u32.txt) | 1,395 | `27c0d84d4716d2574928be21547c9572bff1f66677dd717fd5da07a044825289` |
| [singleton](goals/singleton.txt) | 1,606 | `261646e2dc14346135832acdc599b5f1821e090720a6c8f7a9e4eed6cdddf24b` |
| [first](goals/first.txt) | 1,466 | `b13470cc4ddc3becf9b0333f12523b25a13b4c09550694fd91d94ece96096884` |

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
