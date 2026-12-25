# Blood Oath 0.3.3 measurements

The `u32` midpoint certificate is **15,362 bytes**. On this host the
median process took **1.32 ms** to check it against an independently
selected statement file and **443 ms** to replay it starting from
Blood source. The latter also runs the frontend and linker, reconstructs
the obligations and checks a concrete admission. Both paths check the
entire proof, including its library.

The tables below cover the 0.3.3 corpus: **24 standalone pairs, 13 graphs
and 8 BIR envelopes**. The earlier [0.2.3 measurements](https://github.com/komplexkonjugat/blood-oath/blob/e2d33cdbc9d7e3e7e55072e9c86dea77a30a7adb/docs/BENCHMARKS.md)
preserve the comparison with 0.2.2, including simultaneous substitution,
worker settings and compiler database reuse on Blood 0.0.22.

## Reproduce the measurements

We measured commit `b7546a3373be948051b17aa6d1adb8156a568532` on a Linux
x86-64 host with an AMD Ryzen 9 9950X3D (16 cores, 32 threads), Blood
0.0.23, Clang and LLD 21.1.8, and Lean 4.37.1. The release executable
was built with `BLOOD_JOBS=6` and `BLOOD_THREADS=6`. Blood and Lean
verification ran concurrently in separate clean checkouts. These are local
observations; timing and resident memory depend on the machine and other
work running on it.

GNU `time` measured the following commands. The first checkout ran the
full Blood workflow, including its own distribution build. The second
built the distribution separately and used the extracted proofs for Lean.

| Checkout | Command | Elapsed (s) | Peak RSS (KiB) |
|---|---|---:|---:|
| Blood | `blood run integration/verify.blood` | 425.81 | 9,874,624 |
| Lean | `blood run integration/build.blood -- --dist` | 458.35 | 9,305,208 |
| Lean | `lean --run Verify.lean --external` with proofs and Blood executable | 1,212.16 | 3,496,460 |

The last row includes a clean Lean build, audit, compiled replay,
differential tests, [14 kernel replay units](../lean/README.md#real-proofs-by-lean-kernel-reduction)
and the [external kernel check](../lean/README.md#independent-kernel-check).
`CallContract` had the highest peak RSS among the replay units.
Including the local clone and archive checks, the Blood workflow took
427.32 seconds and the Lean workflow took 1,672.05 seconds. Both exited 0.

Follow the [reproduction steps](PROGRESS.md#reproduction) for the full run.
To repeat just the Blood measurements after a distribution build:

```sh
export BLOOD_JOBS=6 BLOOD_THREADS=6 BLOOD_NO_VERDICT_CACHE=1
blood run integration/bench.blood
blood run integration/replay.blood
```

The [workflow](../.github/workflows/verify.yml) saves `build/bench.jsonl`,
`build/replay.jsonl`, their Markdown summaries and the generated `build/goals/`.
Each workload gets one unrecorded warm-up and seven new processes. Each
column reports its own median. Fresh processes can benefit from the OS
file cache. The drivers enforce work and size limits; timings are descriptive.

## Whole-process replay

The [replay runner](../integration/replay.blood) records **56 samples**.
It gives each child only `PATH=/nonexistent`, directs JSON to a file
and times process creation through `wait4`. It then compares the output
byte for byte with the warm-up. Proof generation, zero-budget cache checks
and goal comparisons are outside the timer. `wait4` reports the child's
peak RSS, which can include memory inherited before `exec`.

| Module | Input | Median ms | Range ms | Peak RSS MiB |
|---|---|---:|---:|---:|
| [midpoint](goals/midpoint.txt) | OCS | 1.392 | 1.286–1.536 | 11.32 |
| midpoint | source | 434.484 | 423.190–441.131 | 371.70 |
| [midpoint_u32](goals/midpoint_u32.txt) | OCS | 1.323 | 1.256–1.551 | 11.11 |
| midpoint_u32 | source | 443.182 | 427.165–451.918 | 373.68 |
| [first](goals/first.txt) | OCS | 1.464 | 1.379–1.761 | 11.33 |
| first | source | 462.394 | 455.804–481.554 | 373.45 |
| [index](../math/index.proof) | OCS | 4.766 | 4.604–5.444 | 11.54 |
| index | source | 6.997 | 6.754–7.652 | 15.70 |

For `index`, source replay reconstructs the mathematical definitions and
statements from `.proof` files, skipping theorem bodies. The other three
source rows replay linked Blood functions. For example:

```sh
bin=build/bin/blood-oath
p=build/bin/proofs/midpoint_u32
env -i PATH=/nonexistent "$bin" proof replay "$p.ocs" "$p.ocp" --json
env -i PATH=/nonexistent "$bin" replay examples example.midpoint_u32 "$p.ocp" --json
```

## Mathematical proof phases

The [phase runner](../integration/bench.blood) records **49 samples**.
`proof bench` reads the sources first. The timer for elaboration includes
parsing and construction of the term tables. Check starts an empty kernel.
Encode constructs the evidence and its integrity fields. Replay decodes
that evidence and checks it against the in-memory specification in another
empty kernel. These intervals exclude process startup and file I/O.

| Module | Elaborate ms | Check ms | Encode ms | Replay ms | Heap MiB | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|---:|
| foundations | 0.302 | 0.108 | 0.018 | 0.106 | 0.89 | 13.32 |
| paths | 0.134 | 0.037 | 0.011 | 0.035 | 0.37 | 12.09 |
| sorting | 2.971 | 1.380 | 0.135 | 1.526 | 10.48 | 14.77 |
| search | 4.103 | 1.999 | 0.172 | 2.320 | 12.89 | 15.62 |
| access | 4.883 | 2.504 | 0.200 | 2.712 | 17.06 | 16.07 |
| index | 6.839 | 3.477 | 0.273 | 3.785 | 22.01 | 16.85 |
| counter_index | 6.844 | 3.589 | 0.272 | 3.928 | 22.33 | 16.72 |

Heap counts bytes allocated on the measuring thread during all four
phases, even if subsequently freed. RSS is the process high-water mark
sampled after replay. It includes code, runtime, input and other resident
pages. Each row includes the import closure; the rows overlap.

## Repeatable costs

Each standalone pair consists of ordered statements and definitions (OCS)
and proof evidence (OCP). The first six rows are linked programs. The
other 18 are [pinned mathematical modules](../integration/proofs.sha256).
`midpoint` here names the byte function, distinct from the mathematical
`math/midpoint.proof` used in the search library.

Nodes count the statement, transparent definition and proof tables.
Peak counts live Blood checker nodes including scratch terms. The checker
discards opaque bodies after checking each declaration. The byte counts
include framing. Fuel measures deterministic work; the [Lean checker](../lean/Tests.lean#L130-L152)
has its own traversal and accounting.

| Module | Declarations | Proofs | Nodes | Blood fuel | Peak nodes | OCS B | OCP B | Lean fuel |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| midpoint | 128 | 83 | 7,803 | 148,308 | 2,895 | 7,948 | 15,218 | 159,716 |
| midpoint_u32 | 128 | 83 | 7,947 | 151,092 | 2,951 | 8,298 | 15,362 | 162,836 |
| first | 150 | 95 | 9,140 | 168,307 | 3,586 | 9,457 | 17,731 | 180,806 |
| remaining | 127 | 82 | 8,243 | 195,673 | 3,696 | 8,329 | 16,771 | 215,708 |
| countdown | 221 | 158 | 15,499 | 297,590 | 5,268 | 14,750 | 31,584 | 318,988 |
| recede | 242 | 166 | 17,541 | 497,258 | 6,979 | 17,607 | 35,309 | 567,732 |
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

### Graphs

OGS and OGP group the same kinds of tables by module. Shared dependencies
are checked once per graph. The first seven rows are [pinned mathematical
graphs](../integration/graphs.sha256). The last six are linked proofs or
comparisons. See [graph replay](../lean/README.md#graph-replay) for conversion
costs and checks with altered dependencies.

| Graph | Modules | Declarations | Proofs | Nodes | Blood fuel | Peak nodes | OGS B | OGP B | Lean fuel |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| unsigned | 6 | 82 | 54 | 4,846 | 109,121 | 2,250 | 4,945 | 10,691 | 118,376 |
| mergesort | 8 | 107 | 63 | 9,137 | 214,233 | 4,839 | 10,017 | 20,458 | 219,544 |
| index | 22 | 282 | 169 | 28,595 | 861,564 | 11,615 | 28,864 | 67,230 | 895,940 |
| examples | 23 | 291 | 173 | 28,959 | 870,736 | 11,615 | 29,527 | 67,913 | 905,541 |
| combined | 27 | 365 | 219 | 33,502 | 961,066 | 11,615 | 34,587 | 77,168 | 1,003,600 |
| compute | 14 | 169 | 135 | 18,574 | 852,466 | 5,951 | 14,043 | 51,858 | 1,079,494 |
| transfer | 16 | 230 | 161 | 15,524 | 299,053 | 5,265 | 16,252 | 33,479 | 320,650 |
| double | 4 | 210 | 155 | 14,785 | 301,762 | 4,686 | 13,594 | 31,561 | 333,995 |
| repeated | 6 | 236 | 166 | 16,867 | 366,407 | 5,830 | 16,497 | 35,579 | 402,754 |
| equiv | 8 | 239 | 169 | 17,409 | 379,502 | 5,830 | 17,338 | 36,943 | 417,621 |
| bisect | 8 | 265 | 176 | 18,633 | 406,394 | 6,644 | 19,823 | 37,889 | 444,367 |
| split | 8 | 267 | 176 | 18,653 | 422,157 | 6,680 | 20,097 | 37,647 | 458,461 |
| bisect-split | 11 | 280 | 182 | 20,317 | 498,173 | 7,421 | 23,268 | 40,845 | 539,899 |

To inspect these counts, run `proof bench` on mathematical sources,
read the linked JSON reports in the archive, or replay a graph:

```sh
build/bin/blood-oath proof bench math/index.proof --json
build/bin/blood-oath proof bench math/combined.proof --dag --json
build/bin/blood-oath proof replay build/bin/proofs/bisect-split.ogs \
  build/bin/proofs/bisect-split.ogp --dag --json
```

## Failure boundaries

- The [core limits](../kernel/RULES.md#ordered-modules) allow 32,768 nodes
  and 2,000,000 checking ticks per module. The [graph limits](../kernel/RULES.md#checked-imports)
  also apply to the aggregate. `combined` exceeds the standalone node
  limit but fits as 27 modules. Each retains the individual allowance.
- The [phase gates](../integration/bench.blood#L19-L46) require at most
  940,000 Blood checking ticks and 16,000 peak nodes for `counter_index`,
  plus 800,000 ticks and 16,650 peak nodes for elaboration. The measured
  elaboration used 758,823 ticks and 15,847 peak nodes. The independent
  Lean gate is 976,000 ticks.
- The [whole-process gates](../integration/replay.blood#L12-L23) require
  at most 8,400 nodes, 159,000 ticks, 3,100 peak nodes, 8,800 statement
  bytes and 16,200 proof bytes for either midpoint. `first` and `index`
  have separate bounds. The source and raw paths must agree with the
  regenerated evidence.
- The [Lean driver](../lean/Verify.lean) checks every distributed pair
  at zero fuel and refuses requests above the public limit. The [module](../lean/Tests.lean)
  and [graph](../lean/Checks/Graph.lean) suites require acceptance at
  the measured cost and refusal one tick below it. A resource refusal
  leaves the program claim open.

## Release build

The archive `blood-oath-0.3.3-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz`
contains 230 files and 20 directories. The build used GNU tar 1.35 and
gzip 1.14 with [normalized metadata](../integration/build.blood#L260-L271).
The [release checks](PROGRESS.md#reproduction) compare the extracted proofs
with the installed pairs and verify all three manifests.

The two clean checkouts produced byte-identical archives. An earlier
build differed in its offline guide and four files in the standard
library's proof cache (`intern.pack`, `memo.pack`, `std.front` and
`std.proof`). The executable, library identity and all 82 files covered
by the proof manifests were identical in all three builds. `std_store` records the
[row key](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/drive/std_sysroot/model.blood#L212-L233)
from Blood's manifest. Use the archive checksum to compare the entire
distribution.

### Build identities

The [CI workflow](../.github/workflows/verify.yml) pins the Linux x86-64
bootstrap archive. The [source build](../integration/build.blood#L6-L11)
checks the upstream source archive independently. The following SHA-256
values identify the inputs and this local build. Compare a downloaded
release with its own trusted checksum.

| File | SHA-256 |
|---|---|
| Blood Linux x86-64 binary archive | `22bc7b4896607dfc0d69dab91db54416b94367b81646e77d12054f682866ec9a` |
| Blood v0.0.23 source archive | `0c2fd699b09525d0cae2f31167295baea5dd85db3b13fd4337db675c0cb7272c` |
| [Compiler patch](../integration/blood-0.0.23.patch) | `53ea441d690f0473badf3c5b022f26ff2e762bc2811a276eef8f319efb8840fa` |
| Blood Oath archive (131,592,167 bytes) | `51c8682081f62cbb977fff846d5a55b8e3ffd2cca52e739570c06aa2657b9e64` |
| `bin/blood-oath` | `1fbb4dbd211fc840da6b1607d0a56596b88ed9ba3924d06adf60293d70ad195b` |
| `proofs/SHA256SUMS` | `02a3b4a6c210d0b7f0dd3d8bdf9ec5cf9e746a426454dad38a6fa33758a146e3` |
| `proofs/GRAPHS.sha256` | `1b81b7f7cbbcc011aa9387fa409ae15becafc387b537f52065aab123158b0523` |
| `proofs/LINKED.sha256` | `ee5e307296b5f58b7ae87668a80dc420b51b217c2415132a82670bd41786bf2b` |

Blood reports the following identities separately. The `compiler` field
describes the compiler stages. Linked subjects bind the actual image and
the matching standard library. See [build history and replay](PROGRESS.md#build-history-and-replay)
for the cross-version checks.

| Report field | Value |
|---|---|
| `compiler` | `c4b3905219f13e6add82f926ebdddf237a392945f58b61f2cd925387e24732d4` |
| `compiler_image` | `3841933b87d04d0ddd172e2225fdd62b0aaaa7e74797b0a8b4d1d1ca2c712499` |
| `std_store` | `68a53a09418ad45640c7b0ea8d041dab5b373afec45ff50506321ef5460efe55` |
| `store_vintage` | `ce5d0f3078a2b946379ae77c2bfd384cce7d0a61c42c5e5d435c86c9df102768` |
