# Blood Oath 0.4.1 measurements

The [lower-bound search](SLICES.md) has an **89,856-byte** proof.
Checking its ten modules from bytes took **7.86 ms** in Blood and
**54.19 ms** in compiled Lean. Starting from Blood source took **477 ms**:
that includes compiling, linking, reconstructing the obligations, checking
the proof and confirming a concrete admission. All three checks include
the midpoint proof and its dependencies.

The [attachment measurements](#attachment-size-and-cost) compare how much
source and elaboration work the same evidence takes to produce. Replay
tables cover **24 standalone pairs, 21 graphs, four OCV3 records and 17
BIR files**. For the earlier default kernel replay suite, see the
[0.3.3 measurements](https://github.com/komplexkonjugat/blood-oath/blob/v0.3.3/docs/BENCHMARKS.md).

## Reproduce the measurements

We measured local clean builds on Linux x86-64 with an AMD Ryzen 9
9950X3D (16 cores, 32 threads), Blood
0.0.23, Clang and LLD 21.1.8, and Lean 4.37.1. The release executable
was built with `BLOOD_JOBS=6` and `BLOOD_THREADS=6`. Blood and Lean
verification overlapped in separate checkouts. These are local results;
timing and resident memory depend on the machine and other work running
on it. For the source identity, in a clean checkout the 425 tracked
non-Markdown files gave `1d4fd74b43df6c5691750c6b8a522a441aac7eaffc377cd1c18acbbe69ece29c`
with `git ls-files --stage -- ':!*.md' | sha256sum`. The distribution
also embeds the [offline guide](#build-identities).

GNU `time` measured the following commands. The first checkout ran the
full Blood workflow, including its own distribution build. The second
built the distribution separately and used the extracted proofs for Lean.
The [optional kernel measurements](#kernel-replay) are from 0.4.0.

| Checkout | Command | Elapsed (s) | Peak RSS (KiB) |
|---|---|---:|---:|
| Blood | `blood run integration/verify.blood` | 785.78 | 9,695,660 |
| Lean | `blood run integration/build.blood -- --dist` | 479.57 | 9,721,008 |
| Lean | `lean --run Verify.lean --external` with proofs and Blood executable | 53.06 | 949,268 |

The default Lean run includes the clean build, audit, [bounded kernel examples](#kernel-replay),
compiled replay, BIR validation, differential tests and the [external kernel check](../lean/README.md#independent-kernel-check).
Including checkout preparation and archive checks, the Blood workflow took
786.71 seconds and the default certification workflow took 533.61 seconds.
An [offline run](OFFLINE.md#independent-checks) with the same proofs and
no Blood executable took 36.51 seconds, with a peak RSS of 950,344 KiB.
All commands exited 0. These timings exclude hosted runner setup and toolchain installation.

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

### Blood and standalone Lean

The [README comparison](../README.md#measured-proof--replay-costs) uses
the release `blood-oath` and compiled `oath-replay` on **identical**
statement and evidence files from the extracted archive. Both start
from an empty proof environment. Raw replay checks the mathematics only.
These times exclude source linking, independent BIR validation, Lean
elaboration and `nanoda`.

One warm-up and seven measured rounds gave 630 timed processes. We
reversed the order of the commands each round. A small C parent timed
`posix_spawn` through `wait4` with `CLOCK_MONOTONIC`, redirecting stdout
to a file and giving each child only `PATH=/nonexistent`. We checked
status and byte-for-byte agreement with that command's warm-up outside
the timer. The tables report medians of wall time and peak resident
memory separately. The ratio is Lean time divided by Blood time, computed
before rounding. Peak RSS from `wait4` can include memory inherited
before `exec`.

For example, after [verification](PROGRESS.md#reproduction), the two
command pairs are:

```sh
p=build/bin/proofs
env -i PATH=/nonexistent build/bin/blood-oath proof replay "$p/midpoint_u32.ocs" "$p/midpoint_u32.ocp"
env -i PATH=/nonexistent lean/.lake/build/bin/oath-replay "$p/midpoint_u32.ocs" "$p/midpoint_u32.ocp"
env -i PATH=/nonexistent build/bin/blood-oath proof replay --dag "$p/lower.ogs" "$p/lower.ogp"
env -i PATH=/nonexistent lean/.lake/build/bin/oath-replay --dag "$p/lower.ogs" "$p/lower.ogp"
```

| OCS/OCP | Blood ms | Lean ms | Blood MiB | Lean MiB | Ratio |
|---|---:|---:|---:|---:|---:|
| midpoint | 1.389 | 7.179 | 8.96 | 12.22 | 5.17 |
| midpoint_u32 | 1.448 | 7.320 | 8.76 | 12.16 | 5.06 |
| first | 1.552 | 8.177 | 8.88 | 12.22 | 5.27 |
| remaining | 1.619 | 8.515 | 8.88 | 12.12 | 5.26 |
| countdown | 2.315 | 12.983 | 9.14 | 12.12 | 5.61 |
| recede | 3.076 | 19.472 | 9.01 | 12.15 | 6.33 |
| bridge | 1.323 | 6.599 | 8.85 | 12.21 | 4.99 |
| iteration | 1.500 | 7.407 | 8.80 | 12.15 | 4.94 |
| flags | 0.454 | 1.553 | 8.38 | 12.20 | 3.42 |
| halves | 0.746 | 3.034 | 8.90 | 12.25 | 4.07 |
| unsigned | 1.192 | 5.678 | 8.82 | 12.27 | 4.76 |
| execution | 1.271 | 6.484 | 8.87 | 12.15 | 5.10 |
| foundations | 0.581 | 2.233 | 8.70 | 12.23 | 3.84 |
| paths | 0.487 | 1.777 | 8.45 | 12.11 | 3.65 |
| sorting | 2.314 | 13.000 | 9.07 | 12.11 | 5.62 |
| ties | 2.512 | 13.223 | 9.20 | 12.22 | 5.26 |
| search | 3.255 | 18.829 | 9.02 | 12.17 | 5.79 |
| access | 3.824 | 23.274 | 9.22 | 14.16 | 6.09 |
| probes | 4.101 | 23.832 | 9.14 | 14.14 | 5.81 |
| index | 5.231 | 32.470 | 9.16 | 14.23 | 6.21 |
| examples | 5.424 | 31.920 | 9.16 | 14.22 | 5.89 |
| counter_sorts | 2.648 | 15.134 | 9.00 | 12.20 | 5.71 |
| counter_search | 4.625 | 25.831 | 9.14 | 14.14 | 5.59 |
| counter_index | 5.300 | 31.858 | 9.57 | 14.33 | 6.01 |

| OGS/OGP | Blood ms | Lean ms | Blood MiB | Lean MiB | Ratio |
|---|---:|---:|---:|---:|---:|
| unsigned | 1.190 | 6.005 | 9.29 | 12.13 | 5.05 |
| mergesort | 2.050 | 10.000 | 9.44 | 14.26 | 4.88 |
| index | 5.360 | 34.161 | 9.94 | 16.16 | 6.37 |
| examples | 5.620 | 34.376 | 9.94 | 16.24 | 6.12 |
| combined | 6.569 | 37.900 | 9.59 | 16.19 | 5.77 |
| compute | 4.518 | 35.405 | 9.54 | 16.15 | 7.84 |
| transfer | 2.358 | 14.256 | 9.59 | 14.16 | 6.05 |
| views | 5.454 | 36.888 | 10.00 | 16.30 | 6.76 |
| double | 2.277 | 14.174 | 9.63 | 14.23 | 6.23 |
| repeated | 2.652 | 17.670 | 9.43 | 14.24 | 6.66 |
| equiv | 2.626 | 17.409 | 9.57 | 14.19 | 6.63 |
| bisect | 3.117 | 18.820 | 9.64 | 14.29 | 6.04 |
| split | 2.948 | 19.279 | 9.51 | 14.25 | 6.54 |
| bisect-split | 3.287 | 21.924 | 9.66 | 14.17 | 6.67 |
| lower | 7.861 | 54.192 | 10.19 | 18.17 | 6.89 |
| lower_alt | 7.797 | 53.462 | 10.29 | 18.24 | 6.86 |
| lower_swap | 8.080 | 56.330 | 10.24 | 20.22 | 6.97 |
| upper | 7.721 | 54.115 | 10.35 | 18.30 | 7.01 |
| upper_alt | 7.634 | 53.669 | 10.13 | 18.23 | 7.03 |
| upper_swap | 8.222 | 55.674 | 10.13 | 20.18 | 6.77 |
| first_diff | 6.410 | 44.222 | 10.12 | 16.18 | 6.90 |

### Linked source replay

The same measurement method with the [archive commands](OFFLINE.md)
and `--json` gave 161 timed Blood processes. Every report matched the
packaged JSON byte for byte. `equiv --replay` links both implementations.
The last four rows replay counterexamples and require `REFUTED` (exit 1).
All other rows require `PROVED` (exit 0). No proof cache was supplied.

| Report | Median ms | Range ms | Peak RSS MiB |
|---|---:|---:|---:|
| midpoint | 466.664 | 448.375–508.851 | 376.71 |
| midpoint_u32 | 477.556 | 446.052–514.543 | 373.03 |
| first | 463.963 | 439.416–482.659 | 378.18 |
| remaining | 477.159 | 432.825–501.575 | 372.43 |
| countdown | 459.483 | 440.432–482.688 | 375.80 |
| recede | 472.362 | 441.350–505.832 | 374.15 |
| double | 462.376 | 441.741–480.428 | 375.36 |
| repeated | 480.544 | 441.526–535.516 | 376.60 |
| equiv | 751.985 | 710.477–766.759 | 420.26 |
| bisect | 462.133 | 439.915–495.130 | 377.02 |
| split | 477.705 | 441.056–522.994 | 375.64 |
| bisect-split | 750.479 | 711.682–820.724 | 425.68 |
| lower | 476.774 | 449.818–513.749 | 375.01 |
| lower_alt | 476.562 | 457.163–515.444 | 375.17 |
| lower_swap | 795.099 | 740.446–851.468 | 418.39 |
| upper | 491.539 | 450.586–516.711 | 377.75 |
| upper_alt | 498.649 | 454.726–515.702 | 378.30 |
| upper_swap | 817.735 | 757.086–896.597 | 421.82 |
| first_diff | 474.095 | 449.884–490.179 | 377.71 |
| tie | 498.400 | 455.477–513.883 | 378.26 |
| bounds | 478.437 | 444.780–495.033 | 376.99 |
| adjacent | 475.050 | 451.925–509.164 | 375.16 |
| first_diff_bug | 481.664 | 449.040–512.189 | 375.46 |

### Blood regression samples

Separately, the [replay runner](../integration/replay.blood) recorded
**56 samples** during full verification. It measures the Blood CLI with
`--json` from the repository root, checks output against the warm-up
and enforces size and work limits. Proof generation, zero-budget cache
checks and goal comparisons are outside the timer.

| Module | Input | Median ms | Range ms | Peak RSS MiB |
|---|---|---:|---:|---:|
| [midpoint](goals/midpoint.txt) | OCS | 1.453 | 1.341–1.795 | 10.27 |
| midpoint | source | 442.066 | 422.544–456.563 | 374.63 |
| [midpoint_u32](goals/midpoint_u32.txt) | OCS | 1.428 | 1.371–1.788 | 10.16 |
| midpoint_u32 | source | 440.828 | 428.881–445.186 | 373.24 |
| [first](goals/first.txt) | OCS | 1.571 | 1.498–1.882 | 10.39 |
| first | source | 430.103 | 414.883–438.208 | 374.71 |
| [index](../math/index.proof) | OCS | 5.434 | 5.012–5.838 | 10.70 |
| index | source | 7.591 | 6.883–8.230 | 14.88 |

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
| foundations | 0.318 | 0.123 | 0.018 | 0.117 | 0.89 | 12.64 |
| paths | 0.157 | 0.041 | 0.013 | 0.037 | 0.37 | 11.14 |
| sorting | 3.071 | 1.563 | 0.138 | 1.653 | 10.49 | 14.61 |
| search | 4.260 | 2.309 | 0.175 | 2.448 | 12.90 | 14.97 |
| access | 5.107 | 2.856 | 0.201 | 3.066 | 17.07 | 15.26 |
| index | 7.025 | 3.912 | 0.268 | 4.221 | 22.02 | 15.88 |
| counter_index | 7.058 | 4.233 | 0.280 | 4.512 | 22.34 | 16.04 |

Heap counts bytes allocated on the measuring thread during all four
phases, even if subsequently freed. RSS is the process high-water mark
sampled after replay. It includes code, runtime, input and other resident
pages. Each row includes the import closure; the rows overlap.

## Attachment size and cost

We checked the same [binary search](../examples/slices/lower_short.proof),
[two-slice comparison](../examples/slices/first_diff_short.proof) and
[count](../examples/slices/count_lt_short.proof) with explicit signatures
and with `attach`. Each pair produced **identical `.ogs` and `.ogp` bytes**.
The [regression test](../integration/authoring_tests.blood) compares the
files and checking costs, then repeats the check via linked replay and a
zero-budget cache hit.

The columns show **explicit → short**. Lines and UTF-8 bytes include
imports, comments and blank lines in the final attachment. Helper files
and the specification stay fixed. The first three rows compare just
`entry` and `live`; the fourth retains the same explicit `swap` theorem
for [substitution](SLICES.md#substitute-a-helper).

| Attachment | Lines | Source bytes | Goal module fuel | Of which conversion | Whole attachment pass fuel |
|---|---:|---:|---:|---:|---:|
| `binary_search` | 42 → 10 | 2,020 → 318 | 68,487 → 66,296 | 67,959 → 65,948 | 209,051 → 206,860 |
| `first_diff` | 38 → 12 | 1,813 → 515 | 85,606 → 65,884 | 84,703 → 65,096 | 166,100 → 146,378 |
| `count_lt` | 39 → 13 | 1,882 → 541 | 145,221 → 114,651 | 144,021 → 113,779 | 256,612 → 226,042 |
| `binary_search` with `swap` | 69 → 38 | 3,499 → 1,798 | 211,509 → 209,318 | 209,701 → 207,690 | 352,073 → 349,882 |

For example, `count_lt` saves 30,570 ticks in the final module.
`entry` drops from 116,486 to 87,246 and `live` from 28,735 to 27,405.
The elaborator checks the leading lambda against the reconstructed
binders and checks its body once against the remaining goal. The short
module has 1,885,349 ticks and 31,947 table nodes left. The unchanged
[invariant and step proof](../examples/slices/count_inv.proof) still
costs 111,267 ticks to elaborate.

Checking includes the entire graph, even the supplied library and any
relocated scalar proof. The two forms share these figures:

| Graph | Nodes | Peak arena | Fuel | Of which conversion | Fuel left | Nodes left | OGP bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| `binary_search` | 41,519 | 14,283 | 1,221,641 | 1,085,691 | 14,778,359 | 220,625 | 88,764 |
| `first_diff` | 37,096 | 13,014 | 1,045,589 | 929,699 | 14,954,411 | 225,048 | 80,050 |
| `count_lt` | 36,782 | 12,825 | 1,108,274 | 986,088 | 14,891,726 | 225,362 | 79,660 |
| `binary_search` with `swap` | 42,451 | 15,461 | 1,340,937 | 1,200,953 | 14,659,063 | 219,693 | 89,856 |

The distributed `lower` graph includes `swap`. The shorter individual
search and `count_lt` are generated from source for this experiment.
Standalone Lean also checked all four pairs as mathematical graphs.
The [cost fields](PROOFS.md#inspect-proof-costs) count deterministic work.
Reducing attachment text does not reduce the consumer's replay obligation.

To reproduce from the repository root with `build/bin` on `PATH` (Bash,
`jq` for display):

```bash
(
  set -eu
  s=examples/slices
  d=$(mktemp -d)
  trap 'rm -rf "$d"' EXIT
  cp "$s"/*.proof "$d/"
  sed '/^theorem swap/,$d' "$s/lower.proof" > "$d/lower.proof"
  cp "$s/lower.proof" "$d/full.proof"
  { cat "$s/lower_short.proof"; echo; sed -n '/^theorem swap/,$p' "$s/lower.proof"; } > "$d/full_short.proof"
  blood-oath prove examples example.midpoint_u32 --out "$d/mid.ocp"
  lower=5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a
  diff=a5df3ecd1c829b67dc0471a4427461602297671c116db162a6e53caca0abc10a
  count=cc04f940b0e87f9d2578962b0c13e5157ead280836235a5e8912e34d66d271d8
  compare() {
    local name=$1 source=$2 target=$3 manifest=$4 pin=$5
    shift 5
    for form in "$name" "${name}_short"; do
      wc -lc "$d/$form.proof"
      blood-oath prove "$source" "$target" --frozen "$s/$manifest.oath" \
        --expect-claim "$pin" --proof "$d/$form.proof" --budget 0 "$@" \
        --out "$d/$form.ogp" --costs --json > "$d/$form.json"
      jq '.costs | .checking.work, (.elaboration[] | select(.phase == "attachment") |
          .work, .modules[-1])' "$d/$form.json"
    done
    for ext in ogs ogp; do cmp "$d/$name.$ext" "$d/${name}_short.$ext"; done
  }
  compare lower examples example.binary_search lower "$lower" --callee-proof "$d/mid.ocp"
  compare first_diff examples example.first_diff first_diff "$diff"
  compare count_lt "$s/count_lt.blood" audit.count_lt count_lt "$count"
  compare full examples example.binary_search lower "$lower" --callee-proof "$d/mid.ocp"
)
```

## Repeatable costs

Each standalone pair consists of ordered statements and definitions (OCS)
and proof evidence (OCP). The first six rows are linked programs. The
other 18 are [pinned mathematical modules](../integration/proofs.sha256).
`midpoint` here names the byte function, distinct from the mathematical
`math/midpoint.proof` used in the search library.

Nodes count the statement, transparent definition and proof tables.
Peak counts live Blood checker nodes including scratch terms. The checker
discards opaque bodies after checking each declaration. The byte counts
include framing. Fuel measures deterministic work; the [Lean checker](../lean/Tests.lean#L133-L155)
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
are checked once per graph. The first eight rows are [pinned mathematical
graphs](../integration/graphs.sha256). The last 13 are linked proofs or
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
| views | 25 | 394 | 258 | 33,924 | 873,570 | 11,464 | 34,570 | 75,572 | 923,175 |
| double | 4 | 210 | 155 | 14,785 | 301,762 | 4,686 | 13,594 | 31,561 | 333,995 |
| repeated | 6 | 236 | 166 | 16,867 | 366,407 | 5,830 | 16,497 | 35,579 | 402,754 |
| equiv | 8 | 239 | 169 | 17,409 | 379,502 | 5,830 | 17,338 | 36,943 | 417,621 |
| bisect | 8 | 265 | 176 | 18,633 | 406,394 | 6,644 | 19,823 | 37,889 | 444,367 |
| split | 8 | 267 | 176 | 18,653 | 422,157 | 6,680 | 20,097 | 37,647 | 458,461 |
| bisect-split | 11 | 280 | 182 | 20,317 | 498,173 | 7,421 | 23,268 | 40,845 | 539,899 |
| lower | 10 | 440 | 284 | 42,451 | 1,340,937 | 15,461 | 46,735 | 89,856 | 1,431,431 |
| lower_alt | 10 | 440 | 284 | 42,275 | 1,334,933 | 15,461 | 46,400 | 89,574 | 1,425,064 |
| lower_swap | 13 | 447 | 290 | 44,159 | 1,387,621 | 16,167 | 51,446 | 91,742 | 1,480,384 |
| upper | 10 | 440 | 284 | 42,451 | 1,336,419 | 15,429 | 46,736 | 89,854 | 1,424,159 |
| upper_alt | 10 | 440 | 284 | 42,275 | 1,330,415 | 15,429 | 46,401 | 89,572 | 1,417,792 |
| upper_swap | 13 | 447 | 290 | 44,159 | 1,383,103 | 16,167 | 51,450 | 91,740 | 1,473,112 |
| first_diff | 6 | 415 | 269 | 37,096 | 1,045,589 | 13,014 | 36,982 | 80,050 | 1,117,087 |

To inspect these counts, run `proof bench` on mathematical sources,
read the linked JSON reports in the archive, or replay a graph. The
optional `--costs` flag gives a [breakdown by declaration](PROOFS.md#inspect-proof-costs).

```sh
build/bin/blood-oath proof bench math/index.proof --json
build/bin/blood-oath proof bench math/combined.proof --dag --costs --json
build/bin/blood-oath proof replay build/bin/proofs/bisect-split.ogs \
  build/bin/proofs/bisect-split.ogp --dag --json
```

For `combined`, elaboration spent 801,346 ticks: 30,083 on synthesis,
763,028 on conversion and 8,235 on source traversal. Checking spent
961,066 ticks, including 867,436 on conversion. During checking,
`trace_linear` in module 18 spent the most on conversion (100,333 ticks).

For `lower_swap`, conversion accounts for 1,242,317 of 1,387,621 checking
ticks. The `swap_midpoint` declaration alone uses 115,262 of those
conversion ticks. To find the most expensive declaration with `jq`:

```sh
p=build/bin/proofs/lower_swap
build/bin/blood-oath proof replay --dag "$p.ogs" "$p.ogp" --costs --json |
  jq '[.costs.checking.modules[] | .index as $m | .declarations[] |
       {module: $m, index, name, conversion: .work.conversion_fuel}] | max_by(.conversion)'
```

### Slice counterexamples

Each [OCV3 record](../kernel/RULES.md#structured-counterexamples)
contains a five-module pointwise graph. The fuel columns cover that
graph. Independent validation also observes the failure on the supplied
BIR. The [search](../lean/Checks/SearchTests.lean) and [first-difference](../lean/Checks/DifferenceTests.lean)
tests check the exact Lean fuel and one tick less.

| Record | Nodes | Blood fuel | Lean fuel | OCV3 B | BIR B |
|---|---:|---:|---:|---:|---:|
| tie | 34,334 | 880,014 | 929,983 | 107,749 | 2,517 |
| bounds | 34,279 | 876,450 | 926,322 | 107,545 | 2,800 |
| adjacent | 34,289 | 878,681 | 928,605 | 107,584 | 1,882 |
| first_diff_bug | 34,354 | 884,700 | 934,870 | 107,814 | 1,193 |

## Kernel replay

The [default Lean run](../lean/README.md#certification-coverage) limits
its small checker examples to 4,608 ticks total (nine equations at 512).
Eight BIR observations have separate caps of 512 steps and 8,192 BIR
bytes in total. `Refusal` used 746,432 KiB of peak RSS. The [driver](../lean/Verify.lean)
starts each replay unit in a fresh process with `-M 4096` and requires
measured peak RSS below **3,670,016 KiB**.

`--full-artifacts` adds 18 [kernel replay units](../lean/README.md#real-proofs-by-lean-kernel-reduction).
The **0.4.0** run with this option took 1,664.65 seconds. All 19 metered
units passed. `CallContract` had the highest peak RSS at
3,507,580 KiB. Of the four immutable library units, `ViewPrefix` used the
most memory (3,347,732 KiB). `ViewReplay` checked the three segments
through declaration 394, leaving 1,076,825 of 2,000,000 ticks. The
`nanoda` export grew from 201 roots and 7,226 declarations to 280 roots
and 8,436 declarations.

The distributed slice programs receive compiled Lean validation. In a
separate 0.4.0 experiment, kernel reduction of `lower_swap` reached Lean's
memory limit at declaration 434, in the caller proof shared with `lower`.
This experiment is outside the optional suite.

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

The archive `blood-oath-0.4.1-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz`
contains 310 files and 21 directories. The build used GNU tar 1.35 and
gzip 1.14 with [normalized metadata](../integration/build.blood#L350-L359).
The [release checks](PROGRESS.md#reproduction) compare the extracted proofs
with the installed pairs and verify all three manifests.

The two clean checkouts produced byte-identical archives, including the
sealed store, 23 JSON reports and all 111 files covered by the proof
manifests. `std_store` records the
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
| [Archive README](OFFLINE.md) | `d989d62fad862eb3ab196e36b2efbf55c0b27dc0b80aa66e17544927f5d5cd34` |
| Blood Oath archive (132,649,386 bytes) | `6d0d73b35a1f59282d9d94fcfd1312676a23d96ad28132e265e26224a4372799` |
| `bin/blood-oath` | `a5b0a1b2f6d951d38c018d0cfac17b96bb4ef0397014c3baffee6a0643274509` |
| `proofs/SHA256SUMS` | `02a3b4a6c210d0b7f0dd3d8bdf9ec5cf9e746a426454dad38a6fa33758a146e3` |
| `proofs/GRAPHS.sha256` | `30e9cb621493297e37dfbbaaf968938edb4b07c1761a4aa541ab8805a690e190` |
| `proofs/LINKED.sha256` | `e79169ecbb8845ada374e62a89c909e81bf7d2e5ee689062d0a3277852861674` |

Blood reports the following identities separately. The `compiler` field
describes the compiler stages. Linked subjects bind the actual image and
the matching standard library. See [build history and replay](PROGRESS.md#build-history-and-replay)
for the cross-version checks.

| Report field | Value |
|---|---|
| `compiler` | `c4b3905219f13e6add82f926ebdddf237a392945f58b61f2cd925387e24732d4` |
| `compiler_image` | `977360ea2451e6b91cb6d275158f5c8da507a2658806ade18065e7788fe2c793` |
| `std_store` | `2f24ffec3025026a44e54a7693f0cad1b485cfad8c49306f675e583b23b25f57` |
| `store_vintage` | `ce5d0f3078a2b946379ae77c2bfd384cce7d0a61c42c5e5d435c86c9df102768` |
