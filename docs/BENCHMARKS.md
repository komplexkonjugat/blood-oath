# Blood Oath 0.4.0 measurements

The [lower-bound search](SLICES.md) has an **89,856-byte** proof.
Checking its ten modules from bytes took **7.10 ms** in Blood and
**54.07 ms** in compiled Lean. Starting from Blood source took **511 ms**:
that includes compiling, linking, reconstructing the obligations, checking
the proof and confirming a concrete admission. All three checks include
the midpoint proof and its dependencies.

The tables cover **24 standalone pairs, 21 graphs, four OCV3 records
and 17 BIR files**. For the preceding corpus and the earlier default
kernel replay suite, see the [0.3.3 measurements](https://github.com/komplexkonjugat/blood-oath/blob/v0.3.3/docs/BENCHMARKS.md).

## Reproduce the measurements

We measured local clean builds on Linux x86-64 with an AMD Ryzen 9
9950X3D (16 cores, 32 threads), Blood
0.0.23, Clang and LLD 21.1.8, and Lean 4.37.1. The release executable
was built with `BLOOD_JOBS=6` and `BLOOD_THREADS=6`. Blood and Lean
verification overlapped in separate checkouts. These are local results;
timing and resident memory depend on the machine and other work running
on it. For the source identity, in a clean checkout the 408 tracked
non-Markdown files gave `f5c3ced1fd063bd55569104cc5cacb83a04a3324a443e9581ebbea61b4f0a05e`
with `git ls-files --stage -- ':!*.md' | sha256sum`. The distribution
also embeds the [offline guide](#build-identities).

GNU `time` measured the following commands. The first checkout ran the
full Blood workflow, including its own distribution build. The second
built the distribution separately and used the extracted proofs for Lean.
A third clean checkout used that same distribution for the optional run.

| Checkout | Command | Elapsed (s) | Peak RSS (KiB) |
|---|---|---:|---:|
| Blood | `blood run integration/verify.blood` | 747.21 | 9,671,948 |
| Lean | `blood run integration/build.blood -- --dist` | 159.26 | 9,991,852 |
| Lean | `lean --run Verify.lean --external` with proofs and Blood executable | 48.75 | 940,592 |
| Lean, optional | Same command with `--full-artifacts` | 1,664.65 | 3,507,580 |

Both Lean runs include the clean build, audit, [bounded kernel examples](#kernel-replay),
compiled replay, BIR validation, differential tests and the [external kernel check](../lean/README.md#independent-kernel-check).
Including the local clone and archive checks, the Blood workflow took
748.71 seconds and the default certification workflow took 209.49 seconds.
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
| midpoint | 1.362 | 7.231 | 8.70 | 12.15 | 5.31 |
| midpoint_u32 | 1.397 | 7.225 | 8.73 | 12.11 | 5.17 |
| first | 1.542 | 7.811 | 8.59 | 12.09 | 5.07 |
| remaining | 1.585 | 8.368 | 8.71 | 12.02 | 5.28 |
| countdown | 2.133 | 12.664 | 8.88 | 12.07 | 5.94 |
| recede | 2.962 | 19.020 | 8.98 | 12.12 | 6.42 |
| bridge | 1.377 | 6.771 | 8.79 | 12.10 | 4.92 |
| iteration | 1.493 | 7.295 | 8.85 | 12.14 | 4.89 |
| flags | 0.478 | 1.735 | 8.40 | 12.15 | 3.63 |
| halves | 0.739 | 3.122 | 8.79 | 12.15 | 4.22 |
| unsigned | 1.112 | 5.193 | 8.68 | 12.11 | 4.67 |
| execution | 1.202 | 6.004 | 8.64 | 12.16 | 5.00 |
| foundations | 0.601 | 2.309 | 8.72 | 12.11 | 3.84 |
| paths | 0.486 | 1.812 | 8.34 | 12.11 | 3.73 |
| sorting | 2.205 | 12.367 | 8.94 | 12.10 | 5.61 |
| ties | 2.261 | 12.645 | 8.86 | 12.08 | 5.59 |
| search | 3.089 | 17.924 | 8.83 | 12.12 | 5.80 |
| access | 3.650 | 21.867 | 9.11 | 14.09 | 5.99 |
| probes | 3.731 | 22.710 | 9.13 | 14.15 | 6.09 |
| index | 4.974 | 31.221 | 9.32 | 14.03 | 6.28 |
| examples | 4.847 | 30.799 | 9.11 | 14.14 | 6.35 |
| counter_sorts | 2.478 | 13.320 | 8.94 | 12.14 | 5.38 |
| counter_search | 4.090 | 24.993 | 9.07 | 14.09 | 6.11 |
| counter_index | 4.988 | 30.821 | 9.35 | 14.10 | 6.18 |

| OGS/OGP | Blood ms | Lean ms | Blood MiB | Lean MiB | Ratio |
|---|---:|---:|---:|---:|---:|
| unsigned | 1.194 | 5.670 | 9.25 | 12.07 | 4.75 |
| mergesort | 1.730 | 9.693 | 9.60 | 14.06 | 5.60 |
| index | 4.925 | 31.537 | 9.86 | 16.06 | 6.40 |
| examples | 5.308 | 33.599 | 9.98 | 16.06 | 6.33 |
| combined | 5.740 | 37.067 | 10.05 | 16.14 | 6.46 |
| compute | 3.821 | 35.851 | 9.55 | 16.16 | 9.38 |
| transfer | 2.328 | 14.135 | 9.56 | 14.14 | 6.07 |
| views | 5.679 | 36.378 | 10.07 | 16.16 | 6.41 |
| double | 2.244 | 14.565 | 9.47 | 14.03 | 6.49 |
| repeated | 2.533 | 16.423 | 9.63 | 14.09 | 6.48 |
| equiv | 2.621 | 18.465 | 9.55 | 14.07 | 7.04 |
| bisect | 2.832 | 18.252 | 9.72 | 14.03 | 6.45 |
| split | 2.872 | 19.009 | 9.74 | 14.07 | 6.62 |
| bisect-split | 3.267 | 21.985 | 9.80 | 14.14 | 6.73 |
| lower | 7.099 | 54.074 | 10.13 | 18.19 | 7.62 |
| lower_alt | 7.331 | 55.881 | 10.29 | 18.07 | 7.62 |
| lower_swap | 7.756 | 62.170 | 10.37 | 20.10 | 8.02 |
| upper | 7.584 | 55.404 | 10.29 | 18.16 | 7.31 |
| upper_alt | 9.015 | 60.940 | 10.34 | 18.15 | 6.76 |
| upper_swap | 8.956 | 65.554 | 10.36 | 20.03 | 7.32 |
| first_diff | 6.304 | 46.596 | 9.86 | 16.14 | 7.39 |

### Linked source replay

The same measurement method with the [archive commands](OFFLINE.md)
and `--json` gave 161 timed Blood processes. Every report matched the
packaged JSON byte for byte. `equiv --replay` links both implementations.
The last four rows replay counterexamples and require `REFUTED` (exit 1).
All other rows require `PROVED` (exit 0). No proof cache was supplied.

| Report | Median ms | Range ms | Peak RSS MiB |
|---|---:|---:|---:|
| midpoint | 523.396 | 446.565–618.641 | 377.16 |
| midpoint_u32 | 490.977 | 483.883–580.366 | 378.12 |
| first | 502.568 | 473.283–599.102 | 377.80 |
| remaining | 504.199 | 461.349–589.747 | 376.40 |
| countdown | 485.666 | 468.955–544.049 | 376.53 |
| recede | 492.042 | 459.148–556.233 | 377.29 |
| double | 491.518 | 456.598–571.691 | 377.38 |
| repeated | 518.485 | 485.964–553.160 | 375.89 |
| equiv | 858.848 | 744.922–963.529 | 422.50 |
| bisect | 535.709 | 484.901–571.622 | 377.79 |
| split | 511.442 | 445.350–590.790 | 376.95 |
| bisect-split | 862.927 | 765.839–1,053.081 | 416.10 |
| lower | 511.333 | 484.966–580.298 | 377.27 |
| lower_alt | 520.110 | 471.550–607.504 | 377.25 |
| lower_swap | 875.703 | 831.419–959.366 | 414.34 |
| upper | 504.418 | 484.301–574.967 | 379.42 |
| upper_alt | 509.916 | 484.062–592.981 | 378.65 |
| upper_swap | 852.509 | 757.174–973.501 | 416.66 |
| first_diff | 514.615 | 469.773–603.290 | 378.61 |
| tie | 521.155 | 464.602–648.914 | 379.31 |
| bounds | 509.308 | 477.950–632.833 | 377.91 |
| adjacent | 492.636 | 461.804–568.016 | 378.05 |
| first_diff_bug | 497.522 | 468.321–582.113 | 376.32 |

### Blood regression samples

Separately, the [replay runner](../integration/replay.blood) recorded
**56 samples** during full verification. It measures the Blood CLI with
`--json` from the repository root, checks output against the warm-up
and enforces size and work limits. Proof generation, zero-budget cache
checks and goal comparisons are outside the timer.

| Module | Input | Median ms | Range ms | Peak RSS MiB |
|---|---|---:|---:|---:|
| [midpoint](goals/midpoint.txt) | OCS | 1.350 | 1.300–1.434 | 10.81 |
| midpoint | source | 444.003 | 433.707–451.641 | 376.86 |
| [midpoint_u32](goals/midpoint_u32.txt) | OCS | 1.441 | 1.357–1.573 | 10.29 |
| midpoint_u32 | source | 440.558 | 434.616–449.518 | 375.38 |
| [first](goals/first.txt) | OCS | 1.495 | 1.394–1.639 | 10.53 |
| first | source | 442.388 | 432.139–448.818 | 375.41 |
| [index](../math/index.proof) | OCS | 4.727 | 4.599–5.183 | 11.23 |
| index | source | 6.660 | 6.457–7.180 | 15.25 |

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
| foundations | 0.343 | 0.112 | 0.019 | 0.107 | 0.89 | 12.69 |
| paths | 0.140 | 0.037 | 0.009 | 0.035 | 0.37 | 11.79 |
| sorting | 2.913 | 1.401 | 0.136 | 1.556 | 10.48 | 14.82 |
| search | 4.014 | 2.057 | 0.176 | 2.248 | 12.89 | 15.13 |
| access | 4.706 | 2.489 | 0.201 | 2.719 | 17.06 | 15.50 |
| index | 6.623 | 3.524 | 0.280 | 3.914 | 22.01 | 16.19 |
| counter_index | 7.054 | 3.706 | 0.286 | 4.106 | 22.33 | 16.46 |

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
read the linked JSON reports in the archive, or replay a graph:

```sh
build/bin/blood-oath proof bench math/index.proof --json
build/bin/blood-oath proof bench math/combined.proof --dag --json
build/bin/blood-oath proof replay build/bin/proofs/bisect-split.ogs \
  build/bin/proofs/bisect-split.ogp --dag --json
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
bytes in total. `Refusal` used 743,472 KiB of peak RSS. The [driver](../lean/Verify.lean)
starts each replay unit in a fresh process with `-M 4096` and requires
measured peak RSS below **3,670,016 KiB**.

`--full-artifacts` adds 18 [kernel replay units](../lean/README.md#real-proofs-by-lean-kernel-reduction).
All 19 metered units passed. `CallContract` had the highest peak RSS at
3,507,580 KiB. Of the four immutable library units, `ViewPrefix` used the
most memory (3,347,732 KiB). `ViewReplay` checked the three segments
through declaration 394, leaving 1,076,825 of 2,000,000 ticks. The
`nanoda` export grew from 201 roots and 7,226 declarations to 280 roots
and 8,436 declarations.

The slice programs themselves receive compiled Lean validation. In a
separate experiment, kernel reduction of `lower_swap` reached Lean's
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

The archive `blood-oath-0.4.0-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz`
contains 300 files and 21 directories. The build used GNU tar 1.35 and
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
| [Archive README](OFFLINE.md) | `be3c68a717d3edb2016f826e77904782ee14538700c540525b0414f67687ff4d` |
| Blood Oath archive (132,634,621 bytes) | `5bcb086e0369b3d0d2cb9548ecf9595b159aff1782989a444eca0c0d6ff59760` |
| `bin/blood-oath` | `2e451f900ab442bfd2e1d9afae149d84dabe7cff42360715610821f989fb280b` |
| `proofs/SHA256SUMS` | `02a3b4a6c210d0b7f0dd3d8bdf9ec5cf9e746a426454dad38a6fa33758a146e3` |
| `proofs/GRAPHS.sha256` | `30e9cb621493297e37dfbbaaf968938edb4b07c1761a4aa541ab8805a690e190` |
| `proofs/LINKED.sha256` | `a9d2ac0e3cfd1eba3d0d20e21d75ef3475620fa2d721c48a98244aef242f17ec` |

Blood reports the following identities separately. The `compiler` field
describes the compiler stages. Linked subjects bind the actual image and
the matching standard library. See [build history and replay](PROGRESS.md#build-history-and-replay)
for the cross-version checks.

| Report field | Value |
|---|---|
| `compiler` | `c4b3905219f13e6add82f926ebdddf237a392945f58b61f2cd925387e24732d4` |
| `compiler_image` | `690e730b409308cfa3b7806868f2f40bc4aa9edcdb4c50fa9d0b2b7095638497` |
| `std_store` | `041a7012634a38383013187e1d5b60cfca3742fa94ee1d2b62760b751e5fd496` |
| `store_vintage` | `ce5d0f3078a2b946379ae77c2bfd384cce7d0a61c42c5e5d435c86c9df102768` |
