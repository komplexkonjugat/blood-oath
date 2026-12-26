# Blood Oath 0.4.2 measurements

The [byte sieve](PRIMES.md) has a **68,492-byte** proof. Checking its
twelve modules from bytes took **6.64 ms** in Blood and **45.77 ms** in
compiled Lean, a **6.9×** speedup on this workload. Starting from Blood
source took **470 ms**: that includes compiling, linking, reconstructing
the obligations, checking the proof and confirming admission at 6.
These are verification times. The theorem covers all 1,000,001 inputs
without running the sieve on each one.

The [lower-bound search](SLICES.md) took **8.27 ms** in Blood,
**54.15 ms** in Lean and **464 ms** for linked source replay. All three
checks include the midpoint proof and its dependencies.

The [attachment measurements](#attachment-size-and-cost) compare how much
source and elaboration work the same evidence takes to produce. Replay
tables cover **24 standalone pairs, 24 graphs, one OCV2 record, four OCV3
records and 20 BIR files**. For the earlier default kernel replay suite, see the
[0.3.3 measurements](https://github.com/komplexkonjugat/blood-oath/blob/v0.3.3/docs/BENCHMARKS.md).

## Reproduce the measurements

We measured local clean builds on Linux x86-64 with an AMD Ryzen 9
9950X3D (16 cores, 32 threads), Blood
0.0.23, Clang and LLD 21.1.8, and Lean 4.37.1. The release executable
was built with `BLOOD_JOBS=6` and `BLOOD_THREADS=6`. Blood and Lean
verification overlapped in separate checkouts. These are local results;
timing and resident memory depend on the machine and other work running
on it. For the source identity, in a clean checkout the 478 tracked
non-Markdown files gave `c90f2128bbbab341ca4a3df91aec7fc049dca7afadc66c278602f4d00840d092`
with `git ls-files --stage -- ':!*.md' | sha256sum`. The distribution
also embeds the [offline guide](#build-identities).

GNU `time` measured the following commands. The first checkout ran the
full Blood workflow, including its own distribution build. The second
built the distribution separately and used the extracted proofs for Lean.
The [optional kernel measurements](#kernel-replay) used a separate clean Lean build.

| Checkout | Command | Elapsed (s) | Peak RSS (KiB) |
|---|---|---:|---:|
| Blood | `blood run integration/verify.blood` | 747.61 | 10,193,540 |
| Lean | `blood run integration/build.blood -- --dist` | 162.30 | 9,941,036 |
| Lean | `lean --run Verify.lean --external` with proofs and Blood executable | 59.93 | 957,760 |

The default Lean run includes the clean build, audit, [bounded kernel examples](#kernel-replay),
compiled replay, BIR validation, differential tests and the [external kernel check](../lean/README.md#independent-kernel-check).
Including checkout preparation and archive checks, the Blood workflow took
748.53 seconds and the default certification workflow took 223.16 seconds.
An [offline run](OFFLINE.md#independent-checks) with the same proofs and
no Blood executable took 42.65 seconds, with a peak RSS of 955,452 KiB.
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

One warm-up and seven measured rounds gave 672 timed processes. We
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
| midpoint | 1.540 | 7.664 | 8.78 | 12.22 | 4.98 |
| midpoint_u32 | 1.557 | 7.925 | 8.80 | 12.14 | 5.09 |
| first | 1.694 | 8.604 | 8.74 | 12.15 | 5.08 |
| remaining | 1.853 | 8.939 | 8.80 | 12.14 | 4.82 |
| countdown | 2.690 | 14.374 | 9.04 | 12.14 | 5.34 |
| recede | 3.856 | 20.564 | 8.98 | 12.12 | 5.33 |
| bridge | 1.614 | 7.308 | 8.80 | 12.15 | 4.53 |
| iteration | 1.633 | 8.056 | 8.80 | 12.13 | 4.93 |
| flags | 0.581 | 1.887 | 8.38 | 12.20 | 3.25 |
| halves | 0.822 | 3.370 | 8.83 | 12.15 | 4.10 |
| unsigned | 1.281 | 5.673 | 8.73 | 12.21 | 4.43 |
| execution | 1.437 | 6.908 | 8.86 | 12.12 | 4.81 |
| foundations | 0.688 | 2.793 | 8.69 | 12.15 | 4.06 |
| paths | 0.684 | 2.179 | 8.59 | 12.20 | 3.19 |
| sorting | 2.615 | 15.639 | 9.25 | 12.17 | 5.98 |
| ties | 2.838 | 13.768 | 9.04 | 12.14 | 4.85 |
| search | 3.581 | 22.959 | 8.99 | 12.23 | 6.41 |
| access | 4.634 | 26.847 | 9.24 | 14.15 | 5.79 |
| probes | 4.695 | 32.770 | 9.23 | 14.20 | 6.98 |
| index | 5.970 | 33.052 | 9.16 | 14.15 | 5.54 |
| examples | 5.890 | 40.441 | 9.38 | 14.21 | 6.87 |
| counter_sorts | 3.324 | 15.300 | 8.77 | 12.15 | 4.60 |
| counter_search | 4.913 | 26.960 | 9.23 | 14.16 | 5.49 |
| counter_index | 5.983 | 36.302 | 9.18 | 14.25 | 6.07 |

| OGS/OGP | Blood ms | Lean ms | Blood MiB | Lean MiB | Ratio |
|---|---:|---:|---:|---:|---:|
| unsigned | 1.456 | 6.982 | 9.12 | 12.23 | 4.79 |
| mergesort | 2.308 | 10.583 | 9.43 | 14.08 | 4.59 |
| index | 5.982 | 39.946 | 9.93 | 16.21 | 6.68 |
| examples | 6.066 | 38.425 | 10.02 | 16.14 | 6.33 |
| combined | 6.361 | 50.287 | 10.00 | 16.20 | 7.91 |
| compute | 5.454 | 38.836 | 9.49 | 16.23 | 7.12 |
| transfer | 2.636 | 15.032 | 9.49 | 14.10 | 5.70 |
| views | 6.223 | 42.969 | 9.91 | 16.21 | 6.91 |
| primes | 3.854 | 20.721 | 9.48 | 14.14 | 5.38 |
| double | 2.968 | 21.755 | 9.31 | 14.14 | 7.33 |
| repeated | 3.226 | 18.539 | 9.60 | 14.23 | 5.75 |
| equiv | 3.380 | 18.980 | 9.50 | 14.23 | 5.62 |
| bisect | 3.149 | 25.410 | 9.67 | 14.13 | 8.07 |
| split | 3.528 | 22.545 | 9.78 | 14.15 | 6.39 |
| bisect-split | 4.593 | 23.823 | 9.69 | 14.14 | 5.19 |
| trial | 6.101 | 41.573 | 9.79 | 16.17 | 6.81 |
| sieve | 6.637 | 45.766 | 9.93 | 16.14 | 6.90 |
| lower | 8.274 | 54.153 | 10.18 | 18.11 | 6.55 |
| lower_alt | 8.096 | 54.992 | 10.10 | 18.23 | 6.79 |
| lower_swap | 8.341 | 59.447 | 10.29 | 20.10 | 7.13 |
| upper | 8.443 | 63.158 | 10.30 | 18.14 | 7.48 |
| upper_alt | 8.465 | 63.835 | 10.31 | 18.21 | 7.54 |
| upper_swap | 8.688 | 64.383 | 10.29 | 20.21 | 7.41 |
| first_diff | 6.912 | 45.722 | 10.01 | 16.17 | 6.61 |

### Linked source replay

The same measurement method with the [archive commands](OFFLINE.md)
and `--json` gave 182 timed Blood processes. Every report matched the
packaged JSON byte for byte. `equiv --replay` links both implementations.
The last five rows replay counterexamples and require `REFUTED` (exit 1).
All other rows require `PROVED` (exit 0). No proof cache was supplied.

| Report | Median ms | Range ms | Peak RSS MiB |
|---|---:|---:|---:|
| midpoint | 443.121 | 428.490–573.353 | 375.95 |
| midpoint_u32 | 444.409 | 430.064–596.420 | 377.77 |
| first | 454.151 | 438.785–579.532 | 375.89 |
| remaining | 433.837 | 423.296–571.273 | 376.11 |
| countdown | 447.895 | 432.307–575.604 | 377.20 |
| recede | 441.567 | 427.243–576.423 | 375.83 |
| double | 457.631 | 432.628–576.914 | 376.46 |
| repeated | 436.447 | 432.034–569.231 | 373.05 |
| equiv | 740.285 | 700.807–949.784 | 419.12 |
| bisect | 456.240 | 436.966–598.296 | 375.73 |
| split | 451.076 | 434.859–540.097 | 374.74 |
| bisect-split | 745.807 | 711.826–926.698 | 407.23 |
| trial | 452.226 | 432.400–593.184 | 375.68 |
| sieve | 469.938 | 458.710–630.106 | 465.53 |
| lower | 463.955 | 449.768–612.974 | 377.30 |
| lower_alt | 464.598 | 445.518–603.095 | 376.40 |
| lower_swap | 758.497 | 720.833–943.219 | 410.31 |
| upper | 452.637 | 441.887–607.865 | 378.48 |
| upper_alt | 454.443 | 446.399–583.887 | 376.84 |
| upper_swap | 729.098 | 716.898–962.326 | 423.39 |
| first_diff | 461.001 | 448.787–579.179 | 376.22 |
| stride | 460.921 | 449.556–586.499 | 467.41 |
| tie | 450.281 | 440.525–588.018 | 376.61 |
| bounds | 451.931 | 447.398–603.285 | 376.14 |
| adjacent | 472.645 | 440.020–620.939 | 375.88 |
| first_diff_bug | 463.135 | 444.787–611.183 | 375.65 |

### Blood regression samples

Separately, the [replay runner](../integration/replay.blood) recorded
**56 samples** during full verification. It measures the Blood CLI with
`--json` from the repository root, checks output against the warm-up
and enforces size and work limits. Proof generation, zero-budget cache
checks and goal comparisons are outside the timer.

| Module | Input | Median ms | Range ms | Peak RSS MiB |
|---|---|---:|---:|---:|
| [midpoint](goals/midpoint.txt) | OCS | 1.474 | 1.331–1.569 | 10.84 |
| midpoint | source | 439.932 | 434.894–453.781 | 377.21 |
| [midpoint_u32](goals/midpoint_u32.txt) | OCS | 1.461 | 1.357–1.752 | 10.64 |
| midpoint_u32 | source | 435.446 | 432.378–445.258 | 374.41 |
| [first](goals/first.txt) | OCS | 1.682 | 1.583–2.038 | 10.72 |
| first | source | 443.713 | 437.318–446.177 | 375.35 |
| [index](../math/index.proof) | OCS | 5.775 | 5.310–6.509 | 11.52 |
| index | source | 7.980 | 7.143–8.970 | 15.36 |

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

The [phase runner](../integration/bench.blood) records **56 samples**.
`proof bench` reads the sources first. The timer for elaboration includes
parsing and construction of the term tables. Check starts an empty kernel.
Encode constructs the evidence and its integrity fields. Replay decodes
that evidence and checks it against the in-memory specification in another
empty kernel. These intervals exclude process startup and file I/O.

| Module | Elaborate ms | Check ms | Encode ms | Replay ms | Heap MiB | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|---:|
| foundations | 0.311 | 0.121 | 0.017 | 0.115 | 0.89 | 13.30 |
| paths | 0.144 | 0.039 | 0.010 | 0.037 | 0.37 | 12.02 |
| sorting | 3.118 | 1.578 | 0.140 | 1.738 | 10.49 | 15.12 |
| search | 4.255 | 2.383 | 0.180 | 2.547 | 12.90 | 15.77 |
| access | 5.133 | 2.949 | 0.205 | 3.153 | 17.07 | 15.57 |
| index | 7.167 | 4.138 | 0.302 | 4.399 | 22.02 | 16.51 |
| counter_index | 7.241 | 4.299 | 0.282 | 4.551 | 22.34 | 16.63 |
| primes | 3.866 | 1.995 | 0.166 | 2.254 | 13.00 | 15.49 |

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
include framing. Fuel measures deterministic work; the [Lean checker](../lean/Tests.lean#L135-L157)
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
are checked once per graph. The first nine rows are [pinned mathematical
graphs](../integration/graphs.sha256). The last 15 are linked proofs or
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
| primes | 15 | 235 | 174 | 17,610 | 437,839 | 5,277 | 16,320 | 39,785 | 475,342 |
| double | 4 | 210 | 155 | 14,785 | 301,762 | 4,686 | 13,594 | 31,561 | 333,995 |
| repeated | 6 | 236 | 166 | 16,867 | 366,407 | 5,830 | 16,497 | 35,579 | 402,754 |
| equiv | 8 | 239 | 169 | 17,409 | 379,502 | 5,830 | 17,338 | 36,943 | 417,621 |
| bisect | 8 | 265 | 176 | 18,633 | 406,394 | 6,644 | 19,823 | 37,889 | 444,367 |
| split | 8 | 267 | 176 | 18,653 | 422,157 | 6,680 | 20,097 | 37,647 | 458,461 |
| bisect-split | 11 | 280 | 182 | 20,317 | 498,173 | 7,421 | 23,268 | 40,845 | 539,899 |
| trial | 9 | 304 | 207 | 25,332 | 1,013,737 | 9,042 | 23,256 | 57,647 | 1,130,608 |
| sieve | 12 | 342 | 231 | 30,161 | 1,089,941 | 10,803 | 28,668 | 68,492 | 1,223,090 |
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

### Prime counting

The [mathematical proof](../math/primes.proof) contributes 33 declarations,
3,848 nodes and 176,523 checking ticks to each positive proof. The two
implementations share the square and counting lemmas. They use different
domains and different loop proofs. These costs include all dependencies:

| Proof | Blood fuel | Of which conversion | Largest conversion in a single declaration | Ticks |
|---|---:|---:|---|---:|
| `primes` | 437,839 | 383,781 | `find_witness` | 47,992 |
| `trial` | 1,013,737 | 894,417 | `live` | 147,845 |
| `sieve` | 1,089,941 | 945,635 | `entry` | 111,051 |

Each [trial](../examples/primes/trial.proof) and [sieve](../examples/primes/sieve.proof)
attachment is six lines. Most of the argument lives in imported files.
The table splits the checking work by graph module, starting after
`machine`, the frozen specification and `loops` (modules 0–2). Lines
include imports, comments and blanks. Each proof uses the shared row once.

| Proof sources | Module indices | Lines | Nodes | Blood fuel | Of which conversion |
|---|---|---:|---:|---:|---:|
| Both: `primes`, `bounds`, `counting` | 3–5 | 331 | 7,506 | 352,621 | 281,993 |
| Trial: `divisors`, `candidates` | 6–7 | 140 | 2,294 | 124,755 | 114,081 |
| Trial: `entry` and `live` | 8 | 6 | 491 | 253,561 | 250,577 |
| Sieve: `marks`, `scan`, `crossing`, `row`, `outer` | 6–10 | 314 | 6,353 | 272,491 | 241,669 |
| Sieve: `entry` and `live` | 11 | 6 | 1,265 | 182,053 | 174,223 |

For example, checking the two trial attachments costs more fuel than
checking both trial-specific loop modules together. To inspect each
declaration, including the conversion work on the reconstructed goals:

```sh
for name in trial sieve; do
  p=build/bin/proofs/$name
  build/bin/blood-oath proof replay --dag "$p.ogs" "$p.ogp" --costs --json |
    jq '.costs.checking.modules[3:][] | .index as $i | .declarations[] |
        [$i, .name, .work.nodes, .work.fuel, .work.conversion_fuel]'
done
```

The [wrong stride](PRIMES.md#the-wrong-stride) gives a 42,444-byte
`OCV2` record and 2,635-byte BIR envelope. Its three-module graph
(206 declarations, 13,969 nodes) uses 397,929 Blood ticks, including
365,083 in conversion, and peaks at 24,626 arena nodes.
[Compiled Lean](../lean/Checks/PrimeTests.lean) checks that graph at
417,306 ticks, refuses it at 417,305 and separately reproduces the
return of 4 at input 6.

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
Fourteen BIR observations allow 504 steps over 7,720 bytes, within
the separate caps of 512 steps and 8,192 bytes. `Refusal` used
848,524 KiB of peak RSS. The [driver](../lean/Verify.lean)
starts each replay unit in a fresh process with `-M 4096` and requires
measured peak RSS below **3,670,016 KiB**.

`--full-artifacts` adds 18 [kernel replay units](../lean/README.md#real-proofs-by-lean-kernel-reduction).
The clean `lean --run Verify.lean --external --full-artifacts` run with
proofs and the Blood executable took 1,740.40 seconds. All 19 metered
units passed. `CallContract` had the highest peak RSS at 3,517,412 KiB,
152,604 KiB below the limit. Of the four immutable library units,
`ViewPrefix` used the most memory (3,361,212 KiB). `ViewReplay` checked
the three segments through declaration 394, leaving 1,076,825 of
2,000,000 ticks. The `nanoda` export grew from 232 roots and 7,596
declarations to 311 roots and 8,806 declarations.

The distributed prime and slice programs receive compiled Lean validation. In a
separate 0.4.0 experiment, kernel reduction of `lower_swap` reached Lean's
memory limit at declaration 434, in the caller proof shared with `lower`.
This experiment is outside the optional suite.

## Failure boundaries

- The [core limits](../kernel/RULES.md#ordered-modules) allow 32,768 nodes
  and 2,000,000 checking ticks per module. The [graph limits](../kernel/RULES.md#checked-imports)
  also apply to the aggregate. `combined` exceeds the standalone node
  limit but fits as 27 modules. Each retains the individual allowance.
- The [phase gates](../integration/bench.blood#L19-L49) require at most
  940,000 Blood checking ticks and 16,000 peak nodes for `counter_index`,
  plus 800,000 ticks and 16,650 peak nodes for elaboration. The measured
  elaboration used 758,823 ticks and 15,847 peak nodes. The independent
  Lean gate is 976,000 ticks. For the flattened `primes` module, the
  gates allow 18,500 nodes, 306,000 elaboration ticks and 460,000
  checking ticks. The [linked tests](../integration/prime_tests.blood)
  also pin the exact cost and peak for each of the three prime graphs.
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

The archive `blood-oath-0.4.2-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz`
contains 345 files and 22 directories. The build used GNU tar 1.35 and
gzip 1.14 with [normalized metadata](../integration/build.blood#L376-L385).
The [release checks](PROGRESS.md#reproduction) compare the extracted proofs
with the installed pairs and verify all three manifests.

The two clean checkouts produced byte-identical archives, including the
sealed store, 26 JSON reports and all 121 files covered by the proof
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
| [Archive README](OFFLINE.md) | `ebeb3f472804cfb1f291c5cb0ce7b6bbc5fbeff9d2e93fb2add0b0ab8d5ffac6` |
| Blood Oath archive (132,849,877 bytes) | `eebc3b57a477f9d246bb9c3e57fcc69ad6a2d3de11be9d9f80dba1fe2b87e050` |
| `bin/blood-oath` | `c8972bf893506a081b9a2245d6f341981ec7da7e7f1f34d135a6d702496ea521` |
| `proofs/SHA256SUMS` | `02a3b4a6c210d0b7f0dd3d8bdf9ec5cf9e746a426454dad38a6fa33758a146e3` |
| `proofs/GRAPHS.sha256` | `f199099216aa5e06fb1e7c118d84e4a91f178067205c6df0c31bfac711436de3` |
| `proofs/LINKED.sha256` | `4de8c17d2bfd3df1475dda15e69300f6065c69d22d569da6af25959ca9778e50` |

Blood reports the following identities separately. The `compiler` field
describes the compiler stages. Linked subjects bind the actual image and
the matching standard library. See [build history and replay](PROGRESS.md#build-history-and-replay)
for the cross-version checks.

| Report field | Value |
|---|---|
| `compiler` | `c4b3905219f13e6add82f926ebdddf237a392945f58b61f2cd925387e24732d4` |
| `compiler_image` | `60aba7e58f150f03216def4899c52afd894690cedbd6aa548e2f1d57b5b30d60` |
| `std_store` | `0be60d3939be1539ee2172e5db8d8c71323f992c68766fd5f00005460a84f873` |
| `store_vintage` | `ce5d0f3078a2b946379ae77c2bfd384cce7d0a61c42c5e5d435c86c9df102768` |
