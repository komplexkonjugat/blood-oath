# Blood Oath 0.5.0 measurements

The [packed sieve](PRIMES.md) has a **96,958-byte certificate**.
Standalone Check took **11.42 ms** in Blood. Full Replay from source
took **552 ms**, including compilation, linking, reconstruction of the
obligations, proof checking and a run on the admission witness, 6.
The proof covers every input through 10,000,000.

The [substitution](PRIMES.md#check-the-full-domain-substitution) includes
trial division, the packed sieve and the proof that they agree.
Standalone Check took **13.90 ms** and Replay from both sources took
**933 ms**. These times measure verification. They do not measure how
long either algorithm takes to count primes through 10,000,000.

The [attachment measurements](#attachment-size-and-cost) compare how much
source and elaboration work the same certificates take to produce.
The distribution contains **24 standalone pairs, 27 graphs, six
counterexamples and 22 BIR files**. For the earlier kernel suite, see the
[0.3.3 measurements](https://github.com/komplexkonjugat/blood-oath/blob/v0.3.3/docs/BENCHMARKS.md).

## Reproduce the measurements

We measured local clean builds on Linux x86-64 with an AMD Ryzen 9
9950X3D (16 cores, 32 threads), Blood
0.0.23, Clang and LLD 21.1.8, and Lean 4.37.1. The release executable
was built with `BLOOD_JOBS=6` and `BLOOD_THREADS=6`. Blood and Lean
verification overlapped in separate checkouts. These are local results;
timing and resident memory depend on the machine and other work running
on it. For the source identity, in a clean checkout the 540 tracked
non-Markdown files gave `4456a6c8b9dc83a1e7e0cd90e41c7556c7ba12a7fe0d45e6d5eeb846706c4799`
with `git ls-files --stage -- ':!*.md' | sha256sum`. The distribution
also embeds the [offline guide](#build-identities).

GNU `time` measured the following commands. The first checkout ran the
full Blood workflow, including its own distribution build. The second
built the distribution separately and used the extracted proofs for Lean.
The [optional kernel measurements](#kernel-replay) used a separate clean Lean build.

| Checkout | Command | Elapsed (s) | Peak RSS (KiB) |
|---|---|---:|---:|
| Blood | `blood run integration/verify.blood` | 571.36 | 9,667,588 |
| Lean | `blood run integration/build.blood -- --dist` | 538.21 | 9,416,752 |
| Lean | `lean --run Verify.lean --external` with proofs and Blood executable | 75.46 | 953,468 |

The default Lean run includes the clean build, audit, [bounded kernel examples](#kernel-replay),
compiled checks, BIR validation, differential tests and the [external kernel check](../lean/README.md#independent-kernel-check).
Including checkout preparation and archive checks, the Blood workflow took
572.31 seconds and the default Lean workflow took 614.65 seconds.
An [offline run](OFFLINE.md#independent-checks) with the same proofs and
no Blood executable took 52.82 seconds, with a peak RSS of 954,580 KiB.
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

<a id="whole-process-replay"></a>

## Whole-process measurements

### Standalone Check and full source Replay

The [README comparison](../README.md#standalone-check-and-source-replay) uses
the release `blood-oath` and our independent Lean reference checker
(`oath-replay`) on **identical** statement and certificate files from
the extracted archive. Each standalone Check starts from an empty proof
environment and checks the mathematics without invoking a compiler or
solver. Source Replay recompiles and links the Blood program, rebuilds
the obligations, checks the certificate and runs the admission witness.
Pure mathematical modules and graphs have no Blood program to link.
All timings include startup and exclude independent BIR validation,
Lean elaboration, Lean kernel reductions and `nanoda`.

After one warm-up, seven rounds gave 714 timed standalone processes. We
reversed the order of the commands each round. A small C parent timed
`posix_spawn` through `wait4` with `CLOCK_MONOTONIC`, redirecting stdout
to a file and giving each child only `PATH=/nonexistent`. We checked
status and byte-for-byte agreement with that command's warm-up outside
the timer. The tables give medians of wall time and standalone peak
resident memory separately. Peak RSS from `wait4` can include memory
inherited before `exec`. These runs used the normal CPU affinity of the
host, with other verification jobs running concurrently.

For example, after [verification](PROGRESS.md#reproduction), the two
command pairs are:

```sh
p=build/bin/proofs
env -i PATH=/nonexistent build/bin/blood-oath proof replay "$p/midpoint_u32.ocs" "$p/midpoint_u32.ocp"
env -i PATH=/nonexistent lean/.lake/build/bin/oath-replay "$p/midpoint_u32.ocs" "$p/midpoint_u32.ocp"
env -i PATH=/nonexistent build/bin/blood-oath proof replay --dag "$p/lower.ogs" "$p/lower.ogp"
env -i PATH=/nonexistent lean/.lake/build/bin/oath-replay --dag "$p/lower.ogs" "$p/lower.ogp"
```

| OCS/OCP | Blood Check ms | Source Replay ms | Independent Lean reference checker ms | Blood MiB | Reference checker MiB |
|---|---:|---:|---:|---:|---:|
| midpoint | 1.641 | 560.979 | 8.181 | 9.07 | 11.99 |
| midpoint_u32 | 1.734 | 550.627 | 7.742 | 9.12 | 12.05 |
| first | 1.740 | 544.662 | 8.476 | 8.98 | 12.07 |
| remaining | 1.889 | 540.248 | 9.322 | 9.07 | 11.96 |
| countdown | 2.637 | 545.776 | 13.497 | 9.26 | 11.96 |
| recede | 3.618 | 562.334 | 19.872 | 9.24 | 11.93 |
| bridge | 1.640 | N/A | 7.356 | 9.01 | 11.95 |
| iteration | 1.814 | N/A | 8.130 | 9.16 | 12.00 |
| flags | 0.576 | N/A | 2.352 | 8.69 | 11.93 |
| halves | 0.957 | N/A | 3.993 | 9.02 | 11.89 |
| unsigned | 1.453 | N/A | 5.963 | 9.16 | 11.95 |
| execution | 1.640 | N/A | 6.882 | 8.96 | 11.93 |
| foundations | 0.749 | N/A | 2.966 | 9.07 | 11.98 |
| paths | 0.645 | N/A | 2.576 | 8.79 | 11.93 |
| sorting | 2.731 | N/A | 13.477 | 9.39 | 11.91 |
| ties | 2.750 | N/A | 13.719 | 9.18 | 12.04 |
| search | 3.700 | N/A | 19.105 | 9.29 | 12.00 |
| access | 4.219 | N/A | 23.646 | 9.49 | 14.01 |
| probes | 4.394 | N/A | 23.939 | 9.46 | 13.93 |
| index | 5.718 | N/A | 31.643 | 9.51 | 13.90 |
| examples | 5.822 | N/A | 32.096 | 9.44 | 13.93 |
| counter_sorts | 3.029 | N/A | 14.688 | 9.20 | 12.02 |
| counter_search | 4.914 | N/A | 26.882 | 9.46 | 13.94 |
| counter_index | 5.942 | N/A | 33.346 | 9.75 | 13.93 |

| OGS/OGP | Blood Check ms | Source Replay ms | Independent Lean reference checker ms | Blood MiB | Reference checker MiB |
|---|---:|---:|---:|---:|---:|
| unsigned | 1.463 | N/A | 6.549 | 9.54 | 11.99 |
| mergesort | 2.213 | N/A | 10.390 | 9.78 | 13.99 |
| index | 5.944 | N/A | 34.003 | 10.24 | 15.95 |
| examples | 5.777 | N/A | 34.627 | 10.30 | 16.00 |
| combined | 6.486 | N/A | 39.529 | 10.32 | 15.95 |
| compute | 4.771 | N/A | 35.358 | 9.92 | 15.92 |
| transfer | 2.765 | N/A | 14.907 | 9.90 | 13.94 |
| views | 6.096 | N/A | 37.996 | 10.35 | 16.08 |
| primes | 3.482 | N/A | 19.490 | 9.80 | 14.07 |
| words | 3.168 | N/A | 17.634 | 9.79 | 13.94 |
| double | 2.767 | 538.085 | 15.129 | 9.84 | 13.93 |
| repeated | 3.081 | 552.321 | 17.545 | 9.78 | 13.93 |
| equiv | 3.103 | 885.479 | 17.978 | 9.79 | 14.00 |
| bisect | 3.254 | 557.878 | 19.290 | 10.04 | 14.01 |
| split | 3.453 | 549.534 | 20.086 | 10.15 | 13.92 |
| bisect-split | 3.886 | 898.054 | 22.717 | 10.17 | 13.96 |
| trial | 6.050 | 557.240 | 40.154 | 10.03 | 15.95 |
| sieve | 6.599 | 575.049 | 44.153 | 10.27 | 15.91 |
| packed | 11.417 | 552.310 | 78.058 | 10.59 | 16.08 |
| trial-packed | 13.902 | 933.022 | 93.758 | 10.74 | 17.93 |
| lower | 8.087 | 560.261 | 54.983 | 10.53 | 18.06 |
| lower_alt | 8.208 | 558.083 | 54.375 | 10.64 | 18.07 |
| lower_swap | 8.692 | 941.402 | 56.574 | 10.70 | 20.09 |
| upper | 8.345 | 570.004 | 54.579 | 10.53 | 18.04 |
| upper_alt | 8.281 | 563.933 | 54.624 | 10.61 | 17.94 |
| upper_swap | 8.813 | 929.797 | 57.642 | 10.53 | 20.09 |
| first_diff | 6.875 | 554.665 | 44.624 | 10.28 | 16.05 |

### Linked source Replay

The same measurement method with the [archive commands](OFFLINE.md)
and `--json` gave 203 timed Blood processes. Every report matched the
packaged JSON byte for byte. `equiv --replay` links both implementations.
The last six rows include the time to reproduce each counterexample in
Blood's evaluator (`blood.eval`) and require `REFUTED` (exit 1).
All other rows require `PROVED` (exit 0). No evidence cache was supplied.

| Report | Median ms | Range ms | Peak RSS MiB |
|---|---:|---:|---:|
| midpoint | 560.979 | 531.662–572.893 | 382.34 |
| midpoint_u32 | 550.627 | 534.773–569.885 | 380.39 |
| first | 544.662 | 529.956–588.100 | 379.27 |
| remaining | 540.248 | 524.355–562.243 | 377.63 |
| countdown | 545.776 | 517.554–551.398 | 376.18 |
| recede | 562.334 | 529.789–575.750 | 377.46 |
| double | 538.085 | 527.417–563.844 | 376.58 |
| repeated | 552.321 | 529.979–584.836 | 377.22 |
| equiv | 885.479 | 869.526–923.560 | 418.98 |
| bisect | 557.878 | 547.707–600.582 | 378.82 |
| split | 549.534 | 529.727–573.058 | 376.88 |
| bisect-split | 898.054 | 883.931–928.016 | 410.91 |
| trial | 557.240 | 531.520–572.103 | 378.20 |
| sieve | 575.049 | 555.044–595.922 | 469.61 |
| packed | 552.310 | 535.956–584.436 | 401.03 |
| trial-packed | 933.022 | 895.471–972.462 | 427.99 |
| lower | 560.261 | 538.901–571.328 | 381.06 |
| lower_alt | 558.083 | 540.491–563.911 | 380.16 |
| lower_swap | 941.402 | 927.948–1008.195 | 406.01 |
| upper | 570.004 | 543.808–591.874 | 378.26 |
| upper_alt | 563.933 | 543.260–590.960 | 380.16 |
| upper_swap | 929.797 | 900.583–943.446 | 404.39 |
| first_diff | 554.665 | 550.811–592.915 | 377.99 |
| stride | 568.761 | 537.634–583.548 | 470.00 |
| mask | 566.583 | 551.163–600.312 | 430.11 |
| tie | 566.172 | 542.605–598.838 | 379.52 |
| bounds | 545.469 | 537.004–577.113 | 380.27 |
| adjacent | 561.406 | 551.809–568.201 | 380.13 |
| first_diff_bug | 546.191 | 544.790–573.860 | 380.69 |

The compiler can use multiple cores. With one logical CPU, the medians
for `packed` were 11.57 ms for standalone Blood Check and 1,363 ms for
source Replay. For `trial-packed` they were 13.49 ms and 2,129 ms,
respectively.

### Blood regression samples

Separately, the [replay runner](../integration/replay.blood) recorded
**56 samples** during full verification. It measures the Blood CLI with
`--json` from the repository root, checks output against the warm-up
and enforces size and work limits. Proof generation, zero-budget cache
checks and goal comparisons are outside the timer.

| Module | Input | Median ms | Range ms | Peak RSS MiB |
|---|---|---:|---:|---:|
| [midpoint](goals/midpoint.txt) | OCS | 1.590 | 1.536–1.993 | 10.59 |
| midpoint | source | 512.899 | 504.362–563.213 | 378.57 |
| [midpoint_u32](goals/midpoint_u32.txt) | OCS | 1.591 | 1.523–1.684 | 10.64 |
| midpoint_u32 | source | 496.334 | 487.044–507.804 | 376.58 |
| [first](goals/first.txt) | OCS | 1.891 | 1.679–2.057 | 10.46 |
| first | source | 497.254 | 481.417–513.073 | 378.59 |
| [index](../math/index.proof) | OCS | 5.460 | 5.345–5.822 | 11.00 |
| index | source | 7.561 | 7.380–7.664 | 14.98 |

OCS rows measure standalone Check. For `index`, the source row reconstructs
mathematical definitions and statements from `.proof` files, skipping
theorem bodies. The other three source rows measure full Replay against
Blood functions. For example:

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
Encode constructs the certificate and its integrity fields. The benchmark's
`replay_ns` phase decodes that certificate and checks it against the
in-memory specification in another empty kernel. These intervals exclude
process startup, file I/O and Blood source compilation.

| Module | Elaborate ms | Check ms | Encode ms | Decode and check ms | Heap MiB | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|---:|
| foundations | 0.346 | 0.131 | 0.019 | 0.124 | 0.89 | 12.73 |
| paths | 0.158 | 0.043 | 0.011 | 0.039 | 0.37 | 11.69 |
| sorting | 3.367 | 1.649 | 0.141 | 1.782 | 10.49 | 14.60 |
| search | 4.658 | 2.440 | 0.183 | 2.606 | 12.90 | 14.95 |
| access | 5.593 | 3.146 | 0.214 | 3.320 | 17.07 | 15.24 |
| index | 7.616 | 4.321 | 0.293 | 4.657 | 22.02 | 16.08 |
| counter_index | 8.122 | 4.542 | 0.300 | 4.837 | 22.34 | 15.93 |
| primes | 4.060 | 2.145 | 0.175 | 2.335 | 13.00 | 15.00 |

Heap counts bytes allocated on the measuring thread during all four
phases, even if subsequently freed. RSS is the process high-water mark
sampled after the second check. It includes code, runtime, input and other resident
pages. Each row includes the import closure; the rows overlap.

## Attachment size and cost

We checked the same [binary search](../examples/slices/lower_short.proof),
[two-slice comparison](../examples/slices/first_diff_short.proof) and
[count](../examples/slices/count_lt_short.proof) with explicit signatures
and with `attach`. Each pair produced **identical `.ogs` and `.ogp` bytes**.
The [regression test](../integration/authoring_tests.blood) compares the
files and checking costs, then repeats the check via source Replay and a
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
and a certificate (OCP). The first six rows are linked programs. The
other 18 are [pinned mathematical modules](../integration/proofs.sha256).
`midpoint` here names the byte function, distinct from the mathematical
`math/midpoint.proof` used in the search library.

Nodes count the statement, transparent definition and proof tables.
Peak counts live Blood checker nodes including scratch terms. The checker
discards opaque bodies after checking each declaration. The byte counts
include framing. Fuel measures deterministic work; the [independent Lean reference checker](../lean/Tests.lean#L136-L158)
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
are checked once per graph. The first ten rows are [pinned mathematical
graphs](../integration/graphs.sha256). The last 17 are linked proofs or
comparisons. See [graph checks](../lean/README.md#graph-replay) for conversion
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
| words | 15 | 235 | 172 | 17,272 | 380,525 | 5,552 | 16,366 | 38,700 | 407,692 |
| double | 4 | 210 | 155 | 14,785 | 301,762 | 4,686 | 13,594 | 31,561 | 333,995 |
| repeated | 6 | 236 | 166 | 16,867 | 366,407 | 5,830 | 16,497 | 35,579 | 402,754 |
| equiv | 8 | 239 | 169 | 17,409 | 379,502 | 5,830 | 17,338 | 36,943 | 417,621 |
| bisect | 8 | 265 | 176 | 18,633 | 406,394 | 6,644 | 19,823 | 37,889 | 444,367 |
| split | 8 | 267 | 176 | 18,653 | 422,157 | 6,680 | 20,097 | 37,647 | 458,461 |
| bisect-split | 11 | 280 | 182 | 20,317 | 498,173 | 7,421 | 23,268 | 40,845 | 539,899 |
| trial | 9 | 304 | 207 | 25,332 | 1,013,737 | 9,042 | 23,256 | 57,647 | 1,130,608 |
| sieve | 12 | 342 | 231 | 30,161 | 1,089,941 | 10,803 | 28,668 | 68,492 | 1,223,090 |
| packed | 17 | 416 | 287 | 40,983 | 2,230,945 | 16,591 | 37,595 | 96,958 | 2,499,609 |
| trial-packed | 21 | 443 | 298 | 45,201 | 2,673,657 | 17,721 | 44,595 | 105,914 | 2,968,067 |
| lower | 10 | 440 | 284 | 42,451 | 1,340,937 | 15,461 | 46,735 | 89,856 | 1,431,431 |
| lower_alt | 10 | 440 | 284 | 42,275 | 1,334,933 | 15,461 | 46,400 | 89,574 | 1,425,064 |
| lower_swap | 13 | 447 | 290 | 44,159 | 1,387,621 | 16,167 | 51,446 | 91,742 | 1,480,384 |
| upper | 10 | 440 | 284 | 42,451 | 1,336,419 | 15,429 | 46,736 | 89,854 | 1,424,159 |
| upper_alt | 10 | 440 | 284 | 42,275 | 1,330,415 | 15,429 | 46,401 | 89,572 | 1,417,792 |
| upper_swap | 13 | 447 | 290 | 44,159 | 1,383,103 | 16,167 | 51,450 | 91,740 | 1,473,112 |
| first_diff | 6 | 415 | 269 | 37,096 | 1,045,589 | 13,014 | 36,982 | 80,050 | 1,117,087 |

To inspect these counts, run `proof bench` on mathematical sources,
read the linked JSON reports in the archive, or check a graph. The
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
3,848 nodes and 176,523 checking ticks to each positive proof. Trial
division and the packed sieve have the same Oath. The byte sieve has
a smaller domain. All three share the square and counting lemmas.
These costs include all dependencies:

| Proof | Blood fuel | Of which conversion | Largest conversion in a single declaration | Ticks |
|---|---:|---:|---|---:|
| `primes` | 437,839 | 383,781 | `find_witness` | 47,992 |
| `words` | 380,525 | 337,593 | `divmod_eq` | 21,301 |
| `trial` | 1,013,737 | 894,417 | `live` | 147,845 |
| `sieve` | 1,089,941 | 945,635 | `entry` | 111,051 |
| `packed` | 2,230,945 | 1,980,679 | `entry` | 379,060 |
| `trial-packed` | 2,673,657 | 2,401,539 | packed `entry` | 379,060 |

Each [trial](../examples/primes/trial.proof) and [sieve](../examples/primes/sieve.proof)
attachment is six lines. The [packed attachment](../examples/primes/packed.proof)
is seven. Most of the argument lives in imported files.
The table splits the checking work by graph module, starting after
`machine`, the pinned specification and `loops` (modules 0–2). Lines
include imports, comments and blanks. Each proof uses the shared row once.

| Proof sources | Module indices | Lines | Nodes | Blood fuel | Of which conversion |
|---|---|---:|---:|---:|---:|
| All: `primes`, `bounds`, `counting` | 3–5 | 331 | 7,506 | 352,621 | 281,993 |
| Trial: `divisors`, `candidates` | 6–7 | 140 | 2,294 | 124,755 | 114,081 |
| Trial: `entry` and `live` | 8 | 6 | 491 | 253,561 | 250,577 |
| Byte sieve: `marks`, `scan`, `crossing`, `row`, `outer` | 6–10 | 314 | 6,353 | 272,491 | 241,669 |
| Byte sieve: `entry` and `live` | 11 | 6 | 1,265 | 182,053 | 174,223 |
| Packed: `words`, `odds`, `odd_count`, `coordinates` | 6–9 | 331 | 7,558 | 284,590 | 240,010 |
| Packed: `marks`, `packed_bits`, `crossing`, `packed_rows` | 10–13 | 252 | 5,289 | 199,494 | 182,364 |
| Packed: `strike`, `odd_loop` | 14–15 | 183 | 3,257 | 500,559 | 446,775 |
| Packed: `entry` and `live` | 16 | 7 | 2,332 | 610,881 | 581,771 |

In the [ordered comparison](PRIMES.md#check-the-full-domain-substitution),
the first six modules are shared. The three trial modules precede the
eleven packed modules. Module 20 proves equality in another 1,433 nodes
and 64,396 ticks, including 56,202 for conversion. To inspect each
declaration, including the conversion work on the reconstructed goals:

```sh
for name in words trial sieve packed trial-packed; do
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

The [wrong mask](PRIMES.md#the-wrong-mask) gives a 56,604-byte `OCV2`
record and 2,684-byte BIR envelope. Its five-module graph (242 declarations,
18,338 nodes) uses 497,422 Blood ticks, including 440,190 in conversion,
and peaks at 7,989 arena nodes. Compiled Lean accepts the pointwise graph
at 537,609 ticks, refuses it at 537,608 and reproduces the return of 5
at input 9. The pointwise proof requires 4.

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

<a id="kernel-replay"></a>

## Lean kernel reductions

The [default Lean run](../lean/README.md#certification-coverage) limits
its small checker examples to 4,608 ticks total (nine equations at 512).
Twenty-two BIR observations allow 478 steps. Ten literal envelopes
use 7,720 bytes. The eight word cases use decoded programs; the optional
run also proves the corresponding byte equations. The separate caps are
512 steps and 8,192 bytes. `Refusal` used 856,152 KiB of peak RSS in
the default run. The [driver](../lean/Verify.lean)
starts each reduction unit in a fresh process with `-M 4096` and requires
measured peak RSS below **3,670,016 KiB**.

`--full-artifacts` adds 19 [kernel reduction units](../lean/README.md#real-proofs-by-lean-kernel-reduction).
The clean `lean --run Verify.lean --external --full-artifacts` run with
proofs and the Blood executable took 2,010.45 seconds. All 20 metered
units passed. `CallContract` had the highest peak RSS at 3,520,764 KiB,
149,252 KiB below the limit.

- Of the four immutable library units, `ViewPrefix` used the most
  memory (3,361,388 KiB). `ViewReplay` checked three segments through
  declaration 394, leaving 1,076,825 of 2,000,000 ticks.
- `WordReplay` used 608,316 KiB to check that the eight literal word
  programs decode to the programs used by the refusal theorems.
- `nanoda` checked 250 roots and 7,809 declarations by default and
  337 roots and 9,025 declarations with the optional proofs.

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
  also pin the exact cost and peak for each of the six prime graphs.
- The [whole-process gates](../integration/replay.blood#L12-L23) require
  at most 8,400 nodes, 159,000 ticks, 3,100 peak nodes, 8,800 statement
  bytes and 16,200 proof bytes for either midpoint. `first` and `index`
  have separate bounds. Source and standalone checks must agree on the
  regenerated certificates.
- The [Lean driver](../lean/Verify.lean) checks every distributed pair
  at zero fuel and refuses requests above the public limit. The [module](../lean/Tests.lean)
  and [graph](../lean/Checks/Graph.lean) suites require acceptance at
  the measured cost and refusal one tick below it. A resource refusal
  leaves the program's correctness open.

## Release build

The archive `blood-oath-0.5.0-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz`
contains 373 files and 22 directories. The build used GNU tar 1.35 and
gzip 1.14 with [normalized metadata](../integration/build.blood#L388-L397).
The [release checks](PROGRESS.md#reproduction) compare the extracted proofs
with the installed pairs and verify all three checksum lists.

The two clean checkouts produced byte-identical archives, including the
sealed store, 29 JSON reports and all 130 files covered by the proof
checksums. `std_store` records the
[row key](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/drive/std_sysroot/model.blood#L212-L233)
for Blood's sealed standard library. Use the archive checksum to compare
the entire distribution.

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
| [Archive README](OFFLINE.md) | `375d223eb12e9ea6bce44ceefe5f44fb3e4aa2cec8093052422876497ec5eea0` |
| Blood Oath archive (133,884,864 bytes) | `7fdc07ec18bbffd14195019bd98a3799372124d4212b8b78a4ef099280482270` |
| `bin/blood-oath` | `e62d821231e29a1eaccb06112590bd0bfeffbab5ba403fdb02436fbd11a64184` |
| `proofs/SHA256SUMS` | `02a3b4a6c210d0b7f0dd3d8bdf9ec5cf9e746a426454dad38a6fa33758a146e3` |
| `proofs/GRAPHS.sha256` | `fc7a08ebfba11e5ddb7a1c1cc2072afcf0da6eb9d22dfbacc65f503622aa1faf` |
| `proofs/LINKED.sha256` | `6c41ce40d038d90bcd852d74493bd815891c082da26c2713c0339e0db9658e06` |

Blood reports the following identities separately. The `compiler` field
describes the compiler stages. Linked subjects bind the actual image and
the matching standard library. See [build history and replay](PROGRESS.md#build-history-and-replay)
for the cross-version checks.

| Report field | Value |
|---|---|
| `compiler` | `db089e1d5c389ffaea21a1a476bc856fb8ef1883cb57729909058a294be573d1` |
| `compiler_image` | `2b22dab0776610e95005eecbe6e5684b0b6926b5fe5941b8e365c01a9ef046de` |
| `std_store` | `8a374b933b99a01b0690ffed683eb38abe3224e053ed89ab2ca3d45e1556599d` |
| `store_vintage` | `ce5d0f3078a2b946379ae77c2bfd384cce7d0a61c42c5e5d435c86c9df102768` |
