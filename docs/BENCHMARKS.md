# Mathematical proof benchmarks

The [index](../math/index.proof) checks 282 declarations, including 169
theorems. On the machine below, its median elaboration took **9.60 ms**,
fresh kernel checking **7.62 ms** and replay **7.88 ms**. Its standalone
specification occupies **27,160 bytes** and its evidence **64,474 bytes**.
These numbers measure the cost of verifying proofs. The [comparison bound](PROOFS.md#reading-the-binary-search-and-index-proofs)
inside the search theorem counts pivot tests on a mathematical input.

## Reproduce the measurements

From the repository root with [Blood 0.0.19](../README.md#get-started):

```sh
blood run integration/build.blood -- --release
blood run integration/bench.blood
build/bin/blood-oath proof bench math/index.proof --json
```

The [runner](../integration/bench.blood) checks a warm-up and seven measured
samples per module, each in a fresh process. `build/bench.jsonl` holds the
49 measured reports. `build/bench.md` shows the median of each column in
nanoseconds, bytes or counts. Each input includes its entire import closure;
the rows overlap. For example, `access` extends `search` with proofs about
individual positions. `counter_index` adds a defective lookup and its
refutation to `index`.

## Release build observations

Commit `76e0cbb`, Linux x86-64, AMD Ryzen 9 9950X3D, Blood 0.0.19,
Clang and LLD 21.1.8. The run followed clean validation, with verdict
caching disabled and no other builds running. Times are milliseconds.

| Module | Elaborate | Check | Encode | Replay | Heap allocated (MiB) | Peak RSS (MiB) |
|---|---:|---:|---:|---:|---:|---:|
| foundations | 0.406 | 0.204 | 0.023 | 0.207 | 0.97 | 9.18 |
| paths | 0.173 | 0.059 | 0.013 | 0.059 | 0.43 | 8.42 |
| sorting | 3.770 | 2.889 | 0.136 | 3.033 | 10.41 | 10.69 |
| search | 5.622 | 4.052 | 0.170 | 4.155 | 14.26 | 11.52 |
| access | 6.855 | 5.078 | 0.199 | 5.248 | 18.24 | 11.50 |
| index | 9.595 | 7.622 | 0.267 | 7.881 | 22.56 | 12.49 |
| counter_index | 10.276 | 8.041 | 0.271 | 8.245 | 22.85 | 12.25 |

The [CLI](../proofcli/main.blood) starts its monotonic clock after reading
the source files. Elaboration includes tokenization, parsing, type-directed
construction and export of term graphs. Check starts an empty kernel.
Encode constructs OCP, including the OCS digest and the evidence checksum.
Replay decodes that evidence against the in-memory specification and
rechecks the whole module in another empty kernel. The times exclude CLI
startup, file I/O and final report formatting.

As a separate measurement, timing the whole `proof replay` process from
launch through collecting its output gave medians of **8.94 ms** with
`proofs/index.ocs` and **10.93 ms** with `math/index.proof` (same warm-up
and sample counts). The latter reconstructs the specification from source.
See the [offline commands](OFFLINE.md) to try both.

Heap is the cumulative number of bytes allocated on the measuring thread
across the four phases. Freed allocations still count. RSS is the process
high-water mark sampled after replay, including code, runtime, input and
other resident pages. It can include a launcher's memory use across `exec`
on Linux. The CLI reports `null` where the OS counter is unavailable.
Timing, heap and RSS depend on the machine, build and environment.

## Repeatable costs and regression limits

| Module | Declarations | Theorems | Nodes | Elab fuel | Check fuel | Elab peak | Check peak | OCS bytes | OCP bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| foundations | 15 | 9 | 1,261 | 27,371 | 43,231 | 3,038 | 3,213 | 1,380 | 2,446 |
| paths | 5 | 3 | 445 | 4,145 | 11,803 | 1,622 | 1,386 | 573 | 799 |
| sorting | 143 | 89 | 13,904 | 467,625 | 668,047 | 12,872 | 12,283 | 13,181 | 31,029 |
| search | 204 | 121 | 17,813 | 796,828 | 947,986 | 28,627 | 23,772 | 17,642 | 37,880 |
| access | 221 | 134 | 20,782 | 1,015,315 | 1,229,857 | 28,627 | 23,772 | 19,478 | 46,136 |
| index | 282 | 169 | 28,595 | 1,469,164 | 1,801,226 | 31,043 | 27,062 | 27,160 | 64,474 |
| counter_index | 289 | 171 | 28,811 | 1,602,082 | 1,934,331 | 31,043 | 27,062 | 27,617 | 64,704 |

Nodes count all exported statement, definition and evidence tables. Peaks
count live arena nodes, including temporary terms; the kernel releases
opaque proof bodies as it advances. Fuel counts charged traversal and
reduction steps. Check and replay had identical fuel and peaks on every
sample. The runner requires this agreement, a consistent subject and
theorem list, the expected laws, no axioms and positive metrics within
each module's budget. CI also checks the [exact file hashes](../integration/proofs.sha256).

For `index` the regression limits are 30,000 exported nodes, 32,600 and
28,400 peak nodes for elaboration and checking respectively, 1,540,000
and 1,890,000 fuel units, 28,500 OCS bytes and 67,700 OCP bytes. These
leave about 5% room for growth. The independent [kernel limits](../kernel/RULES.md#ordered-modules)
apply to all modules. At 96.7% of the two-million-unit checking budget,
`counter_index` shows why sharing already checked imports is a priority.
