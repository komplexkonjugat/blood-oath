# Verifying read-only slices

What should a search for `1` in `[1,1]` return? A lower bound gives `0`.
An upper bound gives `2`. Both positions are safe, and the difference
between the [two loops](../examples/binary_search.blood) is one `=`.
This example checks **which** position each function returns, then
replaces the midpoint helper without changing either answer.

Run the Bash examples from the repository root after
[building](../README.md#get-started). Put `build/bin` on `PATH`. For
ready-made certificates see the [offline guide](OFFLINE.md#search-and-compare-immutable-slices).

## Separate safety from sortedness

An **Oath** pins the search specification outside the implementation.
The [lower-bound Oath manifest](../examples/slices/lower.oath) selects an entry,
an optional scalar callee, a typed admission witness and four independently reviewed
definitions in [search.proof](../examples/slices/search.proof):

```json
{
  "version": 2, "mode": "slices", "model": "oath-bir-v4",
  "target": "example.binary_search", "callee": "example.midpoint_u32",
  "inputs": ["[u32]", "u32"], "result": "u32", "witness": [[1,1],1],
  "spec": "search.proof", "domain": "Domain", "limit": "Limit",
  "condition": "Sorted", "function": "Lower"
}
```

| Selection | Type | Promise in this example |
|---|---|---|
| `domain` | `Bool` | On every represented input with `xs.len < 2³²`, terminate normally, with every read, call and arithmetic operation justified. |
| `limit` | `Nat` | Throughout that domain, return `r ≤ xs.len`. |
| `condition` | `Bool` | When `xs` is nondecreasing, also require exact agreement with the reference. |
| `function` | `Nat` | Count the initial elements `< key` for `Lower`, or `≤ key` for `Upper`. |

`live` requires one input meeting **both** the domain and the condition,
with a normal return. This prevents a vacuous exactness guarantee. On
unsorted input only safety and the bound apply. For example, on
`[4294967295,0,1]` with key `1` both linear counts are zero, while
binary search returns `2` and `3` respectively.

The strict [Oath manifest reader](../oath/view_inputs.blood) takes UTF-8 JSON
up to 16 KiB, with exactly the fields above. Use one to 64 arguments,
including at least one `[u32]` or `[u32;N]`. Other inputs and the single
result can be `u32` or `u64`. Each definition takes the inputs in order:
`List<Nat>` for a view, `Nat` for a word. The consumer adds representation
checks for every element, each `u64` length, each static dimension and
each scalar width. An admission witness is a JSON argument list, with one nested
array per view. Choose a small input: each element adds a constructor
to the quoted list, which must fit the [term limits](../kernel/RULES.md#ordered-modules).
These limits apply to that concrete input. The proof still quantifies
over every represented input in the domain.

```bash
s=examples/slices
blood-oath claim "$s/lower.oath" --json
blood-oath claim "$s/upper.oath" --json
lower=5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a
upper=ccdd741c5fe3bc8eb9502088804d674dee189f2bcc99dec465a17ef1e39d7577
```

Review the candidate Oath hashes before keeping them in your own policy.
The [Oath hash](../oath/view_claim.blood) binds the model, representation,
observation rules, library pin, input and result types, and the transparent
dependencies of all four definitions. The target and callee belong to
the implementation. The certificate binds the admission witness separately.

## Reuse a scalar proof

First prove the `u32` midpoint once. Generate the caller template and
inspect the scalar obligations separately:

```bash
blood-oath prove examples example.midpoint_u32 --out build/midpoint_u32.ocp
search=(prove examples example.binary_search --frozen "$s/lower.oath" --expect-claim "$lower")
blood-oath "${search[@]}" --dump-obligations
blood-oath "${search[@]}" --dump-obligations --dump-callee
blood-oath "${search[@]}" --proof "$s/lower.proof" --callee-proof build/midpoint_u32.ocp \
  --budget 0 --emit-bir --out build/lower.ogp --cache build/cache
blood-oath replay examples example.binary_search build/lower.ogp \
  --frozen "$s/lower.oath" --expect-claim "$lower"
blood-oath "${search[@]}" --cache build/cache --budget 0 --json
blood-oath prove examples example.upper_bound --frozen "$s/upper.oath" --expect-claim "$upper" \
  --proof "$s/upper.proof" --callee-proof build/midpoint_u32.ocp \
  --budget 0 --emit-bir --out build/upper.ogp
```

`--callee-proof` accepts the scalar `.ocp` with its sibling `.ocs`, or a
portable `.proof` attachment. With no supplied leaf proof, fresh generation
needs enough search budget to construct one. A closed graph already
carries the scalar declarations, proof terms and exact run. Replay
relinks the real definition, reconstructs all statements and rechecks the
graph, including on a cache hit.

The [lower](../examples/slices/lower.proof) and [upper](../examples/slices/upper.proof)
attachments prove `entry` and `live` for any scalar run satisfying the
full [midpoint contract](BRIDGE.md#both-linked-midpoints). A caller proof
must establish `lo < hi` and both word bounds at each invocation. The
[interval proof](../examples/slices/interval.proof) maintains
`lo ≤ hi ≤ xs.len` and decreases `hi - lo`. The midpoint is in `[lo,hi)`,
so the read is valid and `mid + 1` fits. On sorted input the
[partition lemmas](../examples/slices/ranges.proof) keep the linear
position between `lo` and `hi`, inclusive. When they meet, that is the
only remaining answer.

## Substitute a helper

The [alternative midpoint](../examples/binary_search.blood#L27-L29)
adds `lo` on the right. Its [proof](../examples/slices/midpoint_alt.proof)
uses commutativity to establish the same widened average. Reuse the
caller attachment unchanged:

```bash
blood-oath prove examples example.binary_search_alt --frozen "$s/lower_alt.oath" \
  --expect-claim "$lower" --proof "$s/lower.proof" --callee-proof "$s/midpoint_alt.proof" \
  --budget 0 --emit-bir --out build/lower_alt.ogp
swap=(equiv examples example.binary_search examples example.binary_search_alt
      --frozen "$s/lower.oath" --right-frozen "$s/lower_alt.oath" --expect-claim "$lower")
blood-oath "${swap[@]}" --left-proof build/lower.ogp --right-proof build/lower_alt.ogp \
  --budget 0 --out build/lower_swap.ogp --cache build/cache
blood-oath "${swap[@]}" --replay build/lower_swap.ogp
blood-oath "${swap[@]}" --cache build/cache --budget 0 --json
```

Slice `equiv` currently compares the same caller with one scalar leaf on
each side. It requires the same caller frame after definition and type
relocation. The two closed proofs by themselves allow different results
on unsorted input. The additional `swap` theorem proves `EqualRuns`
throughout the **safety domain**. The [replacement proof](../examples/slices/replace.proof)
uses the unique midpoint at each successful call and induction over
finite visits. The final graph binds the two implementations in order.

## Compare two slices

[`first_diff`](../examples/first_diff.blood) returns the first unequal
index, or the shorter length when the two slices agree that far. The
[Oath manifest](../examples/slices/first_diff.oath) sets `"callee": ""`.
Only the **shorter** length has to fit `u32`. The
[specification](../examples/slices/prefix.proof) compares list heads
recursively. The [proof](../examples/slices/suffix.proof) relates the
loop counter `i` to the remaining common prefix:

```text
i ≤ min(length(a), length(b))
i + common(drop(i,a), drop(i,b)) = common(a,b)
```

Each continuing visit consumes one matching pair, strictly decreasing
the remaining prefix length. Both subscript guards are checked separately.

```bash
diff=a5df3ecd1c829b67dc0471a4427461602297671c116db162a6e53caca0abc10a
blood-oath prove examples example.first_diff --frozen "$s/first_diff.oath" \
  --expect-claim "$diff" --proof "$s/first_diff.proof" --budget 0 \
  --emit-bir --out build/first_diff.ogp
blood-oath replay examples example.first_diff build/first_diff.ogp \
  --frozen "$s/first_diff.oath" --expect-claim "$diff"
```

## Count matches in arbitrary order

[`audit.count_lt`](../examples/slices/count_lt.blood) visits **every**
element, including those after the first failed comparison. For any key
and length fitting `u32`, its [reference](../examples/slices/tally.proof)
is `length(filter(x => x < key, xs))`. The exactness condition is always
true. The [invariant](../examples/slices/count_inv.proof) maintains
`hits ≤ i ≤ xs.len` and `hits + CountLT(drop(i,xs),key) = CountLT(xs,key)`.
The length of the unexamined suffix decreases on both paths.

```bash
s=examples/slices
count=cc04f940b0e87f9d2578962b0c13e5157ead280836235a5e8912e34d66d271d8
blood-oath prove "$s/count_lt.blood" audit.count_lt --frozen "$s/count_lt.oath" \
  --expect-claim "$count" --proof "$s/count_lt_short.proof" --budget 0 \
  --out build/count_lt.ogp --costs --json > build/count_lt.json
blood-oath replay "$s/count_lt.blood" audit.count_lt build/count_lt.ogp \
  --frozen "$s/count_lt.oath" --expect-claim "$count"
```

Compare the [13-line attachment](../examples/slices/count_lt_short.proof)
with the [explicit statements](../examples/slices/count_lt.proof). The
[cost comparison](BENCHMARKS.md#attachment-size-and-cost) includes both.
The [Blood source](../examples/slices/count_lt.blood) also contains a
`<=` variant. This command exits 1: the
[pointwise proof](../examples/slices/count_lt_bug.proof) establishes
`1`, while the loop returns `3`.

```bash
blood-oath prove "$s/count_lt.blood" audit.count_lt_bug --frozen "$s/count_lt_bug.oath" \
  --expect-claim "$count" --proof "$s/count_lt_bug.proof" --budget 0 \
  --counterexample '[[2,1,2],2]:1' --out build/count_lt_bug.ocv
```

## Refute a slice implementation

The point syntax is a JSON argument list followed by `:EXPECTED` or
`:trap`. Quote it to protect the brackets from the shell. These two
commands each print `REFUTED` and exit **1**:

```bash
blood-oath prove examples example.first_diff_bug --frozen "$s/first_diff_bug.oath" \
  --expect-claim "$diff" --counterexample '[[1,3],[1,2]]:1' \
  --proof "$s/first_diff_bug.proof" --emit-bir --out build/first_diff_bug.ocv
blood-oath replay examples example.first_diff_bug build/first_diff_bug.ocv \
  --frozen "$s/first_diff_bug.oath" --expect-claim "$diff" --json
```

The bug tests `<` in place of `!=` and returns `2` after missing `3 > 2`.
The [pointwise proof](../examples/slices/first_diff_bug.proof) establishes
the safety domain, exactness condition and expected value `1`. For a trap,
prove just the safety domain. The model and `blood.eval` must agree on
the outcome. The [OCV3 record](../kernel/RULES.md#structured-counterexamples)
preserves the argument types, boundaries and order. In JSON, inspect
`structured.inputs` and `structured.values`.

| Oath manifest and attachment | Target | Point | Observation |
|---|---|---|---|
| [tie](../examples/slices/tie.oath) · [proof](../examples/slices/tie.proof) | `example.upper_bound` | `[[1,1],1]:0` | Returns `2` under the lower-bound Oath |
| [bounds](../examples/slices/bounds.oath) · [proof](../examples/slices/bounds.proof) | `example.missing_bounds` | `[[],0]:trap` | `xs[0]` on an empty slice |
| [adjacent](../examples/slices/adjacent.oath) · [proof](../examples/slices/adjacent.proof) | `example.binary_search_adjacent` | `[[1,1],1]:trap` | First call `(0,2)` violates `hi - lo == 1` |

All three use `--expect-claim "$lower"`. A failed attempt at a positive
proof is `UNKNOWN` until an actual violation is confirmed. See the
[BIR bridge](BRIDGE.md#immutable-library-entries) for the supported
operations and the [Lean checks](../lean/README.md#immutable-views-and-calls)
for independent validation.

## Write another slice proof

For a small example without a loop, see [`pick`](../lean/Checks/views/mixed.blood).
It takes a fixed array, a `u64` index, a slice and a fallback word.
Its [proof](../lean/Checks/views/mixed.proof) uses the array dimension to
justify `a[0]` and `a[1]`. It needs `i < b.len` only on the branch that
reads `b[i]`. On the other branch the result is the low 32 bits of `i`.

1. Put the [Oath manifest](../lean/Checks/views/mixed.oath) next to the
   [specification](../lean/Checks/views/pick.proof). Start the specification
   with `import views`. Review all four selections and pin the Oath hash.
   Here `Safe` is both the domain and the exactness condition, and
   `Ref` is both the upper bound and the exact result.
2. Run `prove` with the function name, `--frozen`, `--expect-claim` and
   `--dump-obligations`. Save the output as a separate `.proof` file.
   Keep `import spec` first. Put private lemmas in additional imports.
3. Fill in `entry` and `live` or supply their [complete terms](PROOFS.md#short-attachments).
   For a caller with a midpoint helper the
   template also includes `swap`. Keep that theorem on the left side of
   a substitution; you can omit it for an individual proof.
4. Replace `--dump-obligations` with `--proof FILE.proof --out FILE.ogp`.
   Replay with the same Oath manifest and approved Oath hash. For a counterexample,
   add `--counterexample 'ARGS:EXPECTED'` or `--counterexample 'ARGS:trap'`
   to the template command to get `domain` and, for a mismatch, `expected`.

To compare the generated obligations with the finished `pick` proof:

```bash
v=lean/Checks/views
pick=e8c53d031c0e4204ba4bd6ec0b132dfb77488b869627c71691e12b68de374173
args=(prove "$v/mixed.blood" probe.pick --frozen "$v/mixed.oath" --expect-claim "$pick")
blood-oath "${args[@]}" --dump-obligations
blood-oath "${args[@]}" --proof "$v/mixed.proof" --budget 0 --out build/pick.ogp
blood-oath replay "$v/mixed.blood" probe.pick build/pick.ogp \
  --frozen "$v/mixed.oath" --expect-claim "$pick"
```
