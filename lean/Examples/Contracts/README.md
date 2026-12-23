# Example contracts for standard library functions

These examples use the compiler's [runtime](../../SomeLang/Runtime/Step.lean)
to check calls to `/ascii`, `/bytes` and `/algorithm`. An ordinary
some-lang import leaves the examples unloaded. Use `import Examples.Contracts`
to access them in Lean. The namespace prefix is `SomeLang.Examples.Contracts`.

## Run the examples

Build the compiler as described in the [quick start](../../README.md#quick-start).
Run these commands from the repository root.

```sh
some-lang check lean/Examples/Contracts/Algorithm/Sorting.lean
some-lang check lean/Tests/Orders.lean
some-lang check lean/Tests/Audit.lean
```

The first command checks definitions and theorems for both sorts.
The second checks actual MIR executions, including an array of owners
and a merge that writes two slices. The third checks theorem dependencies
and compares the types of selected theorems with the published claims.
A successful command exits with status zero. The audit also reports
the number of checked declarations.

## What each proof covers

An entry theorem such as [`Ascii.lower_correct`](Ascii/Scalar.lean)
quantifies over every integer in the byte range. A theorem with a
hypothesis such as `checked_order xs fuel = true` requires evidence for
that particular execution. A timeout, abort or different result cannot
provide that evidence. A `run_cmd` test exercises its listed inputs.
The compiler never uses a test result as a proof.

| Example | Property |
| --- | --- |
| [ASCII](Ascii/Scalar.lean) | Prove decimal digit membership and lowercase conversion. Exercise the remaining public functions on all 256 bytes. |
| [Ignore case](Ascii/EqualCase.lean) | Characterize equality of normalized byte sequences. |
| [Equality](Bytes/Equal.lean), [comparison](Bytes/Compare.lean) and [search](Bytes/Find.lean) | Relate checked executions to equality, lexicographic order and the first occurrence. |
| [Append](Bytes/Append.lean) | Check the appended bytes, capacity changes and overflow. |
| [Read](Bytes/Read.lean) and [write](Bytes/Write.lean) | Prove base-256 conversion laws. Check the result and exclusive updates of concrete calls. |
| [Swap](Algorithm/Tokens.lean) and [reversal](Algorithm/Reverse.lean) | Verify an exchange of two owners and the invariant for mirrored positions. |
| [Binary search](Algorithm/BinarySearch.lean) | Characterize the first index whose byte is at least the key. Check a duplicate key on the captured program. |

## Sorting

[`Sort.Model.ipnsort_correct`](Algorithm/Sort/Scan.lean) proves the list
algorithm for both partition strategies on byte lists.
[`StableSort.powerSort_correct`](Algorithm/StableSort/Tree.lean) proves
ordering, permutation and stability for records with any natural-valued
key. [`OriginalIndices`](../../../std/algorithm/Proof/Stability.lean)
records the order of original positions within each key.

Two theorems quantify over the full input range of the captured MIR
helpers. [The depth proof](Algorithm/Sort/RuntimeDepth.lean) establishes
that `depth_limit` returns twice the integer logarithm of each positive
`usize`, and zero for an empty slice. [The power proof](Algorithm/StableSort/RuntimePower.lean)
establishes that `node_power` finds the first different binary digit of
the run midpoints. It covers every valid adjacent pair, including pairs
whose midpoint sums exceed the largest `usize`.

[`Sort.checked_order_sound` and `Sort.Move.checked_order_sound`](Algorithm/Sort.lean)
connect checked executions to the byte and owner-moving specifications.
[`StableSort.checked_order_sound`](Algorithm/StableSort.lean) also
preserves the complete subsequence for each key. Its comparator uses
the high four bits of a byte as the key. The low four bits distinguish
records with that key.

To check the [two-byte caller](Algorithm/CheckPair.lean) and the
[tagged caller](Algorithm/CheckStablePair.lean) on every pair of byte
keys, run the following commands.

```sh
some-lang check lean/Examples/Contracts/Algorithm/CheckPair.lean
some-lang check lean/Examples/Contracts/Algorithm/CheckStablePair.lean
```

The [byte certificate](Algorithm/Sort/Pair.lean) proves the call once
for arbitrary byte keys and continuation blocks. Both `order_pair`
and [`check_last`](../../Tests/assertions/other_pair.lang) use the same theorem.
The caller budget covers only the instructions after the call.
A strict comparison fails when the keys are equal.

The [record certificate](Algorithm/StableSort/Pair.lean) uses the
same [checkpoint rules](Algorithm/Pair.lean). It retains the tags
in the actual heap. The assertion in `order_tagged` checks ordering and
requires tags 0 and 1 to stay in that order on a tie. Each proof needs
the captured wrapper's setup, comparator and storage layout. The
corresponding [integer](../../Tests/assertions/sort_by.lean) and
[record](../../Tests/assertions/stable_key.lean) program proofs start at
`main` and use the SDK summaries.

To check the [cross-run example](Algorithm/CheckStable.lean) separately,
run the following command. The kernel evaluates a complete sort and can
use several GiB of memory.

```sh
some-lang check lean/Examples/Contracts/Algorithm/CheckStable.lean
```

The input is `[0x21, 0x11, 0x12]`. The sort reverses the first two
records. The merge moves `0x12` before `0x21`. The theorem requires
the final slice `[0x11, 0x12, 0x21]`. Both records with key 1 keep their order.

## Use a contract in a caller

The [entry reuse example](../Reuse.lean) applies imported theorems
with new range hypotheses. A whole-program assertion needs a theorem
about the actual caller and store. The [SDK summaries](../../../std/algorithm/Proof/Calls.lean)
check this relation. The compiler loads them from the selected SDK when
the captured program calls the corresponding sort.

See the [proof guide](../../../skills/some-lang/references/15-proofs.md#157-reuse-a-theorem) for a
runnable example and the [verification boundary](../../../skills/some-lang/references/15-proofs.md#159-verification-boundary).
