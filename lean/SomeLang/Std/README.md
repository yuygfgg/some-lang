# Standard library proofs

Use a checked contract when a function calls the some-lang standard library.
The [library entry point](../Std.lean) imports the proof tools and the three
contract groups. It has no dependency on the example programs.

```lean
import SomeLang.Std
```

## Quick lookup

Names in the table start at `SomeLang.Std`. Each link opens the proof and
its exact hypotheses. Import a single module such as
`SomeLang.Std.Algorithm.Reverse` to load fewer contracts.

| Source | Lean theorems | Result |
| --- | --- | --- |
| [`/ascii`](../../../std/ascii/README.md) predicates | [`Ascii.isDigit_correct`, `isLower_correct`, `isUpper_correct`, `isAlpha_correct`, `isAlphanumeric_correct`, `isWhitespace_correct`, `isHexDigit_correct`](../../../std/ascii/Proof/Scalar.lean) | Exact membership tests for every byte |
| `lower`, `upper`, `digit_value` | [`Ascii.lower_correct`, `upper_correct`, `digitValue_correct`](../../../std/ascii/Proof/Scalar.lean) | ASCII case conversion and optional base-36 digit value |
| `equal_ignore_case` | [`Ascii.equalCase_correct`](../../../std/ascii/Proof/EqualCase.lean) | Equality after mapping each byte to lowercase |
| [`/bytes`](../../../std/bytes/README.md) `equal`, `compare` | [`Bytes.equalBytes_correct`](../../../std/bytes/Proof/Equal.lean), [`Bytes.compareBytes_correct`](../../../std/bytes/Proof/Compare.lean) | List equality and lexicographic order encoded as −1, 0, or 1 |
| `find` | [`Bytes.findBytes_correct`](../../../std/bytes/Proof/Find.lean) | First matching start, including index 0 for an empty needle, or `None` |
| `append` | [`Bytes.appendBytes_correct`, `appendBytes_reserved`, `appendBytes_overflow`](../../../std/bytes/Proof/Append.lean) | Concatenated bytes and final capacity, or a capacity fault |
| `read_le`, `read_be` | [`Bytes.readLe_correct`, `readBe_correct`](../../../std/bytes/Proof/Read.lean) | Unsigned base-256 value for widths 1 through 8, or `None` |
| `write_le`, `write_be` | [`Bytes.writeLe_correct`, `writeBe_correct`, `write_rejected`](../../../std/bytes/Proof/Write.lean) | Exact bytes on success. A bad width or oversized value leaves the buffer unchanged. |
| Both byte orders | [`Bytes.write_read`, `read_write`](../../../std/bytes/Proof/Write.lean) | Both round trips at the same valid width |
| [`/algorithm`](../../../std/algorithm/README.md) `swap` | [`Algorithm.swap_correct`, `swap_outside`](../../../std/algorithm/Proof/Reverse.lean) | In-place exchange of bytes or a bounds abort |
| `swap` on two noncopyable records | [`Algorithm.Tokens.swapTokens_correct`, `swapTokens_outside`](../../../std/algorithm/Proof/Tokens.lean) | Both payloads after the move or a bounds abort |
| `reverse` | [`Algorithm.reverse_correct`](../../../std/algorithm/Proof/Reverse.lean) | In-place reversal of the entire byte slice |
| `binary_search_by` | [`Algorithm.BinarySearch.search_correct`, `locate_correct`](../../../std/algorithm/Proof/BinarySearch.lean) | First equal key or its insertion index in a sorted byte slice |
| `sort_by` | [`Algorithm.Sort.sortBy_correct`, `order_correct`](../../../std/algorithm/Proof/Sort.lean) | In-place sorting of unsigned bytes, including repeated values |

Each SDK module has a Lean entry point and a `Proof/` directory.
The [ASCII proofs](../../../std/ascii/Ascii.lean) and
[byte proofs](../../../std/bytes/Bytes.lean) select functions directly from
[ascii.lang](../../../std/ascii/ascii.lang) and
[bytes.lang](../../../std/bytes/bytes.lang).
The [algorithm proofs](../../../std/algorithm/Algorithm.lean) use
[small callers](../../../std/algorithm/Proof) to select concrete generic
instances. Each theorem describes one captured MIR function under the
[Lean semantics](../../../docs/lean-mir.md#verification-boundary).

## Prove a caller

Follow the [project setup](../../../docs/lean-mir.md#prove-a-separate-function-contract).
Save the Lean proof beside its source file. Use the same base name for both files.

1. Save this program as `main.lang`.

```some-lang
import /algorithm as alg;

fn mirror(data: &mut [u8]) -> void {
    alg::reverse(data);
}

fn main() -> void {
    let @data: [u8; 3] = [2, 4, 7];
    mirror(&mut data[..]);
    if (data[0] != 7 || data[2] != 2) { abort(); }
}
```

2. Save this proof as `main.lean`.

```lean main.lean
import SomeLang.Std

open SomeLang SomeLang.Proof SomeLang.Std.Algorithm
open scoped SomeLang.ByteUpdates

-- main.lang:3:1
-- fn mirror(data: &mut [u8]) -> void
some_lang mirror function "mirror"

theorem mirror_correct (xs : List UInt8) (size : IntTy.usize.inRange xs.length) :
    Returns mirror [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes xs.reverse))] := by
  mir_vcg using [reverse_correct]

#check_mir_proof mirror_correct :
  ∀ xs : List UInt8, IntTy.usize.inRange xs.length →
    Returns mirror [.uniqueSlice (.int .u8) (.bytes xs)] .unit
      [.present (.buffer (.int .u8) (.bytes xs.reverse))]
```

3. Run `some-lang run main.lang` from the project root.

The entry checks both ends of the array and exits without output.

```output
```

The proof covers every initial byte list whose length fits `usize`.
The function returns unit. Its only exclusive argument contains the
reversed list. Removing the call to `alg::reverse` makes the proof fail.

## Choose a contract

- Supply integers as `Int` with the required `IntTy.inRange` hypotheses.
  Supply bytes as `List UInt8`. Include a `usize` bound for each slice length.
- Use `open scoped SomeLang.ByteUpdates` for mutable byte slices. Open
  the relevant namespace, such as `SomeLang.Std.Algorithm`, to activate
  the reduction rules for the mathematical results.
- For append, require that the old length fits the capacity. Use
  `appendBytes_reserved` if the final length also fits. Otherwise use
  `capacityAfter` to express the exact growth bound.
- For binary search, prove `xs.Pairwise (· ≤ ·)` and use the byte
  comparator in [search.lang](../../../std/algorithm/Proof/search.lang).
- For sorting, use the comparator in [sort.lang](../../../std/algorithm/Proof/sort.lang).
  The [result](../../../std/algorithm/Proof/Sort/Order.lean) equals Lean's `List.mergeSort`
  under unsigned byte order. The [partition](../../../std/algorithm/Proof/Sort/Partition.lean)
  and [heap](../../../std/algorithm/Proof/Sort/Heap.lean) contracts prove termination and
  preservation of the input multiset. The final insertion pass establishes
  the order.
- Use `mir_vcg using [lemma]` for a callee. The tactic matches the
  callee's MIR and checks the arguments and layout table. A different
  generic instance or a different comparator can require a new proof.

[Reuse.lean](../../Examples/Reuse.lean) combines several contracts in
one caller. [ProofReuse.lean](../../Tests/ProofReuse.lean) checks the
proof dependencies and shows how to apply `.restrict.reuse` explicitly.
[Reverse.lean](../../Examples/Reverse.lean) applies the same reversal
contract to one window in a larger slice.

## Check this library

Run the SDK check from the repository root. Then use Lean to check the
compiled proof modules.

```sh
some-lang check --std
cd lean
lake env leanchecker SomeLang.Std
```

The test suite checks transitive theorem dependencies, contract types,
independent callers, and concrete executions against the Rust interpreter.
