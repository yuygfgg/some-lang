# Example contracts for standard library functions

These examples prove properties of the functions in `/ascii`, `/bytes` and
`/algorithm`. The compiler checks an example when a proof imports it or
when you request it directly. A some-lang import such as `import /bytes;`
does not load the examples.

## Quick lookup

Names in the table start at `SomeLang.Examples.Contracts`. Each link opens the proof and
its exact hypotheses. Use `import Examples.Contracts` for all three groups.
To check only the dependencies of one example, import its module instead.

| Source | Lean theorems | Result |
| --- | --- | --- |
| [`/ascii`](../../../std/ascii/README.md) predicates | [`Ascii.isDigit_correct`, `isLower_correct`, `isUpper_correct`, `isAlpha_correct`, `isAlphanumeric_correct`, `isWhitespace_correct`, `isHexDigit_correct`](Ascii/Scalar.lean) | Exact membership tests for every byte |
| `lower`, `upper`, `digit_value` | [`Ascii.lower_correct`, `upper_correct`, `digitValue_correct`](Ascii/Scalar.lean) | ASCII case conversion and optional base-36 digit value |
| `equal_ignore_case` | [`Ascii.equalCase_correct`](Ascii/EqualCase.lean) | Equality after mapping each byte to lowercase |
| [`/bytes`](../../../std/bytes/README.md) `equal`, `compare` | [`Bytes.equalBytes_correct`](Bytes/Equal.lean), [`Bytes.compareBytes_correct`](Bytes/Compare.lean) | List equality and lexicographic order encoded as −1, 0, or 1 |
| `find` | [`Bytes.findBytes_correct`](Bytes/Find.lean) | First matching start, including index 0 for an empty needle, or `None` |
| `append` | [`Bytes.appendBytes_correct`, `appendBytes_reserved`, `appendBytes_overflow`](Bytes/Append.lean) | Concatenated bytes and final capacity, or a capacity fault |
| `read_le`, `read_be` | [`Bytes.readLe_correct`, `readBe_correct`](Bytes/Read.lean) | Unsigned base-256 value for widths 1 through 8, or `None` |
| `write_le`, `write_be` | [`Bytes.writeLe_correct`, `writeBe_correct`, `write_rejected`](Bytes/Write.lean) | Exact bytes on success. A bad width or oversized value leaves the buffer unchanged. |
| Both byte orders | [`Bytes.write_read`, `read_write`](Bytes/Write.lean) | Both round trips at the same valid width |
| [`/algorithm`](../../../std/algorithm/README.md) `swap` | [`Algorithm.swap_correct`, `swap_outside`](Algorithm/Reverse.lean) | In-place exchange of bytes or a bounds abort |
| `swap` on two noncopyable records | [`Algorithm.Tokens.swapTokens_correct`, `swapTokens_outside`](Algorithm/Tokens.lean) | Both payloads after the move or a bounds abort |
| `reverse` | [`Algorithm.reverse_correct`](Algorithm/Reverse.lean) | In-place reversal of the entire byte slice |
| `binary_search_by` | [`Algorithm.BinarySearch.search_correct`, `locate_correct`](Algorithm/BinarySearch.lean) | First equal key or its insertion index in a sorted byte slice |
| `sort_by` | [`Algorithm.Sort.sortBy_correct`, `order_correct`](Algorithm/Sort.lean) | In-place sorting of unsigned bytes, including repeated values |

The [ASCII](Ascii.lean) and [byte](Bytes.lean) examples select functions
from the configured SDK through [Ascii/input.lang](Ascii/input.lang) and
[Bytes/input.lang](Bytes/input.lang). The [algorithm examples](Algorithm.lean)
use [small callers](Algorithm) to select concrete generic instances.
Each theorem describes one captured MIR function under the
[Lean semantics](../../../docs/lean-mir.md#verification-boundary).

## Update an existing proof

The bundled SDK no longer imports these examples through `SomeLang.Std`.
Change the Lean imports and the open namespaces separately. Keep any
submodule suffix, such as `.Algorithm.Reverse`.

| Previous use | Current use |
| --- | --- |
| `import SomeLang.Std` for all three libraries | `import Examples.Contracts` |
| `import SomeLang.Std.Ascii.Scalar` | `import Examples.Contracts.Ascii.Scalar` |
| `open SomeLang.Std.Bytes` | `open SomeLang.Examples.Contracts.Bytes` |
| `open scoped SomeLang.Std.Algorithm` | `open scoped SomeLang.Examples.Contracts.Algorithm` |

To retain an all-input assertion after updating its program proof, add
an [explicit function theorem](../../../docs/lean-mir.md#check-every-function-input).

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
import SomeLang
import Examples.Contracts.Algorithm.Reverse

open SomeLang SomeLang.Proof SomeLang.Examples.Contracts.Algorithm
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
  the relevant namespace, such as `SomeLang.Examples.Contracts.Algorithm`, to activate
  the reduction rules for the mathematical results.
- For append, require that the old length fits the capacity. Use
  `appendBytes_reserved` if the final length also fits. Otherwise use
  `capacityAfter` to express the exact growth bound.
- For binary search, prove `xs.Pairwise (· ≤ ·)` and use the byte
  comparator in [search.lang](Algorithm/search.lang).
- For sorting, use the comparator in [sort.lang](Algorithm/sort.lang).
  The [result](Algorithm/Sort/Order.lean) equals Lean's `List.mergeSort`
  under unsigned byte order. The [partition](Algorithm/Sort/Partition.lean)
  and [heap](Algorithm/Sort/Heap.lean) contracts prove termination and
  preservation of the input multiset. The final insertion pass establishes
  the order.
- Use `mir_vcg using [lemma]` for a callee. The tactic matches the
  callee's MIR and checks the arguments and layout table. A different
  generic instance or a different comparator can require a new proof.

[Reuse.lean](../Reuse.lean) combines several contracts in
one caller. [ProofReuse.lean](../../Tests/ProofReuse.lean) checks the
proof dependencies and shows how to apply `.restrict.reuse` explicitly.
[Reverse.lean](../Reverse.lean) applies the same reversal
contract to one window in a larger slice.

## Check the examples

Run these commands from the repository root. The first checks one module
and caches it for later imports. The second checks every example contract.
A successful check exits with status zero.

```sh
some-lang check lean/Examples/Contracts/Ascii/Scalar.lean
some-lang check lean/Examples/Contracts.lean
```

Use `some-lang check --proofs` to include the Lean tests. The tests check
theorem dependencies, contract types and independent callers.
