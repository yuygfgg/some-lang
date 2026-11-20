# Matrix Calibration Positive Case

[Source](row_pipeline.lang) is an intended positive program for the
[PoC language](../syntax-poc.md). It is not compiler-verified: the compiler and
prelude do not exist yet. The example fixes concrete names and contracts for the
prelude operations it needs. Every ordinary function in the source has a body,
including `partition_rows`, `cells_mut`, and `zip`.

## 1. Program Behavior

The program builds a 5-by-4 matrix containing integers 1 through 20. A classifier
routes even-indexed rows to group A and odd-indexed rows to group B. The classifier
also counts its invocations through a captured exclusive reference.

Before processing, the program swaps the first elements of the two groups. Group
A applies column gains `[1, 2, 3, 4]` and adds 10. Group B applies gains
`[4, 3, 2, 1]` and adds 20.

`cells_mut` lends each group's cells in row order. The ordinary `zip` generator
borrows both frames and yields pairs of exclusive cell references. The processing
loop applies the two calibration callbacks through those references. Each pair's
loans end at the loop-body boundary before the next resume.

The groups contain 12 and 8 cells. Zip yields eight pairs, which account for 16
calibrated cells. On the next attempt, the left generator yields the first cell
of A's final row and the right generator returns `None`. The wildcard arm drops
the unmatched reference. Zip then completes without completing the left generator.

`transform_groups` destroys zip and both child frames before borrowing either
view again. It processes remaining rows from `paired_rows`, using new projections
of the views. It does not drain the advanced child iterator, which would skip the
first unpaired cell. A's final row contributes four more writes; B has no tail.
Both calibration closures remain available until their tail calls consume them.

The groups are recombined, and the program checks every source cell. No matrix
element is copied to create or compact a row view.

Expected source matrix:

```text
15 14 19 26
24 38 34 28
19 30 43 58
72 62 50 36
27 46 67 90
```

The checksum is 798. Group totals are 454 and 344, with 12 and 8 writes. The mean
is 39.9; the final `as i64` truncates it to 39. The audit records eight zipped
pairs. Expected standard output is stored in
[row_pipeline.stdout](row_pipeline.stdout).

Two handled failures are part of the positive execution:

- `configure` updates group A's bias, then rejects a negative group B bias. Both
  plans remain fully initialized. The successful first update remains visible.
- The first candidate layout for A selects rows `[0, 1, 2]`. All indices are in
  bounds, but the group owns rows `[0, 2, 4]`. Validation returns the original
  view. The next candidate succeeds, as does B's candidate.

## 2. Required Prelude Surface

The following signatures describe prelude interfaces, not body-less declarations
permitted in the source file. The existing array, reference, generator, `Option`,
and `Result` rules apply.

```text
fn array<T>() -> Array<T>;
fn len<T>(view: &[T]) -> usize;
fn push<T>(array: &mut Array<T>, item: T) -> void;
fn boxed<T>(value: T) -> Box<T>;
fn unbox<T>(owner: Box<T>) -> T;

fn matrix_from_values<T>(
    rows: usize,
    columns: usize,
    values: Array<T>,
) -> Matrix<T>;
fn matrix_rows<T>(source: &mut Matrix<T>) -> RowView<T>;
fn row_count<T>(view: &RowView<T>) -> usize;
fn column_count<T>(view: &RowView<T>) -> usize;
fn split_rows<T>(whole: RowView<T>, at: usize) -> (RowView<T>, RowView<T>);
fn take_row<T>(remaining: &mut RowView<T>) -> Option<RowView<T>>;
fn append_rows<T>(target: &mut RowView<T>, rows: RowView<T>) -> void;
fn try_row_layout<T>(
    view: RowView<T>,
    layout: RowLayout,
) -> Result<RowView<T>, (RowView<T>, LayoutError)>;
fn element_mut<T>(view: &mut RowView<T>, row: usize, column: usize) -> &mut T;
fn recombine_rows<T>(a: RowView<T>, b: RowView<T>) -> RowView<T>;

fn print(text: &[u8]) -> void;
fn print_i64(value: i64) -> void;
fn abort() -> never;
```

`resume` uses the generated frame's known yielded type, as specified in the
language document. The two `|frame| resume(move frame)` closures obtain their
parameter types from zip's callable parameters and the concrete child frames.
Zip uses those supplied operations; it requires no generator protocol syntax or
additional trusted primitive.

`Matrix<T>` owns one dense row-major allocation. `RowView<T>`
holds row permissions, a source-domain identity, dimensions, and layout metadata.
`LayoutError` contains an error description and no retained source loan. The
prelude also supplies the ordinary descriptor type:

```text
struct RowLayout {
    first: usize;
    count: usize;
    step: usize;
}
```

These contracts are required for the example:

| Operation | Contract |
| --- | --- |
| `boxed` / `unbox` | Transfer the value into or out of a separate allocation. Each payload move checks relocation; moving a Box handle preserves the payload address. |
| `matrix_from_values` | Consume the values and form dense storage in source order. Check dimensions, size arithmetic, and element count; abort on invalid input. Any relocation must satisfy the ordinary movement rules. |
| `matrix_rows` | Delegate the full row domain from the matrix. Retain the required storage and lender dependencies; leave matrix elements initialized. |
| `row_count` / `column_count` | Read descriptor metadata without retaining a reference or granting element access. |
| `split_rows` | Consume the ordered input group and return its prefix and suffix. Preserve source identity, dependencies, separation, and exact coverage. Empty outputs retain source-domain metadata and hold no member permission. Abort on an invalid boundary. |
| `take_row` | On `Some`, transfer the first row's permission and leave the remainder initialized and separate. The result depends on source storage, not on the remainder descriptor. On `None`, establish that the remainder has no members. Retain coverage across both outcomes. |
| `append_rows` | Consume incoming members and add them to the target in order. Require compatible source identity and disjoint permissions. Preserve dependencies and coverage, and combine only justified separation facts. |
| `try_row_layout` | Check source identity, bounds, arithmetic, exact membership, uniqueness, and order. On failure return the unchanged view and error. On success retain the same permissions and release the index table when the descriptor fully represents the group. |
| `element_mut` | Check logical bounds and use only held member permission. Retain source dependencies and restrict conflicting view access until the child loan ends. Abort on an invalid index. |
| `recombine_rows` | Consume compatible groups with complete coverage of one source domain, after conflicting child loans end. Restore source row order and the full view without moving elements or duplicating permission. |
| `print` / `print_i64` | Write text or a decimal integer without adding a newline or retaining the input reference. |

The failed layout conversion is a defined `Result::Err`, not an invalid resource
access. If constant evaluation detects this failure, it must preserve the error
result and its handling code. A numeric descriptor alone cannot authorize access.

The row operations implement generic member and layout contracts. They cannot
recognize the classifier or assume that its body implements parity. The ordinary
`partition_rows` body must establish its own result from those operations.

## 3. Resource Checks Exercised

| Location | Required analysis result |
| --- | --- |
| `make_input` after the first `Some` | The yielded child loan has ended; the frame's internal scratch loan remains. Moving the Box handle is valid. |
| `make_input` after the loop | Only `None` exits the loop. Completion ends the internal loan, so `unbox` can move the payload. |
| `try_update` | The slot is temporarily vacant during the callback. Both returning variants restore Full before returning. |
| `configure` | `?` can return the error while the entire ordinary `&mut Settings` target remains Full. Full does not promise rollback. |
| `partition_rows` | The selected row, accumulated groups, and remainder preserve disjoint ownership and source coverage. No abstract identity is created per iteration. |
| `take_row` returning `None` | Exhaustion proves the remainder empty without requiring an integer theorem about a loop counter. |
| Classifier return | Its captured audit loan ends; row outputs do not retain that loan. The count is readable before the row views end. |
| `prefer_stride` | Both result arms return the same resource group. A failed candidate does not consume its permissions. |
| `swap_values` | Two references from different groups can coexist. Both targets are Full at return after temporary moves. |
| `apply_a` and `apply_b` | Distinct settings fields move into separate environments. Both closures can retain exclusive references to distinct audit fields. |
| `cells_mut` | Each yield retains the required frame and view loans. Ending that result permits the next resume. |
| `zip` producing a pair | The first child projection remains live while the second child resumes. Both can coexist because their source permissions are separate. The pair retains the required outer and child receiver loans while zip is suspended. |
| The zipped processing loop | Both yielded references are used before the iteration ends. The next resume occurs only after both loans end. Callback state permits repeated invocation. |
| `zip` reaching its wildcard arm | The unmatched projection is cleaned up. Completing zip does not assert that both children completed. |
| `transform_groups` cleanup | Destroy zip before its borrowed children, then destroy the children before reborrowing the views. No completed-state move of the unfinished child is assumed. |
| `transform_rows` on the tail | Create fresh element loans by row, including the previously yielded but unprocessed cell. Each loan ends at the inner loop scope. Consuming each callback ends its audit loan. |
| `recombine_rows` and `drop whole` | Complete group permissions are consumed once; ending the restored view releases its source loans. |
| Returning `Report` | No surviving view blocks the matrix-owner move. The caller can obtain a new full view and inspect all cells. |

The callback that classifies rows runs exactly five times. Repeated classification
during access would change the audit count and violate the intended contract.
The runtime trace must also confirm that both successful stride conversions
release their membership tables; equal numerical output alone does not prove
compact representation.

For zip, check eight yielded pairs and a ninth resume attempt that creates and
cleans up one unmatched left projection. The final matrix assertion checks that
the first tail cell is calibrated to 27, rather than being skipped and left at 17.
Repeat the integration case with empty, equal-length, left-shorter, and
right-shorter groups when the interpreter is available. Both step operations run
left to right on each attempt, including the final attempt.

## 4. Validation Status

The source uses the documented braces, semicolons, explicit moves and reborrows,
postfix types, closure captures, and numeric conversions. No method lookup,
implicit receiver borrow, exception path, protocol declaration, or raw pointer is
required. There is no trusted `partition_rows` implementation hidden in the
prelude, and zip is ordinary generator code.

The numeric result can be checked independently. Acceptance of the source,
convergence of its analysis, and the runtime resource trace remain tests for the
future compiler and interpreter. This example specifies an expected positive
result; it does not establish that those implementations already exist.
