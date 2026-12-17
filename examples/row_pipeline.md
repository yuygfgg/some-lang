# Calibrate matrix rows in place

[Source](row_pipeline.lang) · [Expected output](row_pipeline.stdout) · [All examples](README.md)

The program fills a 5 × 4 matrix with the integers 1 through 20 in row
order. It applies a different calibration to each group of rows.
Both groups write to the original matrix.

Run the default example from the repository root.

```sh
target/release/some-lang run --manifest-path examples/some.toml
```

## Follow the data

Start at `run_pipeline`. Row and column indices start at zero.

| Group | Rows | Gains by column | Bias | Writes | Total |
| --- | --- | --- | ---: | ---: | ---: |
| A | 0, 2, 4 | 1, 2, 3, 4 | 10 | 12 | 454 |
| B | 1, 3 | 4, 3, 2, 1 | 20 | 8 | 344 |

`partition_rows` calls the classifier once per row. The classifier borrows
`audit.routed` to count calls. The returned views borrow the matrix, so
the program can read the counter while both views are live.

`swap_values` exchanges the first cell of each group. Each calibration
then computes `value * gain[column] + bias`. For example, the first cell
of A now holds 5 and becomes `5 * 1 + 10 = 15`. The first cell of B now
holds 1 and becomes `1 * 4 + 20 = 24`.

After recombination, the rows have their original order.

```text
15 14 19 26
24 38 34 28
19 30 43 58
72 62 50 36
27 46 67 90
```

The checksum is 798. The mean is 39.9. The program truncates the mean to
39 for display. The audit counts 20 calibration writes and excludes the
two writes from the swap.

## Why the last row needs a separate pass

`cells_mut` lends one writable cell at a time. The `zip` generator advances
A first and B second. Each loop iteration releases the pair before the next
call to `zip`.

After eight pairs, B has no cells left. On the ninth attempt, A lends
the first cell of row 4 before B reports exhaustion. The unmatched
reference goes out of scope, but A's iterator has already advanced.

`transform_groups` drops `zip` and both cell iterators. It then starts
at the first unpaired **row** in each view. This visits the skipped cell
and changes 17 to 27. Resuming A's iterator would miss that cell.

## What the error paths preserve

- `configure` accepts the first bias and rejects the second. Both plans
  remain initialized. The first update survives the error.
- `prefer_stride` first requests rows 0, 1, and 2 for A. Row 1 belongs
  to B. The failed conversion returns the original view. A second request
  with stride 2 selects exactly rows 0, 2, and 4.

## Prelude contracts and tests

The [matrix operations](../std/prelude/builtins/matrix.lang) split a view
into disjoint groups. Recombination requires complete coverage of the same
matrix. The program releases all cell borrows before recombination and
drops the final view before returning the matrix.

See [matrix views](../skills/some-lang/references/08-matrix.md) and
[lending generators](../skills/some-lang/references/05-iteration.md#57-zipping-two-lending-generators)
for smaller examples. The [runtime tests](../tests/matrix_full_runtime.rs)
check the output and matrix contents. The [acceptance tests](../tests/acceptance_contracts.rs)
also check the ninth attempt, the write order, and the cleanup order.
