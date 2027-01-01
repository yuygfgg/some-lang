# 09 Matrices and Row Views

Two probes each produce one reading per second. After two seconds, the program has received four numbers, `[1, 2, 3, 4]`. To compare how the same probe's readings change over two seconds, the program must determine which positions in the array correspond to time and probe number.

Convention: each row corresponds to one sample, each column corresponds to one probe, and data is stored by row. The first second's readings are 1 and 2, and the second second's readings are 3 and 4.

```text
                probe 0   probe 1
row 0               1         2
row 1               3         4
```

Under this convention, the 4 in the lower-right corner and the 2 in the row above come from the same probe. To change the lower-right reading into its change from the previous second, compute 4 − 2. For a one-dimensional array, the index can be computed as `row × columns + column`. A matrix stores the row and column counts together with the data and also lets the program hand different regions to different functions.

## 9.1 Partitioning a Matrix into Contiguous Rows

The slices in Chapter 3 access a contiguous range of elements. A row view `RowView<T>` instead accesses a group of rows in a matrix. The view borrows the matrix's storage and records which rows are currently accessible, so creating a view does not copy matrix elements.

The following divides the matrix into two views: `top` contains the first row and `bottom` contains the second. The two calls to `element_mut` use the same row and column numbers, but because they belong to different views, they access different elements.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let @m = matrix_from_values(2, 2, [1, 2, 3, 4]);
    let (@top, @bottom) = split_rows(matrix_rows(&mut m), 1);
    {
        let a = element_mut(&mut top, 0, 1);
        let b = element_mut(&mut bottom, 0, 1);
        *b -= *a;
    }
    let @all = recombine_rows(move top, move bottom);
    let cell = element_mut(&mut all, 1, 1);
    @(fmt::println) { *cell };
}
```

```output
2
```

`matrix_from_values(rows, cols, values)` arranges elements by row and requires the array length to equal the product of the row and column counts. The function takes ownership of the array; if the array is stored in a variable, pass `move values`.

`matrix_rows` takes an exclusive borrow of the entire matrix. After partitioning, both views number their rows starting at 0. The assignment is the last use of both cell references. The program can then recombine the views.

The table below lists the correspondence between view coordinates and original matrix coordinates.

| Position in the expression | Corresponding original row, column | Before the operation | After the operation |
| --- | --- | ---: | ---: |
| top's (0, 1) | (0, 1) | 2 | 2 |
| bottom's (0, 1) | (1, 1) | 4 | 2 |

Processing functions can always use the view's local coordinates, while the caller specifies the region by partitioning the view. The same function can therefore process the upper and lower halves separately without receiving the original matrix's starting row number.

## 9.2 Grouping Rows and Strided Layouts

Now extend sampling to three seconds and apply different calibration values to even and odd rows. Add 10 to the readings in rows 0 and 2, and subtract 1 from row 1. A one-off calibration can branch directly on the row number. If an existing `adjust` function can calibrate a group of rows, the rows in the same group can also be organized into a view to reuse that function.

Partitioning with a single split point cannot separate rows 0 and 2 into their own group. `partition` works by taking rows that have not yet been processed and appending them to one of two views according to the parity of their original row number. The numbers in the table below are original matrix row numbers.

| Operation | Rows `even` can modify | Rows `odd` can modify | Rows `pending` has not yet assigned |
| --- | --- | --- | --- |
| Start | empty | empty | 0, 1, 2 |
| Take 0 | 0 | empty | 1, 2 |
| Take 1 | 0 | 1 | 2 |
| Take 2 | 0, 2 | 1 | empty |

Every step in the table preserves the same condition: each row of the original matrix belongs to exactly one view. The condition holds before the loop starts and still holds after each iteration; it is called a **loop invariant**. It guarantees that the final two groups are disjoint and that no row is missing.

To create two empty views, the program calls `split_rows(..., 0)` twice. The two empty views and the remaining rows then all come from the same matrix, so they can receive rows taken from the remaining set.

`partition` performs the grouping, and `adjust` performs the modifications. Between them, `compact` changes only the view's representation. For example, the row sequence 0, 2, 4 is uniquely determined by starting row 0, row count 3, and stride 2.

```some-lang
import /fmt as fmt;

fn partition<T>(m: &mut Matrix<T>) -> (RowView<T>, RowView<T>) {
    let (@even, rest) = split_rows(matrix_rows(move m), 0);
    let (@odd, @pending) = split_rows(move rest, 0);
    let @i: usize = 0;
    while (true) {
        match (take_row(&mut pending)) {
            Option::Some(row) => {
                if (i % 2 == 0) { append_rows(&mut even, move row); }
                else { append_rows(&mut odd, move row); }
                i += 1;
            },
            Option::None => { break; },
        }
    }
    drop pending;
    (move even, move odd)
}

fn compact<T>(v: RowView<T>, start: usize) -> RowView<T> {
    let layout = RowLayout { first: start, count: row_count(&v), step: 2 };
    match (try_row_layout(move v, layout)) {
        Result::Ok(rows) => move rows,
        Result::Err((original, _)) => move original,
    }
}

gen cells(v: &mut RowView<i64>) -> &mut i64 {
    let h = row_count(&*v);
    let w = column_count(&*v);
    for (i in 0..h) {
        for (j in 0..w) { yield element_mut(&mut *v, i, j); }
    }
}

fn adjust(v: &mut RowView<i64>, delta: i64) -> void {
    let @items = cells(move v);
    for (x in &mut items) { *x += delta; }
}

fn main() -> void {
    let @m = matrix_from_values(3, 2, [1, 2, 3, 4, 5, 6]);
    let (a, b) = partition(&mut m);
    let @even = compact(move a, 0);
    let @odd = compact(move b, 1);
    adjust(&mut even, 10);
    adjust(&mut odd, -1);
    let @all = recombine_rows(move even, move odd);
    let @items = cells(&mut all);
    for (x in &mut items) { @(fmt::println) { *x }; }
}
```

```output
11
12
2
3
15
16
```

Take the reading 5 as an example. It was originally at row 2, column 0, and after grouping it is at row 1, column 0 of the even-row view. Substituting into `first + i * step`, view row 1 maps to original matrix row 2. After calibration, this position holds 15. Recombination restores the original matrix row order, so 15 appears on the fifth output line.

A layout transformation must preserve the view's existing row set and order. For example, if `even` could repoint its second row to original matrix row 1, it would share write permission for that row with `odd`, breaking the invariant established during grouping.

If you store a custom layout in an array, [Chapter 3A](03a-selections.md)
shows how to justify two separate cell accesses. Recombination also
requires the groups to cover every row of the matrix exactly once.

`try_row_layout` checks whether the rows described by a positive-stride layout match the original view row by row. Even though 0 and 1 are both valid row numbers, they cannot replace the original 0 and 2. On failure, the function returns the original view and a `LayoutError`, so `compact` can still return the original view and continue.

When `take_row` returns `None`, all rows have been assigned. When recombining the two groups, the checker must confirm that they come from the same matrix and cover exactly all rows of the original matrix. Discarding a group that still has remaining rows, or attempting to combine groups from different matrices, may cause the checker to report `C013`. Borrows of cells must also end before recombination. In this example, the generator's borrow of the view ends before `adjust` returns.

Suppose a split leaves a third view named `tail`. Check
`row_count(&tail) == 0` before you drop it. On that branch, the checker
knows that dropping `tail` loses no rows. A view with zero columns can
still contain rows. An earlier count can also become stale after
`append_rows`.

### Pairing Cells Across the Two Views

The [`zip` from Chapter 5](05-iteration.md#57-zipping-two-lending-generators) also works with two `cells` frames. In this example `even` lends four cells and `odd` lends two. Their first cells both have local coordinates `(0, 0)`, but partitioning gave the views separate rows. We can keep the first cell borrowed while requesting the second.

The first two pairs cover original rows 0 and 1. A third attempt obtains the first cell of row 2 before finding that `odd` is exhausted. To process all of row 2, release the pair generator, then both `cells` frames, and revisit the even view from local row 1. Simply continuing the left cursor would skip the first cell of that row.

**Exercise** Change the row count passed to `matrix_from_values` in the second program to 1 and delete the last four input values. The odd-row group is now empty, and the expected output is only 11 and 12. Restore the original three-row matrix, then change the stride in `compact` to 1, record how many layout transformations fail, and verify that the program still produces the same calibration result when it uses the original view.

[Previous chapter](08-io.md) · [Next chapter · Asynchronous Waiting and Concurrency](10-tasks.md) · [Contents](../SKILL.md)
