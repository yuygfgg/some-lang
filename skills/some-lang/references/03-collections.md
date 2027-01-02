# 03 Arrays, Slices, and Text

Python list slicing creates a new list. In the following program, modifying the first item of the slice leaves the corresponding position in the original list unchanged.

```python
xs = [10, 20, 30, 40]
middle = xs[1:3]
middle[0] = 99
print(xs[1])
```

The program outputs 20. When the slice is created, the corresponding positions in the two lists refer to the same elements, but the assignment replaces only one item in the new list. The following compares the analogous operations in some-lang.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let @xs = [10, 20, 30, 40];
    {
        let middle = &mut xs[1..3];
        middle[0] = 99;
    }
    @(fmt::println) { xs[1] };
}
```

```output
99
```

A some-lang slice reference describes a contiguous region of the original array; it can be understood in terms of a starting position and a length. The range `1..3` covers original array indices 1 and 2. Within the slice, numbering starts at 0, so `middle[0]` and `xs[1]` refer to the same location. The assignment is the last use of `middle`. It leaves 99 in the original array. You can remove the inner braces and still read `xs[1]` after the assignment.

```text
original index   0     1     2     3
original array  10    20    30    40
                      ↑     ↑
window index           0     1
```

## 3.1 Three Common Sequence Types

An acquisition program usually cannot know the number of readings in advance, so a growable `Array<i64>` is appropriate. If each record transmitted by a device occupies exactly four bytes, `[u8; 4]` can store one record. The length of such an array is part of its type.

For a statistics function, it does not matter which kind of array the input comes from. As long as the function knows the starting point and length of the contiguous data, it can iterate over the integers. Chapter 1's `summarize` therefore accepts `&[i64]`, and integer slices of both array types can be passed as arguments. C++ `std::span` is often used for similar interfaces.

The range of a slice determines which operations are allowed. For example, `middle` covers only the two items in the middle of `xs`. Its end is still inside the original array, so inserting a new element there would require moving data outside the slice range. For this reason, a slice can modify existing elements, while operations that change the length require access to the entire container.

| Need | Declaration or call | Key property |
| --- | --- | --- |
| Dynamic list | `let @a = [1, 2];` | Defaults to `Array<i64>` with heap storage |
| Empty list | `let @a: Array<i64> = [];` or `array::<i64>()` | An empty literal needs an element-type context |
| Fixed-size buffer | `let @buf: [u8; 4] = [0, 0, 0, 0];` | Inline storage, length is part of the type, initial values listed individually |
| Contiguous read-only or writable window | `&a[1..3]`, `&mut a[..]` | Borrows a half-open range without copying data. Indices and bounds use `usize` |
| Accept a temporary constant sequence | `f(&[1, 2, 3])` | Evaluated item by item; the temporary inline array lives for the call. A reference to a local temporary array cannot be returned |

### Moving an Array While an Element Is Borrowed

Which address must stay valid for `r` below? [Chapter 2](02-ownership.md#28-following-borrows-through-a-call) gives us a way to find out. Trace the result of `first` back through the call to the storage it borrows.

```some-lang
import /fmt as fmt;

fn first(xs: &mut Array<i64>) -> &mut i64 { &mut xs[0] }

fn main() -> void {
    let @a: Array<i64> = [12, 7];
    let r = first(&mut a);
    let b = move a;
    *r += 1;
    let second = b[1];
    drop r;
    @(fmt::println) { "{} {}", second, b[0] };
}
```

```output
7 13
```

`first` returns a reference to element 0 in the heap buffer. Moving the `Array` transfers ownership of that buffer to `b` and leaves the elements in place. The reference still works, and its exclusive access still applies. Reading `b[1]` into `second` is valid. Change that read to `b[0]` to see C008. The later `drop r;` keeps the exclusive borrow live through the read. An operation that could relocate the buffer, such as `push`, also has to wait.

Change both array types to `[i64; 2]`. The same move now fails checking.

```some-lang error=C008
fn first(xs: &mut [i64; 2]) -> &mut i64 { &mut xs[0] }

fn main() -> void {
    let @a: [i64; 2] = [12, 7];
    let r = first(&mut a);
    let b = move a;
    *r += 1;
}
```

This time element 0 lives inside `a` itself. Moving `a` would relocate the very storage that `r` needs. Make the last use of `r` before the move. The same distinction explains why a [suspended generator](05-iteration.md#56-when-can-a-generator-frame-move) can sometimes travel inside a `Box` even when it cannot be taken out.

## 3.2 Element Types During Iteration

The following program selects readings strictly greater than zero from the input, adds one to each, removes the first, and sums the rest. It contains three `for` loops that read, modify, and move out elements, respectively, and the type of the loop variable `x` changes accordingly.

```some-lang
import /fmt as fmt;

fn positives(xs: &[i64]) -> Array<i64> {
    let @out = array::<i64>();
    for (x in xs) {
        if (*x > 0) { push(&mut out, *x); }
    }
    move out
}

fn main() -> void {
    let @a = positives(&[12, -2, 7, 0, 9]);
    for (x in &mut a[..]) { *x += 1; }
    let first = remove(&mut a, 0);
    let @rest = 0;
    for (x in move a) { rest += x; }
    @(fmt::println) { "{} {}", first, rest };
}
```

```output
13 18
```

The first loop borrows the input, so `x` has type `&i64`. The expression `*x` copies the current integer, and `push` appends it to the output array. When the function returns, the array contains `[12, 7, 9]`. In the second loop, `x` is `&mut i64`, so `*x += 1` modifies the array in place, producing `[13, 8, 10]`.

`remove` deletes and returns 13, and the remaining two items shift forward. The array is now `[8, 10]`. The third loop consumes the entire array, so `x` has type `i64`, and the final result is 18.

If the elements were replaced with noncopyable file handles, the third loop could similarly transfer ownership of each handle to a processing function. If the loop exits early, the elements not yet visited are cleaned up.

### Removing Elements and Moving Elements Out

`remove(&mut a, i)` deletes the element at index `i`, shifts subsequent elements forward, and decrements the array length. `move a[i]`, by contrast, preserves the array length and the indices of the other elements, leaving a vacancy at the original position. To read that position again, a new value must first be written with `a[i] = ...;`. To delete all elements, use `clear(&mut a)`.

To access both the index and the value, write `for (i in 0..len(xs))`. Use `len(xs)` for slices and `len(&a[..])` for arrays. some-lang does not support Python's negative indices, and it does not automatically truncate slices that exceed their bounds. An out-of-bounds access terminates the program. While a borrow of an array element is still live, reallocation could invalidate it, so such operations are restricted.

## 3.3 Partitioning Non-Overlapping Writable Regions

A device stores two sets of readings in the same buffer. The first two items `[10, 20]` are baseline values from two probes, and the last two `[13, 18]` are current readings. Calibration must preserve the baselines and change the last two values to 13 − 10 and 18 − 20, respectively.

A slice excludes its upper bound. Two slices of the same array can meet
at a variable index without sharing an element.

```some-lang
import /fmt as fmt;

fn adjust(xs: &mut [i64], mid: usize) -> void {
    let base = &xs[..mid];
    let current = &mut xs[mid..];
    current[0] -= base[0];
}

fn main() -> void {
    let @a = [10, 20, 13, 18];
    adjust(&mut a[..], 2);
    @(fmt::println) { a[2] };
}
```

```output
3
```

The first slice ends where the second starts. Change `&xs[..mid]` to
`&xs[..mid + 1]`. Both slices now include element `mid`, so the checker
reports C008 at the exclusive borrow. Restore the original bound.

The program also needs at least one element in each slice to use index 0.
The runtime checks the bounds. This example needs `0 < mid` and
`mid < len(&*xs)`.

To divide the entire slice in one operation, use `split_at`. Each element
belongs to exactly one part.

Thus, in `current[i] -= base[i]`, the same index corresponds to two different locations in the original array. For `i = 0`, for example, the read comes from original index 0 and the write goes to index 2.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let @a: [i64; 4] = [10, 20, 13, 18];
    let (base, current) = split_at(&mut a[..], 2);
    for (i in 0..len(&*base)) {
        current[i] -= base[i];
    }
    match (recombine_slices(move base, move current)) {
        Result::Ok(all) => {
            @(fmt::println) { "{} {}", all[2], all[3] };
        },
        Result::Err((left, right)) => {
            drop left;
            drop right;
            abort();
        },
    }
}
```

```output
3 -2
```

`split_at` consumes the original exclusive reference and returns two exclusive references. If the original reference is already stored in a local variable `whole`, the call should be written `split_at(move whole, mid)`.

`recombine_slices` attempts to merge the two parts. They must come from the same storage, be adjacent, and be in the correct order. You can also access the original array after both borrows end at their last uses.

The example uses `match` to handle the two outcomes of recombination separately. On success, `all` refers to the entire range. On failure, the function returns the original two parts, and the caller can still use them separately. The next chapter explains how to define and handle such return values.

### Interleaved readings

Two sensors can share a buffer. The first sensor writes indices 0, 2 and 4.
The second sensor writes indices 1, 3 and 5. Use [`/slice`](../../../std/slice/README.md)
to borrow the readings of one sensor without moving them.

```some-lang
import /fmt as fmt;
import /slice;

fn main() -> void {
    let @data = [1, 10, 2, 20, 3, 30];
    {
        let @second = data[..].strided_mut(1, 2);
        *second.at_mut(1) += 5;
    }
    let first = data[..].strided(0, 2);
    @(fmt::println) { "{} {}", *first.at(1), data[3] };
}
```

```output
2 25
```

The first argument is the starting index. The second is the distance
between readings in elements. Logical index 1 of `second` selects source
index `1 + 1 * 2`. Use [`split_lanes_mut`](../../../std/slice/README.md#split_lanes_mut)
to write both sensors through independent views of the same array.

### When a layout hides the selected positions

Prefer a direct comparison, `split_at`, or separate lanes when the layout
permits it. A device can also supply a conversion from a sensor number
to a physical index. Save the two results as `i` and `j`. Test `i != j`
before borrowing both cells. [Chapter 2A](02a-conditions.md#2a5-track-changes-between-tests)
explains when that comparison still applies. [Chapter 3A](03a-selections.md)
shows how to justify one access inside the function that knows the layout.

## 3.4 Byte Representation of Text

`"café"` is a `&[u8]` pointing to static UTF-8 data with length 5. Slicing by bytes may split a character, such as the two bytes of `é`. Ordinary strings support `\n`, `\r`, `\t`, `\0`, `\"`, and `\\`. Raw literals such as `r#"a"b"#` preserve internal quotes and backslashes and may span lines. There are no character literals. To compare against a delimiter, use `"\n"[0]` or the decimal byte 10.

`==` applies to numbers and booleans. To compare the byte contents of two texts, compare their lengths first and then compare byte by byte. The following example uses this method to count occurrences of each word while preserving the order in which words first appear.

In Python, the usual form is `counts[word] = counts.get(word, 0) + 1`. This example uses an array to preserve the order of the first occurrences. Each record is a `struct` that contains a word and a count. [The next example](#using-a-library-collection) uses a map from the standard library.

`record` first scans the existing records; if it finds a match, it increments the count and returns. If no match is found, it must append a record to the table. Its parameter must therefore allow changing the entire array's length. Each lookup compares existing keys in sequence, which is suitable when the number of distinct words is small.

```some-lang
import /fmt as fmt;

fn equal(a: &[u8], b: &[u8]) -> bool {
    if (len(a) != len(b)) { return false; }
    for (i in 0..len(a)) {
        if (a[i] != b[i]) { return false; }
    }
    true
}

struct Entry { key: &[u8]; count: i64; }

fn record(rows: &mut Array<Entry>, key: &[u8]) -> void {
    for (row in &mut rows[..]) {
        if (equal((*row).key, key)) {
            (*row).count += 1;
            return;
        }
    }
    push(rows, Entry { key: key, count: 1 });
}

fn main() -> void {
    let @rows = array::<Entry>();
    let labels = ["red", "blue", "red"];
    for (label in move labels) { record(&mut rows, label); }
    for (row in &rows[..]) {
        @(fmt::println) { "{} {}", (*row).key, (*row).count };
    }
}
```

```output
red 2
blue 1
```

When the third word `red` is processed, the table already contains `(red, 1)` and `(blue, 1)`. The first entry matches, and its count increases to 2. The `return;` here ensures that one call updates only one entry. Without it, a `(red, 1)` entry would also be appended after the loop. Removing the count update and keeping only the early return turns the same lookup process into stable deduplication.

### Lifetimes of Keys in the Frequency Table

In the example, `labels` stores references to string literals. When the loop ends, the array has been consumed, but the static bytes corresponding to the literals are still valid, so the table's keys can continue to refer to them.

If words come from a file-reading buffer that is reused repeatedly, the next read overwrites the previous bytes. The frequency table must preserve the old contents, so `Entry.key` can be changed to `Array<u8>`. Before inserting a new key, copy the bytes into a new array with `for (b in key) { push(&mut bytes, *b); }`, then move the array into the record with `move bytes`. Cloning a `&[u8]` copies only the reference and cannot preserve the contents of the buffer.

When comparing and printing, use `&(*row).key[..]` to borrow the bytes in the record. To concatenate text, the bytes of each part can also be appended in sequence to the same array and finally output with `@(fmt::println) { &out[..] };`.

**Checker limitation** If slices from two different dynamic arrays are stored in the same array, the current slice `s` may point to different storage regions during iteration. As long as every possible target is readable, the checker allows copying a value such as `s[0]`. However, taking a slice of `s` again, as in `&s[..]`, may still trigger `C001`. Call the processing function separately when the source is known, or store the text in a single byte array and record the start and end indices of each segment.

If a branch identifies the backing array and the checker cannot recover
that fact, see [Identifying the array behind a slice](03a-selections.md#3a3-identifying-the-array-behind-a-slice).

**Exercise** Change `equal` to determine whether one byte string is a prefix of another. The empty prefix matches every input, and a prefix longer than the input returns `false` directly. When comparing, the loop bound should be the prefix length.

### Using a library collection

The frequency table above scans every entry until it finds the key.
For a larger table, use `Map<Array<u8>, i64>` from `/collections`.
The map owns each key. It can look up a word with a borrowed byte slice.

**Example — reuse a buffer after recording a word**

The first call stores a copy of `red`. The next line changes the buffer
to `bed`. A lookup for `red` still finds the original entry. `get_mut`
returns a [matching count or `None`](04-results.md). Only the `None`
branch needs to copy the word.

```some-lang
import /fmt as fmt;
import /collections;
import /unwrap;

fn record(counts: &mut Map<Array<u8>, i64>, word: &[u8]) -> void {
    match ((*counts).get_mut(word)) {
        Option::Some(n) => { *n += 1; },
        Option::None => { let _ = (*counts).insert(copy(word), 1); },
    }
}

fn main() -> void {
    let @counts = map::<Array<u8>, i64>();
    let @buffer = copy("red");
    record(&mut counts, &buffer[..]);
    buffer[0] = "b"[0];
    record(&mut counts, &buffer[..]);
    record(&mut counts, "red");
    @(fmt::println) { "{} {}", *counts.get("red").unwrap(), *counts.get("bed").unwrap() };
}
```

```output
2 1
```

See `std/collections/maps.md` for text keys and borrowed queries. Use
`Set<T>` to keep distinct items. Use `Deque<T>` for a queue or
`BinaryHeap<T>` to process items by priority.

[Previous chapter](02-ownership.md) · [Optional chapter · Local Assumptions About Array Access](03a-selections.md) · [Next chapter · Data Types and Error Handling](04-results.md) · [Contents](../SKILL.md)
