# 02 Ownership and Borrowing

The `summarize` function from the previous chapter accepts an integer slice `&[i64]`. The function only needs to read the elements, and the caller can continue using the original array after the statistics are computed. If the parameter type were changed to `Array<i64>`, the operations available to the caller would change even if the function computed exactly the same result.

The signature tells us how the array enters the call. To work out what the caller can do afterward, some-lang also checks how the function **moves, stores, and returns** the values it receives. For example, a function can take two exclusive references of the same type and return just one. [Section 2.8](#28-following-borrows-through-a-call) shows why changing only the function body can make the caller's next line invalid.

When tracing a program, keep two questions separate. **Which locations still hold a value?** Moving an array leaves its old location vacant. **Which locations do live values still depend on?** Moving a reference transfers its dependence on the original data. The compiler tracks both as control flows through calls, branches, and loops.

## 2.1 Moving and Cloning an Array

```python
a = [12, 7]
b = a
b.append(9)
print(a)       # [12, 7, 9]
```

In Python, `a` and `b` point to the same list. After appending an element through `b`, accessing the list through `a` also shows the modification. Therefore, if the original data must be preserved to compare readings before and after calibration, merely executing `b = a` does not achieve that.

In some-lang, ownership of the original array can be transferred from `a` to `b`, or an independent copy can be created. First consider transferring ownership.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let a = [12, 7];
    let @b = move a;
    push(&mut b, 9);
    @(fmt::println) { len(&b[..]) };
}
```

```output
3
```

`a` is initially the **owner** of the array. If ownership were not transferred, the compiler would arrange to release the array's storage when `a` leaves scope. `move a` transfers ownership to `b`, which is then responsible for releasing the original array. This process is called a **move** and does not copy the elements one by one.

If the final line is changed from `&b[..]` to `&a[..]` when computing the length, the compiler reports that the value of `a` has already been moved. At this point the location holding `a` is vacant and cannot be read.

To keep a backup, change `let @b = move a;` to `let @b = clone(&a);`. There are now two independent arrays. The append affects only `b`, and `len(&a[..])` is still 2.

Cloning an array requires cloning each element. If only the first pre-calibration reading must be preserved, copying the entire array incurs unnecessary overhead.

## 2.2 Shared and Exclusive Borrows

Assume the array is non-empty. The function `first` only needs to read the first item during the call and return an integer copy. The caller can **borrow** the array to the function with `&a[..]`. During the borrow, the function can access the original data, and the array remains owned by the caller.

The calibration function `bump` also does not need to own the array, but it must add one to every reading. The `&mut` in the parameter type denotes an exclusive borrow, which allows the function to modify elements within the borrowed range.

The following program first saves the first reading, then calibrates the entire array, and finally performs a clone and a move on the calibrated data.

```some-lang
import /fmt as fmt;

fn first(xs: &[i64]) -> i64 { xs[0] }

fn bump(xs: &mut [i64]) -> void {
    for (x in &mut xs[..]) { *x += 1; }
}

fn main() -> void {
    let @a = [12, 7];
    let old = first(&a[..]);
    bump(&mut a[..]);
    let copy = clone(&a);
    let @b = move a;
    push(&mut b, 9);
    @(fmt::println) { "{} {} {}", old, copy[0], len(&b[..]) };
}
```

```output
12 13 3
```

`old` is still 12, and after calibration `a[0]` is 13. The integer copy returned by `first` is independent of the original array. If the function returned a reference to the first item instead, that reference would still depend on the array after the call, and subsequent modifications would be restricted.

The table below lists the ownership changes at each stage of the program.

| Completed operation | Owner of the array | Effect on subsequent access |
| --- | --- | --- |
| `first(&a[..])` | `a` | The function returns an integer copy; the read-only borrow ends with the call. This assumes the array is non-empty |
| `bump(&mut a[..])` | `a` | The function may modify elements during the exclusive borrow, which ends when the call returns |
| `clone(&a)` | `a` and `copy` each own an array | Elements are cloned one by one; appending to one array does not change the other |
| `let @b = move a;` | `b` | Ownership of the original array is transferred to `b`; `a` cannot be read until it is reassigned |

Here both calls release their borrows on return. To check that conclusion, look at what survives each call. `first` copies an integer out, and `bump` writes integers back. Neither leaves a reference in the result or in storage accessible to the caller.

## 2.3 How Borrowing Restricts Access

Suppose a program first saves a reference to the first element with `&a[0]`, then appends many elements to the array. Reallocation may move the entire buffer to a new address, invalidating the original reference. Even in a single-threaded program, performing these two operations in sequence causes a problem.

To keep accesses valid during a borrow, some-lang restricts access to the same location. Multiple shared references may coexist at the same time, and all of them may only read data. Modifying data requires exclusive access. While an exclusive borrow is live, other code cannot bypass it to read or write the original location directly.

The [receiver selector](01-start.md#19-receiver-selectors-on-ordinary-functions) on `increase` lets us compare a borrow supplied by a dot call with one stored in a variable.

```some-lang
import /fmt as fmt;

fn increase(by: i64, n: &mut i64) -> void = n.raise { *n += by; }

fn main() -> void {
    let @n = 4;
    n.raise(2);
    let p = &mut n;
    *p += 1;
    drop p;
    @(fmt::println) { n };
}
```

```output
7
```

`n.raise(2)` calls `increase(2, &mut n)`, raising 4 to 6. The compiler first tries the receiver as written. If the designated parameter expects `&T` or `&mut T`, it can borrow a suitable location of type `T`. Here `let @n` permits the exclusive borrow. Only the receiver gets this convenience. Other arguments follow the usual call rules, and a by-value receiver still needs an explicit `move` for an existing noncopyable value.

The call releases its borrow, so `let p = &mut n;` can borrow the same integer again. The binding `p` has no `@` because it always holds the same reference. Its type `&mut i64` allows `*p += 1` to change the integer to 7. After `drop p;` the program can read `n` directly.

For integers, `let b = a;` is valid because integers implement `Copy`, and assignment copies them directly. Shared references are also copyable, but copying a reference only creates another reference to the same object. As long as any one of them remains live, the original object remains subject to the borrow rules.

## 2.4 Choosing Parameter Types by Function Purpose

Suppose the caller holds an array `a` of type `Array<i64>`. The table below compares four common parameter types and their effects on the caller.

| Parameter | Argument | Can `a` still be used after the call? |
| --- | --- | --- |
| `xs: &[i64]` | `f(&a[..])` | Yes; if the result retains a borrow, writes must wait |
| `xs: &mut [i64]` | `f(&mut a[..])` | Yes after the borrow ends, and the modifications are visible |
| `xs: &mut Array<i64>` | `f(&mut a)` | Yes after the borrow ends; the length may also change |
| `xs: Array<i64>` | **`f(move a)`** | No. Write `move` even for the last use. A new value can be passed directly as `f([3, 4])` |

`summarize` only reads a contiguous sequence, so a shared slice is sufficient. If the function must calibrate existing elements, it can borrow a writable slice. If it must also append records, it needs to borrow the entire mutable array. The last form applies when the function must retain or consume the array, in which case the caller no longer holds the original.

## 2.5 Merging Two Arrays

Suppose two arrays hold large objects and the original arrays are no longer needed after merging. The first array can be retained, and the elements of the second moved into it one by one. This completes the merge even when the elements are not copyable.

`T` in `Array<T>` stands for the element type. The function below uses the same `T` for both parameters, indicating that they must have the same element type. Type parameters are covered in detail in Chapter 6.

This example uses `Box<i64>` as the element type. `Box<T>` owns a separately allocated storage block holding a value of type `T`. `boxed(2)` creates a `Box` containing the integer 2, and `unbox` consumes the `Box` and extracts its value. A `Box` cannot be copied implicitly, so it can verify that the merge function relies only on moves.

In the loop, ownership of each element moves from `right` into the loop variable `item`, and then through `push` into `left`. When the function returns, the caller receives the merged array.

```some-lang
import /fmt as fmt;

fn concat<T>(@left: Array<T>, right: Array<T>) -> Array<T> {
    for (item in move right) { push(&mut left, move item); }
    move left
}

fn main() -> void {
    let a = [boxed(2)];
    let b = [boxed(5)];
    let joined = concat(move a, move b);
    for (item in move joined) { @(fmt::println) { unbox(move item) }; }
}
```

```output
2
5
```

The `@left` in the parameter declaration allows the function to modify `left`. The `move a` at the call site indicates that the caller transfers ownership of the array. These two markers describe mutability and ownership transfer separately.

### New Values and Values in Existing Locations

`boxed(2)` directly produces a new value that can initialize an array element. `item`, by contrast, is a variable that already holds a value. After its value is handed to `push`, the variable's original location becomes vacant, so `move item` is required.

Variables, fields, array elements, and dereference expressions can all denote locations that hold values. The operands of `move` and `drop` must be such locations. Even for integers, an explicit move leaves the original location vacant.

Numbers, booleans, `()`, function items, and shared references are copied implicitly. An ordinary aggregate whose members are all copyable and which has no custom destructor is usually copyable as well. For `Array`, `Box`, exclusive references, generator frames, and types with destructors, choose borrowing, moving, or explicit cloning according to the use case.

Both `clone(&x)` and `x.clone()` call the type's clone operation. `Array` clones each element. `Box` clones its contents into a separate allocation. Cloning a [`Shared` handle](10a-sharing.md#10a2-returning-two-handles-to-one-array) creates another owner of the same storage.

`Copy` types also support cloning by default. For credentials that may be used only once, `impl !Copy for Permit;` can disable implicit copying while restricting how credentials are created and cloned.

## 2.6 What Keeps a Borrow Live?

A local reference can release its borrow at its last use. The compiler
checks which paths can still use the reference. This is called a
**non-lexical lifetime** (NLL).

```some-lang
import /fmt as fmt;

fn main() -> void {
    let @n = 4;
    let r = &n;
    @(fmt::println) { *r };
    n += 1;
    @(fmt::println) { n };
}
```

```output
4
5
```

The first call reads through `r`. No later operation uses `r`, so the write
to `n` is valid. If a loop can read through `r` on its next iteration, that
read keeps the borrow live across the end of the loop body.

If a write and a later read depend on different conditions, check whether
one path can reach both. [Chapter 2A](02a-conditions.md#2a7-follow-a-borrow-across-branches-and-loops)
works through an example where the write is safe.

A copy can keep the same borrow live. The following program fails with
C008 because the last call reads through `other` after the write.

```some-lang error=C008
import /fmt as fmt;

fn main() -> void {
    let @n = 4;
    let r = &n;
    let other = r;
    drop r;
    n += 1;
    @(fmt::println) { *other };
}
```

An explicit `drop r;` counts as a use. Place the drop before the write or
omit it if no later operation needs `r`. Moving a reference transfers the
borrow to the destination. A returned reference can keep the borrow live
after a call. A destructor can use a stored reference during cleanup.

The same name can also stay in scope while its dependency changes. Here `r` has type `&i64` throughout.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let @a = 12;
    let @b = 7;
    let @r = &a;
    @(fmt::println) { *r };
    r = &b;
    a += 1;
    @(fmt::println) { a + *r };
}
```

```output
12
20
```

The first output reads through `r` for the last time before reassignment. The assignment `r = &b;` gives `r` a new target. We can write to `a` and still read 7 through `r`. Changing the increment to `b += 1;` conflicts with the new borrow. The `@` on `r` allows replacing the reference, while both references permit only reads of their targets.

## 2.7 Reborrowing an Exclusive Reference

The function `twice` must call `add_one` twice on the same integer. If the first call transferred ownership of the exclusive reference, the second call could not use it. The solution is to create a shorter-lived reference from the existing exclusive reference for `add_one` to use during the call. This is called **reborrowing**.

```some-lang
import /fmt as fmt;

fn add_one(p: &mut i64) -> void { *p += 1; }

fn twice(p: &mut i64) -> void {
    add_one(p);
    add_one(p);
}

fn main() -> void {
    let @n = 4;
    let r = &n;
    let before = *r;
    drop r;
    let p = &mut n;
    twice(&mut *p);
    *p += 1;
    add_one(move p);
    @(fmt::println) { n - before };
}
```

```output
4
```

Multiple `&n` references may coexist, but they only permit reads. `&mut n` is exclusive; during its lifetime, access goes through `p`, and reading or writing `n` directly conflicts. `let p` itself does not change, and `*p` remains writable. Write access cannot be obtained through a shared `&&mut T`.

`twice` increases the integer from 4 to 6, `*p += 1` increases it to 7, and the final `add_one` increases it to 8. The program therefore prints a difference of 4.

Note how arguments are passed in `twice` and `main`. In `twice`, `p` is an exclusive-reference parameter; passing it directly to another parameter of the same kind reborrows it automatically. In `main`, `p` is a local variable, so if it is still needed after the call, `&mut *p` must be written explicitly. Here `*p` denotes the original integer, and `&mut` creates a new exclusive reference from that location. Use `&*p` when only reading is needed.

The original reference can be used again only after the reborrow ends. The final call is written `add_one(move p)` because `p` is no longer needed afterward.

## 2.8 Following Borrows Through a Call

Suppose a calibration routine receives a real reading and a short-lived trial reading. It returns one of the two references. Can we update the selected reading after the trial goes out of scope?

```some-lang
import /fmt as fmt;

fn choose(pair: (&mut i64, &mut i64)) -> &mut i64 {
    let (left, right) = move pair;
    drop right;
    move left
}

fn main() -> void {
    let @reading = 12;
    let kept = {
        let @trial = 7;
        choose((&mut reading, &mut trial))
    };
    *kept += 1;
    drop kept;
    @(fmt::println) { reading };
}
```

```output
13
```

Both tuple members and the result have type `&mut i64`. The compiler infers a **flow summary** from the body of `choose` and applies it to the actual arguments at the call. We can follow the same steps by hand.

| Step | Where the exclusive references go |
| --- | --- |
| Construct the tuple | The first member borrows `reading`. The second borrows `trial` |
| `let (left, right) = move pair;` | Each binding receives the dependency of its own member |
| `drop right;` | The borrow of `trial` ends |
| `move left` | The result, and then `kept`, borrows only `reading` |

The inner block can destroy `trial` safely. Moving the tuple through the function preserved the two distinct sources.

For comparison, in Rust one could write `fn choose<'a, 'b>(pair: (&'a mut i64, &'b mut i64)) -> &'a mut i64`. With two input lifetimes, Rust's [lifetime elision rules](https://doc.rust-lang.org/reference/lifetime-elision.html) cannot pick one for this result. In some-lang the body supplies that information, so a change inside `choose` can affect the caller even when all the written types stay the same.

Now keep the signature and caller exactly the same, but choose the larger reading. This example is expected to fail checking.

```some-lang error=C002
import /fmt as fmt;

fn choose(pair: (&mut i64, &mut i64)) -> &mut i64 {
    let (left, right) = move pair;
    if (*left >= *right) { move left } else { move right }
}

fn main() -> void {
    let @reading = 12;
    let kept = {
        let @trial = 7;
        choose((&mut reading, &mut trial))
    };
    *kept += 1;
    drop kept;
    @(fmt::println) { reading };
}
```

The second branch can return the reference to `trial`. At the end of the block the checker must allow for either source, so it reports C002 even though 12 wins this particular comparison. If we only need the number, change the block's final expression to `*choose((&mut reading, &mut trial))`. Now `kept` holds an independent `i64`. Replace the last three statements in `main` with `@(fmt::println) { kept };` to display 12.

The same analysis follows references stored in updated arguments and closure captures, even when the function returns `void`. It also tracks the state associated with each return variant. [Chapter 4](04-results.md) uses `vacant` to make a caller handle a missing value on `Err`. [Chapter 5](05-iteration.md) follows borrows through `yield` and the next call to `next`.

## 2.9 Replacing the Value an Exclusive Reference Points To

[`mem::replace`](../../../std/mem/README.md#replace) writes a new value into an initialized location and returns the previous value. The caller supplies the replacement before the operation moves the old value. Neither value runs its destructor during the transfer.

```some-lang
import /fmt as fmt;
import /mem as mem;

fn main() -> void {
    let @p = boxed([1, 2]);
    let old = mem::replace(&mut *p, [9]);
    let now = unbox(move p);
    @(fmt::println) { old[1] + now[0] };
}
```

```output
11
```

The box keeps its allocation. The call returns the array `[1, 2]` and stores `[9]` in the box. The final sum uses the second element of the old array and the first element of the new array.

An ordinary `&mut T` allows a function to move the pointed-to value out temporarily. Every normal return, including `Err`, must leave a complete value there. The caller can rely on initialization even though the contents have changed. If `T` itself holds references, the old dependencies travel with the result and the incoming ones go into `*slot`.

The checker distinguishes known struct fields, tuple positions, and array elements. When an index is unknown it must account for every possible target. Writing to a vacant location completes initialization, while overwriting an existing value cleans up the old contents. An assignment evaluates the left-hand location first. The right-hand side must preserve that location.

## 2.10 Scopes and Destructors

Python context managers and C++ RAII objects can both guarantee that cleanup runs when leaving a scope. some-lang destructors are also suitable for this kind of task. The following example uses a counter to record how many times a `Visit` object is destroyed, comparing early return with explicit release.

```some-lang
import /fmt as fmt;

struct Visit { count: &mut i64; }

drop(v: &mut Visit) {
    *(*v).count += 1;
}

fn visit(count: &mut i64, short: bool) -> void {
    let guard = Visit { count: move count };
    if (short) { return; }
    let owner = move guard;
    drop owner;
}

fn main() -> void {
    let @n = 0;
    visit(&mut n, true);
    visit(&mut n, false);
    @(fmt::println) { n };
}
```

```output
2
```

`Visit` is a struct with a single field. The field `count` stores an exclusive reference to the caller's counter. In the destructor, `(*v).count` extracts this field, and the outermost `*` then accesses the integer the reference points to. Chapter 4 covers structs further.

Early return and explicit `drop` each run cleanup once, while the move itself does not. A top-level `drop` is declared in the same module as the struct or enum, at most one per type, with a single `&mut` parameter and no return type. A generic destructor can be written as `drop<T>(v: &mut Guard<T>) { ... }` to cover all instantiations.

A complete object first runs its destructor body in place and then cleans up its fields. A partially initialized object cleans up only the members that are ready.

For a type with a destructor, a plain move or explicit drop of a field would leave an incomplete object. Use `mem::replace(&mut object.field, move next)` to retrieve the field. For an option, [`mem::take`](../../../std/mem/README.md#take) leaves `Option::None` in the field. The checker rejects moving or replacing the active destructor receiver itself.

To report release errors, provide a separate explicit close function returning a `Result`. `abort()` terminates immediately without running destructors.

## 2.11 Exercise: Choose Parameter Types for Image-Processing Functions

An image-editing program needs three functions: one computes the average brightness of a range of pixels, one inverts pixel values, and one hands the image to a background save operation. After the third function returns, the caller no longer uses the original image. Assume each pixel is represented by a `u8`, and choose appropriate parameter types for the three functions.

**Approach** The first two functions only need to access a contiguous range of pixels, so they use `&[u8]` and `&mut [u8]`, respectively. The background save must retain the image after the call returns, so the third function takes `Array<u8>`, leaving the caller to decide whether to move the original image or clone it first. If the second function must also append a checksum, it needs `&mut Array<u8>` so that it can change the array length.

[Previous chapter](01-start.md) · [Optional chapter · Which Conditions Can the Checker Use?](02a-conditions.md) · [Next chapter · Arrays, Slices, and Text](03-collections.md) · [Contents](../SKILL.md)
