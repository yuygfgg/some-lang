# 05 Closures, Generators, and Iterators

For the input `[12, -2, 7, 0, 9]` from Chapter 1, if only the average of the first two valid readings is needed, the result 9.5 is already available when the program reads 7. Later readings cannot affect that result; even if there were another hundred thousand records, there would be no need to read them.

In Python, a generator can supply valid readings one at a time.

```python
def valid(xs):
    for x in xs:
        if x >= 0:
            yield x

g = valid([12, -2, 7, 0, 9])
print(next(g), next(g))
```

The function `valid` is responsible for filtering, while the caller decides how many items to read and how to process them. Once these two responsibilities are separated, computing the sum of the first three valid readings requires changing only the caller.

## 5.1 Generator Execution Order

In the corresponding some-lang program, the generator prints once for every number it reads. These outputs show when the generator starts executing and how many items each call to `next` actually consumes.

```some-lang
import /fmt as fmt;

gen valid(xs: &[i64]) -> i64 {
    for (x in xs) {
        @(fmt::println) { "read {}", *x };
        if (*x >= 0) { yield *x; }
    }
}

fn main() -> void {
    let data = [12, -2, 7, 0, 9];
    let @g = valid(&data[..]);
    @(fmt::println) { "ready" };
    match (g.next()) {
        Option::Some(a) => {
            match (g.next()) {
                Option::Some(b) => { @(fmt::println) { a + b }; },
                Option::None => { @(fmt::println) { "only one" }; },
            }
        },
        Option::None => { @(fmt::println) { "empty" }; },
    }
}
```

```output
ready
read 12
read -2
read 7
19
```

`gen` declares a generator. When `valid(&data[..])` is called, the program creates storage for the execution state, called a **generator frame**. The generator body has not started executing at this point, so the first output line is `ready`. Each call to `next` updates the state in the frame, so `g` must be declared as a mutable variable.

On the first call to `g.next()`, the generator starts iterating over the array. Reading 12 satisfies the condition, and `yield *x;` suspends the generator, causing `g.next()` to return `Option::Some(12)`. The outer `match` binds 12 to `a`.

Unlike an ordinary function, which ends after executing `return`, a generator retains the loop's current position while suspended. On the next call to `next`, execution resumes after the `yield`.

The generator and its caller run in the same task. `yield` hands control back to the caller of `next`. If `@(fmt::println)` inside the generator has to wait for output, the runtime can [park the whole task](09-tasks.md#suspending-and-resuming-tasks) before `next` returns.

The second call first reads -2. This value does not pass the filter, so the loop continues until it reads 7 and suspends again. The main program outputs the sum of the two items, 19, and never calls `next` again. The debug output confirms that the final two items, 0 and 9, are never visited. Chapter 7 changes the input to a pipe and uses this sum to compute an average.

If the input is changed to `[-2, 7]`, the first call returns `Option::Some(7)`, and the second call reaches the end of the loop and returns `Option::None`. The `-> i64` in the generator declaration specifies the type of each element. The return type of `next` must also represent the end of the sequence, so it is `Option<i64>`.

## 5.2 Passing a Filter Predicate with a Closure

Suppose one device accepts all non-negative numbers, while another accepts only numbers between 0 and a specified upper limit. The two generators iterate in the same way and differ only in the predicate. The predicate can be written as a function and passed to the generator. Python's `lambda x: 0 <= x <= limit` can be written in some-lang as `|x| 0 <= x && x <= limit`.

In this expression, `x` is the parameter and `limit` comes from outside the function body. A function together with the external environment it captures is called a **closure**. The following examples illustrate when captures occur and how a closure retains state across calls.

```some-lang
import /fmt as fmt;

fn apply_twice(@f: fn(i64) -> i64, n: i64) -> i64 {
    let first = f(n);
    f(first)
}

fn main() -> void {
    let @bias = 2;
    let adjust = |n: i64| n + bias;
    bias = 100;
    let adjusted = apply_twice(move adjust, 10);
    let @next_id = || with (id = 0) { id += 1; id };
    @(fmt::println) { "{} {} {}", adjusted, next_id(), next_id() };
}
```

```output
14 1 2
```

When `adjust` is created, the closure copies the current value of `bias`, namely 2. Changing the external variable to 100 afterward does not change the value stored in the closure. Python closures often read external variables at call time, so similar code may produce a different result.

The parameter `f` of `apply_twice` accepts an integer and returns an integer, so the return value of the first call can be passed directly as the argument to the second call. After `adjust` is passed in, 10 first becomes 12 and then 14. The offset is stored in the closure, so `apply_twice` needs no additional parameter.

The second closure initializes internal state with `with (id = 0)`. Initialization runs only once, when the closure is created, and two consecutive calls produce 1 and 2. The formatter evaluates its arguments from left to right. If you move the initialization into the closure body, both calls start from 0 and the output becomes `14 1 1`.

### Capture Modes and Data Lifetimes

How a closure captures a variable depends on how the variable will be used later. If only the integer value at closure creation must be preserved, copying it is sufficient. If an external counter must be updated, the closure can take an exclusive borrow of that counter. If the closure must use a local array after the function that created it returns, ownership of the array can be moved into the closure.

- `fn(A, B) -> R` can describe a function or a closure. When the compiler can infer parameter types from context, `|x| x + 1` is sufficient. Otherwise, annotate parameter types explicitly, as in `|x: i64| ...`. A closure with no parameters uses `||`. When calling a closure that modifies internal state, the binding or parameter holding the closure should be marked `@`.
- In `with (data = move a, count = &mut hits, factor = 2)`, the expressions are evaluated once from left to right when the closure is created, and the corresponding names are visible in the closure body. Free variables not listed explicitly are captured by value in order of first use. For non-`Copy` values, the move or borrow mode must be specified explicitly. some-lang does not support Rust's `move ||` syntax.
- An external counter can be updated with `*count += 1;`. A closure that captures only this reference can release it after its last call. Until then the caller cannot access `hits` directly. Similarly, a closure can borrow its owned array repeatedly, but if one call executes `move data` and moves the array out, the next call may trigger C011. The function signature alone cannot determine whether a closure can be called repeatedly.

## 5.3 Continuing Iteration After Interrupting a Loop

The opening example calls `next` explicitly twice. To iterate over all remaining elements, use `for (x in &mut g)`. The loop calls `next` repeatedly until it returns `None`. If `break` exits early, the loop only returns the borrow of `g` when it ends, and the generator itself retains its current progress.

```some-lang
import /fmt as fmt;
import /unwrap;

gen offsets(start: i64, count: i64) -> i64 {
    for (i in 0..count) { yield start + i; }
}

fn main() -> void {
    let @g: Frame<offsets> = offsets(5, 3);
    for (x in &mut g) {
        @(fmt::println) { x };
        break;
    }
    @(fmt::println) { g.next().unwrap() };
    for (x in &mut g) { @(fmt::println) { x }; }
    match (next(&mut g)) {
        Option::None => { @(fmt::println) { "done" }; },
        Option::Some(_) => abort(),
    }
}
```

```output
5
6
7
done
```

The 5, 6, and 7 in the output come from three places. The first loop exits after obtaining 5, and the separate call to `g.next()` then obtains 6. The second loop obtains 7, and the next request finds that the sequence has ended. All three code locations use the same generator frame, so iteration progress is continuous.

`&mut g` requires `g` to be a place that can be borrowed. The generator frame must therefore be stored first with `let @g = offsets(5, 3);`, and then an exclusive reference is taken to the variable. Writing `&mut offsets(5, 3)` directly is rejected because the operand is not a borrowable place.

After a generator ends normally or executes `return;`, every subsequent call to `next` returns `Option::None`. The generator frame's type is determined by the declaration and its type parameters; in the example the type is `Frame<offsets>`, and the frame type of a generic generator can be written `Frame<once<i64>>`.

If every item may produce a parse error, the generator's return type can be `Result<i64, ParseError>` and the body can produce an item with `yield parse_i64(text);`. The caller then decides whether to skip errors or end iteration. A generator body cannot use `?` directly.

## 5.4 Composing Iteration Operations

Count down from 8, take the first two odd numbers, and compute the sum of their squares. Expanded in evaluation order, the computation consists of the following steps.

```text
count down       8   7   6   5   4   3   2   1
keep odd             7       5       3       1
take two             7       5
square each         49      25
accumulate           0 + 49 + 25 = 74
```

If every step produced a complete array, the filtering operation would process all eight items. In fact, after the second odd number 5 is found, the remaining four items cannot affect the result. To avoid that work, each step can run only when the next step requests an element.

In some-lang, a type that provides a `next` operation can implement the `Iterator` interface. Generators provide `next` automatically. An existing struct can also store iteration state and implement the operation itself. The `Down` below records only the starting point of the next countdown value. `impl next<i64>` specifies that the element type is an integer, and the return value still uses `Some` and `None` to represent the current result.

The generator `keep` separates iteration from the predicate. The bound `I: Iterator<i64>` means that `source` can be any iterator that produces integers one at a time. The parameter `test` is a closure that decides whether to keep the current item on each call. Chapter 6 explains this kind of bound in detail.

```some-lang
import /fmt as fmt;
import /iter;

struct Down { left: i64; }

impl next<i64>(it: &mut Down) {
    let n = (*it).left;
    if (n <= 0) { return Option::None; }
    (*it).left -= 1;
    Option::Some(n)
}

gen keep<I: Iterator<i64>>(@source: I, @test: fn(i64) -> bool) -> i64 {
    for (n in &mut source) {
        if (test(n)) { yield n; }
    }
}

fn main() -> void {
    let source = Down { left: 8 };
    let odds = keep(move source, |x| x % 2 == 1);
    let limit: usize = 2;
    let sum = (move odds).take(limit).map(|x| x * x).fold(0, |s, x| s + x);
    @(fmt::println) { sum };
}
```

```output
74
```

Actual execution begins when `fold` requests the first item. To compute a square, `map` requests an input from `take`. `take` has not yet obtained enough items, so it calls `keep`. `keep` checks 8 and 7 and produces the first odd number, 7. The second request obtains 5. On the third request, `take` returns `None` directly, and the source iterator is not advanced further. The final result is 49 + 25, or 74.

The position of `take` determines what is counted. Filtering first and then taking two items yields the first two odd numbers, 7 and 5. Taking two items first and then filtering tests only 8 and 7, leaving only 7, so the sum of squares becomes 49.

`fold` combines the initial value and accumulation rule from Chapter 1 into one call. On the first closure call, `s` is the initial value 0 and `x` is 49; the return value 49 becomes `s` for the next round. The second round produces 74. If the sequence is empty, the closure never runs and the result is the initial value.

| Desired behavior | Form |
| --- | --- |
| Hold existing state and define a single advance | Write `impl next<ItemType>(it: &mut MyType) { ... }` for your own type |
| Let control flow itself remember state | Write `gen` and use `yield`; for existing non-Copy items use `yield move item;` |
| Borrow only a cursor and continue after stopping | `for (v in &mut cursor)` or `cursor.next()` |
| Take over a cursor for lazy transformations | After `import /iter;`, use `(move cursor).map(f)`, `.take(n)`. `map(move cursor, f)` also works |
| Reduce to one value | `.fold(initial, \|acc, item\| ...)`. A named non-Copy accumulator or callback must transfer ownership |

To read the chain, expand the [receiver selectors](01-start.md#19-receiver-selectors-on-ordinary-functions). The prelude declares the interface operation `next` with `= .next`. This chain uses the `/iter` generators `take` and `map`, then calls `fold`. Each operation declares a selector with the same name.

| Dot call | Ordinary call | What happens to the cursor |
| --- | --- | --- |
| `g.next()` | `next(&mut g)` | Borrows the frame to advance it |
| `(move odds).take(limit)` | `take(move odds, limit)` | Moves the existing frame into a new one |
| `take(move odds, limit).map(f)` | `map(take(move odds, limit), f)` | Passes a fresh frame directly into `map` |

`map`, `take` and `fold` take the source by value. The callback type for `map` is `fn(Item) -> U`. The count for `take` is `usize`. If the initial value of `fold` has type `A`, the callback must have the form `fn(A, Item) -> A`.

Arrays and ranges work directly in `for`. To use the adapters on a slice,
call [`items`](../../../std/iter/README.md#items). Each item borrows one
element. [`filter`](../../../std/iter/README.md#filter) lends each item to
the predicate. For a slice of `i64`, the predicate receives `&&i64`.

```some-lang
import /fmt as fmt;
import /iter;

fn main() -> void {
    let readings = [8, 7, 6, 5, 4];
    let odds = items(&readings[..]).filter(|x| **x % 2 == 1).take(2).collect();
    @(fmt::println) { *odds[0] + *odds[1] };
}
```

```output
12
```

[`collect`](../../../std/iter/README.md#collect) owns the resulting array.
The two references inside it still borrow `readings`. Use `.map(|x| *x)`
before `.collect()` to store independent integers. For two independent
iterators, [`zip`](../../../std/iter/README.md#zip) consumes both cursors.
Section 5.7 shows how to keep access to two lending cursors after a loop.

## 5.5 Lending Storage From a Generator

The earlier generators produce integers by value. Even if the caller saves the last integer it obtained, the generator can continue executing. The situation differs when a generator repeatedly uses the same buffer to read a file. Reading the second line overwrites the contents of the first, invalidating references to the first line.

The generator can **lend** its buffer to the caller for one step. Here a single integer stands in for the buffer. Try keeping the first result while requesting the second. This example is expected to fail checking.

```some-lang error=C012
gen scratch() -> &mut i64 {
    let @n = 0;
    let saved = &mut n;
    yield &mut *saved;
    *saved += 1;
    yield &mut *saved;
}

fn main() -> void {
    let @g = scratch();
    let item = g.next();
    let again = g.next();
    drop item;
}
```

`item` holds an `Option<&mut i64>`. Its `Some` payload gives the caller exclusive access to `n`. Resuming the frame would execute `*saved += 1` while the caller still holds that access. C012 points to the second `next`. Even an unopened `Option` can keep the borrow live.

Move `drop item;` before the second call and it succeeds. Removing the drop also lets the compiler end the unused borrow. Now try replacing the second call with `let h = move g;` after that drop. This fails with C008. **Resuming and moving require different things.**

```text
item (held by the caller)  →  reborrow through saved
saved (inside the frame)   →  n inside the same frame
```

Dropping `item` ends the first borrow. The generator can use `saved` again. The second borrow is still live across the suspension, so relocating the frame would invalidate `saved`. This is a **self-borrow**.

To transfer ownership during that suspension, put the frame in a `Box` **before** the first resume. At the first suspension the caller writes 41. After the transfer the generator adds one.

```some-lang
import /fmt as fmt;
import /unwrap;

gen scratch() -> &mut i64 {
    let @n = 0;
    let saved = &mut n;
    yield &mut *saved;
    *saved += 1;
    yield &mut *saved;
}

fn main() -> void {
    let @p = boxed(scratch());
    {
        let x = next(&mut *p).unwrap();
        *x = 41;
    }
    let @q = move p;
    for (x in &mut *q) { @(fmt::println) { *x }; }
}
```

```output
42
```

`x` leaves scope at the end of the inner block. Moving `p` to `q` transfers the handle and leaves the frame at its original address, just as moving an [array handle](03-collections.md#moving-an-array-while-an-element-is-borrowed) leaves its buffer in place. At this suspension `unbox(move p)` would move the frame itself and is rejected. Boxing an already self-borrowing inline frame would also require moving it.

## 5.6 When Can a Generator Frame Move?

Consider a generator that yields only integers. Each result is an independent copy, so the caller never borrows the frame through an item. Can we move the frame between any two calls to `next`?

```some-lang
import /fmt as fmt;

gen phases() -> i64 {
    let @n = 40;
    yield n;
    let saved = &mut n;
    *saved += 1;
    yield *saved;
    drop saved;
}

fn show(item: Option<i64>) -> void {
    match (item) {
        Option::Some(n) => { @(fmt::println) { n }; },
        Option::None => { @(fmt::println) { "done" }; },
    }
}

fn main() -> void {
    let @g = phases();
    show(g.next());
    let @h = move g;
    show(h.next());
    show(h.next());
    let finished = move h;
}
```

```output
40
41
done
```

The frame has type `Frame<phases>` throughout. The checker follows the current suspension point and the references stored there.

| State of this frame | What the frame retains | Can we move it? |
| --- | --- | --- |
| Fresh | The body has yet to run | Yes |
| After yielding 40 | `n` exists and `saved` has yet to be created | Yes, as in `move g` |
| After yielding 41 | `drop saved;` still needs the reference into the frame | No, even though `show` received an integer copy |
| After returning `None` | Cleanup ended the borrow by `saved` | Yes, as in `move h` |

Delete the **last** `show(h.next());` and check again. Now `move h` reports C008, with the related location at `&mut n`. Putting the call back lets the frame finish. If several paths reach a move, the checker must allow for every remaining dependency on those paths. A branch that might skip the last resume can therefore matter.

### Comparison with Rust's `Pin`

Rust's [`Pin<Ptr>`](https://doc.rust-lang.org/std/pin/index.html) lets an API promise address stability for a pinned pointee that is `!Unpin`. The pointer can move. The promise for the pointee lasts until destruction, even if a computation has finished.

In some-lang there is no `Pin` wrapper to add to `Frame<phases>`. For each move the checker asks which addresses the move would change and whether any surviving reference still needs them. The very same frame can move after the first yield, must stay in place after the second, and can move again after cleanup. A frame borrowing only external data can often move between yields once the caller releases the item. The external data must still stay alive.

## 5.7 Zipping Two Lending Generators

Calibrate four readings using a generator that lends out the same bias twice. After each pair, increment the bias through the reference so the next reading uses the updated value. What happens to the two readings left over when the bias generator finishes?

Here `zip` is an ordinary `gen` defined in the program. It borrows two cursors and takes a function for advancing each one. Its [selector](01-start.md#19-receiver-selectors-on-ordinary-functions) makes `left.zip(&mut right, f, g)` equivalent to `zip(&mut left, &mut right, f, g)`. Only the left argument gets an automatic borrow.

```some-lang
import /fmt as fmt;
import /unwrap;

gen cells(xs: &mut [i64]) -> &mut i64 {
    for (i in 0..len(&*xs)) { yield &mut xs[i]; }
}

gen biases() -> &mut i64 {
    let @bias = 1;
    yield &mut bias;
    yield &mut bias;
}

gen zip<T, U, A, B>(
    left: &mut A, right: &mut B,
    @step_left: fn(&mut A) -> Option<&mut T>,
    @step_right: fn(&mut B) -> Option<&mut U>,
) -> (&mut T, &mut U) = .zip {
    while (true) {
        match ((step_left(&mut *left), step_right(&mut *right))) {
            (Option::Some(x), Option::Some(y)) => { yield (move x, move y); },
            _ => { break; },
        }
    }
}

fn main() -> void {
    let @data = [10, 20, 30, 40];
    let @left = cells(&mut data[..]);
    let @right = biases();
    let @paired = left.zip(
        &mut right,
        |g| next(move g),
        |g| next(move g),
    );
    for ((x, y) in &mut paired) {
        *x += *y;
        *y += 1;
    }
    drop paired;

    let @tail = move left;
    *tail.next().unwrap() = 0;
    drop right;
    drop tail;
    for (x in &data[..]) { @(fmt::println) { *x }; }
}
```

```output
11
22
30
0
```

The two closures look identical. The first receives a reference to `A`, here `Frame<cells>`, and the second receives a reference to `B`, here `Frame<biases>`. Each passes its reference to `next`. Both yield references to integers, so `T` and `U` are both `i64`. The `@` on the step parameters lets `zip` call stateful closures.

Follow the first pair through the three suspended frames.

1. `step_left(&mut *left)` reborrows the left cursor. The closure's `move g` passes this short reborrow on to `next`, leaving `left` available for later iterations. The first result holds exclusive access to `data[0]` while `step_right` runs. The second reference points into the separate `biases` frame, so the two can coexist.
2. `yield (move x, move y)` transfers both references to the caller. The pair still depends on the frames that lent out the values. Writing through `x` changes the array, and writing through `y` changes the bias that the next step will lend again.
3. Each loop iteration releases the pair before resuming `paired`. To see why, replace the loop with `let pair = paired.next(); let again = paired.next(); drop pair;`. The second call reports C012 while the first pair is still live.

Both tuple operands run from left to right **before** `match` picks an arm. That order explains the last two lines of output.

| Attempt | Left yields | Right yields | Effect |
| --- | --- | --- | --- |
| 1 | 10 | 1 | Write 11 and advance the bias to 2 |
| 2 | 20 | 2 | Write 22 and advance the bias to 3 |
| 3 | 30 | `None` | The wildcard arm releases the unmatched reference. The left cursor has already advanced |

Completing `zip` tells us that a pair was unavailable. The left generator is still suspended. After `drop paired;`, we can move `left` into `tail` because the cells it borrows live in `data` outside its frame. Its next item is 40, which we set to 0. Dropping the child frames releases their remaining borrows before we print the array. To process **all** unmatched readings, count successful pairs and revisit the original array from that index after cleanup.

Rust's standard [`Iterator`](https://doc.rust-lang.org/std/iter/trait.Iterator.html) has one `Item` type per implementation. It can yield references into an external slice, but that signature cannot tie the item's lifetime to the individual borrow of `self` in `next`. Here `biases` lends the same internal cell repeatedly. In some-lang the checker follows that dependency from `next` through a callback, a tuple, a `yield`, and the caller's `Option`. [Chapter 8](08-matrix.md#pairing-cells-across-the-two-views) uses the same reasoning for two views into one matrix.

## 5.8 Exercises

**Unequal inputs** In `zip`, replace the array with `[10, 20, 30]`. Predict the result of `tail.next()` before running the program. How can you make the code handle an exhausted tail?

**Approach** The third attempt still consumes 30, so `tail.next()` returns `None`. The call to `unwrap()` would abort. Replace the assignment with `match (tail.next()) { Option::Some(x) => { *x = 0; }, Option::None => {}, }` to keep 11, 22 and 30.

**Prefix sums** Implement a generator that produces prefix sums one at a time. For input `[2, 1, 4]`, it should produce 2, 3, and 7 in order. With `take(2)`, it should produce only 2 and 3. For an empty input array, the generator should produce no elements. If only the final total is needed, compare the state that must be retained when using the generator versus using `fold` directly.

**Approach** Declare `let @sum = 0;` before the loop, update `sum` first on each iteration, and then execute `yield sum;`. If `sum` were initialized inside the loop body, the accumulated result from previous items could not be preserved. Print the current input before updating to observe how many items the caller actually requests.

[Previous chapter](04-results.md) · [Next chapter · Generics and Interfaces](06-interfaces.md) · [Contents](../SKILL.md)
