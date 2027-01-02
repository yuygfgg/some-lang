# Syntax and Common Interfaces Quick Reference

This page summarizes commonly used syntax, types, and interfaces. Derivations of each rule and complete examples appear in the corresponding chapters of the [tutorial contents](../SKILL.md).

## Example: Filtering and Reduction

In a set of sensor readings, negative numbers indicate failed measurements. Take the first two valid readings, add 1 to each, and sum them. In Python, this can combine a generator expression, `islice`, and `sum`. In some-lang, a generator performs filtering, `take` limits the count, and `map` and `fold` perform the transformation and summation.

```some-lang
import /fmt as fmt;
import /iter;

gen valid(xs: &[i64]) -> i64 {
    for (x in xs) {
        if (*x >= 0) { yield *x; }
    }
}

fn main() -> void {
    let readings = [12, -2, 7, 0, 9];
    let bias = 1;
    let total = valid(&readings[..])
        .take(2)
        .map(|x| x + bias)
        .fold(0, |sum, x| sum + x);
    @(fmt::println) { total };
}
```

```output
21
```

`valid` borrows the array and produces valid readings one at a time. `take(2)` counts the values the generator has produced, so it obtains 12 and 7. `fold` drives the whole computation and stops after obtaining two values, producing 13 + 8 = 21. If all elements only need to be modified in place, change the binding to `let @readings` and use `for (x in &mut readings[..]) { *x += 1; }`.

## Receiver Selectors and Borrow Flow

| Syntax | How to read it |
| --- | --- |
| [`fn contribution(x: i64) -> i64 = .amount { ... }`](01-start.md#19-receiver-selectors-on-ordinary-functions) | `x.amount()` calls `contribution(x)`. The first parameter is the default receiver. Ordinary functions, generators, and interface operations can all declare selectors |
| [`fn increase(by: i64, n: &mut i64) -> void = n.raise { ... }`](02-ownership.md#23-how-borrowing-restricts-access) | `n.raise(2)` calls `increase(2, &mut n)`. Fill the named slot with the receiver and evaluate in parameter order. Only the receiver can get an automatic borrow |
| [`item.g::read()`](13-projects.md#131-modules-and-visibility) | With `import ./gauge as g;`, the qualifier selects the exported operation. An unqualified callable field takes precedence over a selector |
| [`let @r = &a;`, then `r = &b;`](02-ownership.md#26-what-keeps-a-borrow-live) | `@` permits reassignment. The reference now borrows `b`. A local reference can release its borrow at the last use. An explicit `drop` counts as a use. Other copies can retain the borrow |
| [`let kept = choose((&mut a, &mut b));`](02-ownership.md#28-following-borrows-through-a-call) | Follow the checked body to see which input survives in the result or in updated storage. After a branch the caller must account for every possible source |
| [`let @paired = left.zip(&mut right, f, g);`](05-iteration.md#57-zipping-two-lending-generators) | Chapter 5 defines this generator locally. The callbacks advance the two cursors. Release each yielded pair before advancing again, then release `paired` before reusing its children |
| [`let h = move g;`](05-iteration.md#56-when-can-a-generator-frame-move) | Check the current suspension point. A reference stored inside the frame may still need its address after a yielded item is dropped. Moving a `Box` handle leaves the frame in place |

## Common Forms

- **[Conditions in ownership checks](02a-conditions.md)** A read needs a value on every path to the read. A test of `i != j` applies to the values at that test. Copy an index before an exclusive borrow if you need its old value. Bind a helper's result once to test both `ok` and `!ok`.
- **[Local assumptions](03a-selections.md)** In an `unsafe` block, `assume_disjoint(x, &mut a[j])` claims separation from `x`. `assume_initialized(move a[j])` claims that the selected element still holds a value. `assume_target(a, &mut s[j])` identifies the array that backs `s`. Establish the fact on every path before you use the operation.

- **[Strided views](../../../std/slice/README.md)** With `import /slice;`, use `data[..].strided(channel, width)` to read one interleaved channel. Use `strided_mut(&mut data[..], channel, width)` to write one channel. For independent write access, call `split_lanes_mut(&mut data[..], width)` once and take one view per `.take_lane()` call. Each view starts a fresh cursor with `.items()` or `.items_mut()`.
- **[Proof declarations](15-proofs.md#152-proof-declarations)** Name an assertion with `#ok assert condition;`. Use `prove f { reach #ok; holds #ok; }` to start at `f` or `prove { holds f#ok; }` to start at the executable. Use `import law` to load [Lean predicates](15-proofs.md#law-bindings-and-composition), `law` to combine them, and `given` for an independent block's premises.
- **[Proof inputs](15-proofs.md#input-storage-and-aliasing)** Each reference in an independent input gets separate storage. Construct shared views inside a wrapper or prove the calling program. Write [`requires(condition)`](../../../docs/syntax.md#function-preconditions) before the body to restrict initial inputs. A false assertion or precondition aborts at runtime.
- **[Comparison laws](../../../std/algorithm/README.md#comparison-laws)** Use `import /algorithm/laws as rules;` and `given rules::StrictWeakOrder(T, less);` for a conditional comparator proof.
- **[Proof commands](../../../docs/cli.md#proof-templates)** For standalone files the compiler checks proof obligations in all loaded modules. Local assumptions do not require proof files. Set `check = true` in `[proof.entries.NAME]` for a [project entry](../../../docs/cli.md#select-proofs-for-an-entry). Run `some-lang proof add main.lang` to generate missing theorems and FFI shadows. Proofs load `device.ffi.lean` beside `device.lang`. Run `some-lang proof list main.lang` to inspect trusted specifications. Run `some-lang check main.lang` to verify the proofs.
- **Data types** Use `struct` for fixed fields, `enum` for mutually exclusive states, `Option<T>` for values that may be absent, and `Result<T, E>` when the reason for failure must be explained. Pattern matching must cover every branch, as in `match (value) { Option::Some(x) => x, Option::None => 0, }`. Ordinary `?` propagates only a `Result` with exactly the same error type. The result of a business function can be matched in `main`.
- **Using results** Expression statements must produce `void` or diverge. Write `let _ = f();` to discard a value explicitly. Use `let _ = f()?;` to propagate an error and discard only the success value. After `import /unwrap;`, use `.unwrap()` to abort on failure, `.unwrap_or(default)` for an eager fallback or `.unwrap_or_else(callback)` for a lazy fallback.
- **[Operators](07-operators.md)** Use `L: add<R, O = _>` to name the result of `left + right`. Comparisons borrow both operands. Use `T: PartialOrd` to compare values of the same type, including floats. A named infix call such as ``a `dot` b`` calls `dot(a, b)`. Only Boolean `&&` and `||` short-circuit.
- **[Collections](../../../std/collections/README.md)** With `import /collections;`, use `map::<K, V>()` for lookup by key, `set::<T>()` for membership, `deque::<T>()` for queues and `heap::<T>(before)` for priority order. Both `/collections` and `/iter` export `map`. Use `import /iter as it;` to avoid a name conflict.
- **[Shared state](10a-sharing.md)** Lend `&T` for concurrent reads. With `import /sync;`, use `let m = mutex(0);` and `let @g = m.lock();` to wait for access. Scope exit releases the guard. To [try once](10-tasks.md#trying-one-operation-without-waiting), use `let h = shared(0);` and `h.try_with_mut(|n| { *n += 1; })` or `h.try_with(|n| *n)`. Both return `None` when busy and publish automatically on success.
- **Sequence parameters** Use `xs: &[T]` for read-only access, calling it as `f(&a[..])`. Use `&mut [T]` to modify elements and `&mut Array<T>` to change the length. Return a new array with `Array<T>`. Call `clone(&a)` when an independent copy is needed.
- **Ownership transfer** Pass fresh values directly. For an existing noncopyable value, use `f(move a)`, `Result::Ok(move a)`, `match (move r)`, or `(move r)?`. Moving a reference transfers its dependency. To retain a local `p: &mut T` across a call, [reborrow](02-ownership.md#27-reborrowing-an-exclusive-reference) with `f(&mut *p)`. Access a field through a reference as `(*r).field` and a slice element as `xs[i]`.
- **Iteration and closures** In `for (x in &a[..])`, `x` has type `&T`. Iterating over `&mut a[..]` yields `&mut T`, iterating over `move a` yields `T`, and iterating over `0..len(&a[..])` yields indices. For on-demand computation, combine `gen` with `/iter`; an existing cursor can be used with `for (x in &mut cursor)`. A closure that stores internal state can be written `let @f = || with (n = 0) { n += 1; n };`.
- **Arrays and text** `let @a = array::<i64>(); push(&mut a, 3);` creates a dynamic array and appends one element. Literals have type `&[u8]`. Use `Array<u8>` for arbitrary bytes. For owned UTF-8 text, see [the standard library overview](../SKILL.md#standard-library). Use [`/iter`](../../../std/iter/README.md) to adapt a slice with `items`, filter results and collect owned items. For formatted output, use `import /fmt as fmt;` and `@(fmt::println) { "n={}", n }`. Use `@(fmt::try_println) { n }?;` to propagate write errors.
- **Regular expressions** Use `import /regex as re;` and `let p = @(re::literal) r#"\d+"#;` for a fixed text pattern. In a function returning `Result<_, re::Error>`, use `let p = re::compile(data)?;` for a runtime pattern. In both cases `re::search(&p, text)?` returns `Option<re::Match>`. Use `m.re::whole()` for the matched text or `m.re::byte_span(0)` for slicing offsets.
- **Input handling** Use `io::read_to_end` when the input must be read to EOF before processing. For complete lines, pass an `io::buf_reader` to [`io::read_line`](../../../std/io/README.md#read_line). Use `io::read` for custom record boundaries or a strict memory limit. See Chapter 8. A value not yet received can be represented with `Option<T>`.
- **Task exit** Join each handle on every normal exit path. Use [`task::join_all`](../../../std/task/README.md#join_all) for an array of handles. Use [`task::scope`](../../../std/task/README.md#scope) with `spawn_in` for a group of children that return `void`. Collect all task results before propagating an error with `?`. Return lent-out values and publish each `Claim` with `publish`.
- **[Parking](10-tasks.md#how-the-compiler-analyzes-parking)** `spawn` queues a child. A pending `join`, event wait, or suspending I/O call can park the caller and free its worker. An ordinary helper can park through a callback or destructor. No `async` or `await` is needed. A [synchronous C callback](11-ffi.md#113-calling-a-closure-from-c) must be provably NoPark.
- **Program verification** When execution is available and authorized, use `some-lang check main.lang` and `some-lang run main.lang` to verify expected results, and test empty input, boundaries, and failure paths. Ownership analysis starts from the entry point, so the entry should actually call the function under test. When native dependencies or scheduling are involved, also verify the result of `build`. If execution is unavailable, state which behaviors remain unverified.

## Expression Types and Common Errors

When checking a function call, verify the types of arguments, parameters, and the return value first. For fields with the same type but different meanings, clarify each purpose through field names or tuple destructuring. Intermediate results can be checked with `if (!condition) { abort(); }`. Program output should come from actual computation and match the required format; extra demonstrations can be placed in separate tests.

| Expression or scenario | Static type and how to check |
| --- | --- |
| `.map(...)`, `.take(...)`, `.fold(...)` | Write `import /iter;` in files that use these standard adapters. Imports in other modules do not apply automatically. Calling `next` and `.next()` does not require importing `/iter` |
| `Result::Ok(record)` in `match (make())` | If `make` returns `Result<Record, E>`, then `record` has type `Record`, and `record.field` can be accessed directly. If the binding type is `&Record` or `&mut Record`, use `(*record).field` |
| `let @saved: Option<T> = Option::None;` | To store a value, write `saved = Option::Some(value);`. When `T` is noncopyable, use `Option::Some(move value)` |
| `let @i: usize = 0;` | Lengths, indices, split positions, the `take(count)` argument, and syntax-tree node indices all use `usize`. Related function parameters can be declared `count: usize`. Readings and signed totals commonly use `i64`. There are no implicit conversions between integer types |
| `Result::Err(e)` in `match (&r)` | If `r` is `Result<T, E>`, then `e` has type `&E`. After changing to `match (move r)`, `e` has type `E`. When matching by borrow, if `E` is copyable, `Result::Err(*e)` can be returned |
| `let x = f()?;` | If `f` returns `Result<T, E>`, then `x` has type `T`. To obtain multiple results before handling errors, save each `Result` first and then use `?` in sequence |
| `let s = "ok";` | `s` has type `&[u8]`, and `s[0]` has type `u8`. After `import /fmt as fmt;`, use `@(fmt::println) { s }`. Provide explicit `u8` type information when constructing a writable byte array |
| `for (item in move items)` | Each iteration's `item` is a new binding. If an element owns a resource such as an array, destructure it with `match (move item)`. When passing a noncopyable field `v` of it by value, still write `push(&mut out, move v)`. See Chapter 4 for generic examples |
| Heterogeneous collections | When declaring separately, write the element type explicitly, as in `let a: [&dyn I; 2] = [&x, &y];`. References of different concrete types can dispatch through the same interface. Omitting the annotation attempts to unify them into one concrete type |
| [Checked receiver projections](06-interfaces.md#checking-a-receiver-type) | For `b: Box<dyn I>`, `dyn_ref::<T>(&*b)` returns `Option<&T>` and `dyn_mut::<T>(&mut *b)` returns `Option<&mut T>`. Pass an existing dynamic view directly. The result is `None` if the concrete type differs. |
| `extern "C" struct T` | Declare [shared C data](11-ffi.md#passing-structs) with scalar, handle, nested C struct or fixed array fields. Pass `T` by value, `&T` or `&mut T` by pointer, and `&[T]` or `&mut [T]` by pointer and element count. |
| `unsafe { foreign(...) }` | Check the C prototype against the declaration. Use `size_t` for a slice length passed as `usize`. End a declaration with `;` for conservative ownership checks. An optional `model` must cover all possible writes, returns and callbacks. Use a separate [Lean refinement](../../../docs/lean-ffi.md) to specify external behavior for a proof. |

[Back to contents](../SKILL.md)
