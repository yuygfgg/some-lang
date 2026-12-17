# Checker and Backend Issues Triggered by the Tutorial

> **Archived.** These examples record behavior at the time of each investigation.

Starting from the example behavior at baseline `ea39b3f`, this page records reproductions, fixes, and counterexamples. The C numbers below refer to some-lang ownership diagnostics. The native execution differences in the final section occur after checking succeeds. If a model passes a noncopyable variable to a by-value parameter without writing `move`, that is a source error and cannot be fixed by relaxing the checker.

## Whose Borrow Does a Generator Retain?

The reading statistics example on the [quick-reference page](../../skills/some-lang/references/quick-reference.md) first borrows a slice, then chains `take`, `map`, and `fold`. Previously, even after the reduction had finished, dropping the array could still report C012. Handing over the array directly avoided the false rejection but changed the interface's ownership requirements.

The same issue could also cause a missed report. The following creates two frames with the same generator. Previously, `drop a` could also release b's protection over y; static checking passed, and only the interpreter discovered the live dependency.

```some-lang
gen first(xs: &[i64]) -> i64 { yield xs[0]; }
fn main() -> void {
    let x = [1];
    let y = [2];
    let a = first(&x[..]);
    let b = first(&y[..]);
    drop a;
    drop y;
    drop b;
}
```

Running `some-lang check main.lang` on this program should now report C012 at `drop y`. Swapping the last two statements passes. A borrow inside a frame that points outside moves with the concrete frame held by the caller; internal self-borrows remain constrained by address. Forwarding a frame also preserves the existing parent-child borrow direction.

The [iterator regression](../../tests/iterator_library.rs) covers ordinary frames, nested adapters, early destruction, completed reduction, and independent release of two instances.

## Array Elements and Dynamic Dispatch

| Reproduction and original symptom | What is checked now | Regression |
| --- | --- | --- |
| Iterating over a string array in the [text frequency table](../../skills/some-lang/references/03-collections.md), then reading an element or storing it in a record and reading it back, reports C001 | Dynamic selection preserves borrows of all candidate elements and their corresponding fields. When passing arguments across calls, only that parameter's own borrow pattern is updated. Retained references still prevent modification of the source | [dynamic_index_analysis](../../tests/dynamic_index_analysis.rs) |
| When iterating over `&[&dyn Measured]` in the [heterogeneous interface slice](../../skills/some-lang/references/06-interfaces.md), the checker incorrectly judges the receiver to have no valid target | Preserve each member's possible receivers and actual dispatch choices. The test also has a third implementation that is not placed in that slice | [interface_dynamic](../../tests/interface_dynamic.rs) |
| A `for` over a dynamic empty table or a temporary `&[]` reports an invalid reference in an unreachable loop body | Exclude element-access paths only when the container can be proven empty. After an append, replacement, or call that may modify it, do not reuse stale empty state. Consecutive calls with nonempty, empty, and nonempty states must all be checked | [dynamic arrays](../../tests/dynamic_index_analysis.rs) and [empty interface slices](../../tests/interface_dynamic.rs) |
| Slices from different runtime arrays are merged, and reading a value reports C001 | When only copying values, verify each candidate array, initialization state, and shared read permission. Conflicting writes to candidate sources are still rejected | [numeric_reads_check_every_possible_slice_target](../../tests/dynamic_index_analysis.rs) |

### Processing Different Interface Arrays in Succession

In an additional test for delivery quotes, two implementations are first placed in the same array and called, then split into two arrays each containing only one implementation. Each example works on its own, but consecutive calls report C001 when reading a field. The case reduces to the following example.

```some-lang
interface<T> fn read(p: &T) -> i64 = .read;
interface Reader = read;
struct A { value: i64; }
struct B { value: i64; }
impl read(p: &A) { (*p).value }
impl read(p: &B) { (*p).value }

fn show(items: &[&dyn Reader]) -> void {
    for (item in items) { print_i64(read(*item)); }
}

fn main() -> void {
    let a = A { value: 3 };
    let b = B { value: 7 };
    let first: Array<&dyn Reader> = [&a];
    let second: Array<&dyn Reader> = [&b];
    show(&first[..]);
    show(&second[..]);
}
```

It now outputs `37`. Previously, changing both types to `[&dyn Reader; 1]` made it work. Fixed arrays have a known length, so the checker can inspect possible implementations item by item. For dynamic arrays, if it cannot prove that all members have been seen, the checker must also consider other implementations. This difference also affects the result of passing the same empty array multiple times.

The checker can now also use the length determined by the unique direct initialization of an immutable binding. If an array is moved in from another variable, it may have had elements appended before the move, so the original literal's length cannot be used to infer the current length. The [interface tests](../../tests/interface_dynamic.rs) cover two receivers and repeated use of an empty array, while the [counterexamples](../../tests/dynamic_index_analysis.rs) ensure that arrays moved after growth still expose borrow conflicts.

### Remaining Boundary Cases

```some-lang
fn main() -> void {
    let a: Array<u8> = [3];
    let b: Array<u8> = [7];
    let slices = [&a[..], &b[..]];
    for (s in move slices) {
        print_i64(s[0] as i64);
    }
}
```

This program now outputs `37`. If the loop body is changed to `let t = &s[..]; print_i64(len(t) as i64);`, it still reports C001. Reborrowing must preserve each source's offset, parent borrow, and storage dependency. Even just calling `print(s)` may trigger this limitation, because the library slices again internally. The handler can be called separately in branches where the source is determined. The checker also does not treat arbitrary pairs of dynamic indices as disjoint; use `split_at` to handle adjacent partitions exclusively.

## Method Inference for Payload-Free Variants

When a model added tests to [compile-time derivation](../../skills/some-lang/references/11-meta.md), it replaced a payload-carrying variant with a parameterless variant, and calling the method then reported T002. Replacing the generated code with an ordinary impl still reproduces the problem.

```some-lang
interface<T> fn variants(x: &T) -> usize = .variants;
enum Flag { Only }
impl variants(x: &Flag) -> usize { 1 }

fn main() -> void {
    let f = Flag::Only;
    print_i64(f.variants() as i64);
}
```

Previously, writing `let f: Flag = Flag::Only;` or `variants(&f)` worked. During interface expansion, the front end inferred the type of such construction expressions only for generic enums, and therefore misclassified a method call on an ordinary enum as field access. Both kinds of enums now share the same inference path, and the program above outputs `1`. The [regression test](../../tests/interface_expression_inference.rs) also covers empty and payload-carrying variants of generic enums.

## Writable Elements Lent by the Matrix Generator

Chapter 8's `cells` yields `&mut i64`. Previously, calling `element_mut` directly could write, but borrowing through the generator might report C001 or C004. The checker now preserves exclusive permission for matrix elements. For multiple construction contexts of the same generator, it distinguishes different views when the source of the exclusive argument can be confirmed. When the source is unknown, it still conservatively merges them.

The [matrix regression](../../tests/analysis_matrix_box_generators.rs) verifies both that two groups of updates write to the correct locations and that resuming the frame while holding a reference to the previous output still reports C012.

## Differences Between Native and Interpreted Execution

Chapter 3 splits an array into two exclusive views, uses `len(&*base)` as the loop bound, and finally calls `recombine_slices`. Previously the interpreter printed `3 -2`, while the native program incorrectly entered the Err branch. `parse_i64` could trigger the same kind of difference.

The native backend now ends temporary shared borrows after a built-in call completes. Exclusive borrows of a matrix are retained by the returned row views, and recombination is allowed only after the last derived view disappears. These two timings must not be conflated. The [slice regression](../../tests/slice_recombine.rs) compares the interpreter, native `-O0`, and `-O2`, covering live child borrows, retry after release, reversed order, and different sources.

## Local Recheck

```sh
cargo test --release --test iterator_library --test dynamic_index_analysis \
  --test interface_expression_inference \
  --test interface_dynamic --test analysis_matrix_box_generators --test slice_recombine
```

To validate from the tutorial programs themselves, see [example checks and independent acceptance](../tutorial-validation.md).
