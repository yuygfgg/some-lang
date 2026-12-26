# Yielded closures

These tests cover [GUI actions](../../../docs/gui-design.md#messages-and-background-work)
without GUI dependencies. Each program must exit with status 0 and produce no output.

| Program | Expected behavior |
| --- | --- |
| [direct_yield.lang](direct_yield.lang) | The generator yields a closure as `fn() -> i64`. The caller discards the item. |
| [next_call.lang](next_call.lang) | The caller extracts the function from `Option::Some` and calls it. The function returns 42. |
| [tree.lang](tree.lang) | The caller collects the trees, gathers one leaf action into an array, and calls it. The action returns 42. |
| [recursive.lang](recursive.lang) | The caller traverses nested arrays with an empty branch. The three actions return 10, 7, and 12 in order. |
| [mapped_views.lang](mapped_views.lang) | The generator yields boxed widgets with two message maps. Indexed dispatch moves each ID to the parent once. The second call returns `None`. |
| [borrowed_rows.lang](borrowed_rows.lang) | A generator reads file names from a model created by a generic caller. |
| [nested_maps.lang](nested_maps.lang) | Two maps wrap a column of actions. Each build delivers both actions once. An update rotates the files before the next build. |
| [optional_group.lang](optional_group.lang) | A branch returns a constant or a group of callbacks. A wrapper reads the selected value through nested arrays. |

Run the [regression tests](../../native_instances.rs) from the repository root.
Each test runs the interpreter and both native builds (`-O0` and `-O2`).

```sh
cargo test --locked --test native_instances -- yielding_a_closure next_preserves collected_trees recursive_arrays yielded_tuple mapped_views generators_borrow_fields nested_maps optional_groups
```
