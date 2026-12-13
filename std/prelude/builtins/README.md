# Built-in declarations

The compiler reads these files together as the prelude interface.
Applications use the declared names directly. For example, `array::<i64>()`
creates an empty array and `push(&mut values, 3)` appends an element.

| Source | Declarations |
| --- | --- |
| [types.lang](types.lang) | Owners, views, enums, markers and the iterator interface |
| [collections.lang](collections.lang) | Arrays, sequence lengths and boxes |
| [matrix.lang](matrix.lang) | Matrix construction, row access, layout and recombination |
| [scalars.lang](scalars.lang) | Bit casts, signed integer parsing and program termination |
| [slices.lang](slices.lang) | Splitting and recombining exclusive slices |
| [concurrency.lang](concurrency.lang) | Atomics, tasks, cancellation, shared storage and claims |
| [ffi.lang](ffi.lang) | C handles, external models and the compiler service used by `/meta` |

[The prelude loader](../../../src/prelude/interface.rs) embeds the files
in declaration order and resolves them in each compilation. The
[intrinsic registry](../../../src/prelude/definitions.rs) associates
bodyless functions with compiler operations. When changing the interface,
check both sides and rebuild the compiler.

[Prelude and `/clone`](../README.md) · [Standard library](../../README.md)
