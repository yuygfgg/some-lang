# some-lang

some-lang checks ownership and borrowing across a whole program. The compiler
can interpret checked MIR or compile it to a native executable with LLVM.

```sh
cargo build --release
target/release/some-lang build examples/row_pipeline.lang -o row_pipeline
./row_pipeline
```

On macOS, `build` defaults to the architecture of the compiler executable.
To produce an Intel Mac executable, add `--target x86_64-apple-darwin`.
See [native targets and build requirements](docs/implementation-decisions.md#native-targets).
For an interpreter-only build, use `cargo build --release --no-default-features`.

- [Language guide and CLI](docs/language-guide.md)
- [Implementing interfaces, generic bounds, and dynamic dispatch](docs/language-guide.md#15-interfaces-and-receiver-calls)
- [Formatting with borrowed dynamic interfaces](examples/println.lang) and [the formatting library](std/fmt.lang)
- [C FFI, unsafe calls, shadow functions, and SQLite example](docs/language-guide.md#14-c-ffi-unsafe-calls-and-shadow-functions)
- [Syntax](docs/syntax.md) and [capability semantics](docs/semantics.md)
- [Tasks](docs/semantics.md#611-task-operations) and [atomics](docs/semantics.md#610-scalar-atomics)
- [Transfer rules](docs/semantics.md#118-transfer-contracts-and-monotonicity) and [conformance tests](docs/conformance-map.md)
