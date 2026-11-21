# some-lang

some-lang checks ownership and borrowing across a whole program. The compiler
can interpret checked MIR or compile it to a native executable with LLVM.

```sh
cargo build --release
target/release/some-lang run examples/row_pipeline.lang
```

The default build requires LLVM 23.1 and Clang 23. For an interpreter-only
build, use `cargo build --release --no-default-features`.

- [Language guide and CLI](docs/language-guide.md)
- [C FFI, unsafe calls, shadow functions, and SQLite example](docs/language-guide.md#14-c-ffi-unsafe-calls-and-shadow-functions)
- [Syntax](docs/syntax.md) and [capability semantics](docs/semantics.md)
- [Tasks](docs/semantics.md#611-task-operations) and [atomics](docs/semantics.md#610-scalar-atomics)
- [Transfer rules](docs/semantics.md#118-transfer-contracts-and-monotonicity) and [conformance tests](docs/conformance-map.md)
