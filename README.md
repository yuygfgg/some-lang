# some-lang

An experimental compiler with whole-program ownership and borrow checking, a MIR interpreter, and an LLVM native backend for macOS (`arm64` / `x86_64`).

```sh
cargo build --release                        # native + interpreter (macOS, LLVM 23.1)
cargo build --release --no-default-features  # interpreter only
target/release/some-lang build --manifest-path examples/some.toml
examples/build/row_pipeline
```

- [Language Guide](docs/language-guide.md) — language tour, standard library, C FFI, and CLI
- [Syntax](docs/syntax.md) · [Semantics](docs/semantics.md) · [Implementation Decisions](docs/implementation-decisions.md) · [Conformance Map](docs/conformance-map.md)
