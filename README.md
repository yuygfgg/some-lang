# some-lang

An experimental compiler with whole-program ownership and borrow checking, a MIR interpreter, and an LLVM native backend for macOS (`arm64` / `x86_64`) and x86-64 Linux (glibc).

```sh
cargo build --release                        # native + interpreter (Linux: LLVM 22.1, macOS: LLVM 23.1)
cargo build --release --no-default-features  # interpreter only
target/release/some-lang build --manifest-path examples/some.toml
examples/build/row_pipeline
```

- [Language Guide](docs/language-guide.md) — language tour, standard library, C FFI, and CLI
- [Syntax](docs/syntax.md) · [Semantics](docs/semantics.md) · [Implementation Decisions](docs/implementation-decisions.md) · [Conformance Map](docs/conformance-map.md)

The TCP notes example sends a note over a loopback connection. SQLite stores the note and returns its row ID and text to the client.

```sh
target/release/some-lang build --manifest-path examples/some.toml --entry tcp-notes
examples/build/tcp-notes
# note 1: hello over TCP
```

See the [networking guide](std/net/README.md) and the [SQLite package](packages/sqlite/README.md).
