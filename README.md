# some-lang

[Tutorial](skills/some-lang/SKILL.md) · [Start with Chapter 1](skills/some-lang/references/01-start.md) · [Quick reference](skills/some-lang/references/quick-reference.md) · [Documentation index](docs/README.md) · [Language guide](docs/language-guide.md)

An experimental compiler with whole-program ownership and borrow checking, a MIR interpreter, and an LLVM native backend for macOS (`arm64` / `x86_64`) and x86-64 Linux (glibc).

For editor support, [install the VS Code extension](editors/vscode/README.md) or
[connect another LSP client](tools/lsp/README.md). Configure the paths to
`some-lang-lsp` and the [standard library](std/). The language server builds
without LLVM.

```sh
cargo build --release                        # native + interpreter (LLVM 23.1 and Clang 23)
cargo build --release --no-default-features  # interpreter only
target/release/some-lang build --manifest-path examples/some.toml
examples/build/row_pipeline
```

For a first program, run `target/release/some-lang run examples/println.lang`.
Printing uses the C bindings and requires Clang even with the interpreter-only build.
The [tutorial](skills/some-lang/SKILL.md) also works as a self-contained agent skill.
Copy the entire `skills/some-lang/` folder to keep all 13 chapters available.
See [tutorial validation](docs/tutorial-validation.md) to run the examples or evaluate an agent.

- [Standard library](std/README.md) — module guides and runnable examples
- [Source transformations with `/meta`](docs/meta.md) — derive implementations and generate expressions with ordinary checked functions
- [Syntax](docs/syntax.md) · [Semantics](docs/semantics.md) · [Implementation Decisions](docs/implementation-decisions.md) · [Conformance Map](docs/conformance-map.md)

Compile trusted sources only. Source transformations may execute code and native dependencies during `check`, `dump`, `run` and `build`. To inspect the [CRC table example](examples/metaprogramming/main.lang), run `target/release/some-lang dump expanded --manifest-path examples/some.toml --entry crc`.

The TCP notes example sends a note over a loopback connection. SQLite stores the note and returns its row ID and text to the client.

```sh
target/release/some-lang build --manifest-path examples/some.toml --entry tcp-notes
examples/build/tcp-notes
# note 1: hello over TCP
```

See the [networking guide](std/net/README.md) and the [SQLite package](packages/sqlite/README.md).
