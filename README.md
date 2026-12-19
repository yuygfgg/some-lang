# some-lang

some-lang is an experimental systems programming language. You control when
values move and when their storage is released. The compiler follows borrows
through function calls, generators, and tasks without lifetime annotations.

[Learn the language](skills/some-lang/SKILL.md) · [Quick reference](skills/some-lang/references/quick-reference.md) · [Examples](examples/README.md) · [Standard library](std/README.md) · [Compiler documentation](docs/README.md)

## Run your first program

Install Rust with rustup. Put Clang on your `PATH`. Install the
[Z3 development library](docs/cli.md#toolchain) and `pkg-config`. The repository
[pins the Rust toolchain](rust-toolchain.toml). The interpreter uses Clang
for C bindings, including standard output.

Run these commands from the repository root to build the interpreter and
run [a formatting example](examples/println.lang).

```sh
cargo build --release --locked --no-default-features
target/release/some-lang run examples/println.lang
```

```text
count=3, point=(10, 20)
ready
```

**Compile only projects you trust.** Even `check` and `dump` can run
compile-time transformations and their native dependencies.

## See how the compiler tracks a borrow

[Rule 90](examples/rule90.lang) starts with one live cell and prints a
triangle. A compile-time function converts a pattern of dots and `#`
characters into the initial array. A generator lends that array to the
caller one row at a time.

```sh
target/release/some-lang run examples/rule90.lang
```

The main loop schedules a writer for one line, then computes the next row.

```text
let writer = spawn(|| @(fmt::println) { line });
current = rows.next();
w::sleep_ms(40);
join(move writer);
```

The compiler infers from `draw` that `line` borrows only the output buffer.
The generator can update its cells while the writer still holds `line`.
The loop joins the writer before it reuses the buffer.

## Build a native executable

The default build includes the interpreter and the LLVM backend.
Install LLVM 23.1 and Clang 23 on macOS (arm64 or x86-64) or x86-64 Linux
with glibc. See the [toolchain requirements](docs/cli.md#toolchain) for
host libraries and LLVM configuration.

The [HTTP module](std/http/README.md) includes its parser. For crypto,
TLS and the [HTTPS example](examples/https_digest.lang), follow the
[Botan setup instructions](docs/cli.md#botan-for-crypto-and-tls).

```sh
cargo build --release --locked
target/release/some-lang build --manifest-path examples/some.toml --entry rule90
examples/build/rule90
```

To write your own program, start with [Chapter 1](skills/some-lang/references/01-start.md).
For editor support, install the [VS Code extension](editors/vscode/README.md)
or configure a [language server client](tools/lsp/README.md).
