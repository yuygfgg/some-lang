# some-lang

some-lang is an experimental systems programming language with ownership
inference. The compiler tracks borrows without lifetime annotations.
Programs can run in the Rust or Lean interpreter or compile to native
code with LLVM.

some-lang also provides [tools for proving specific program properties
in Lean](skills/some-lang/references/15-proofs.md). The project manifest specifies
[which entries require proofs](docs/cli.md#select-proofs-for-an-entry).

[Tutorial](skills/some-lang/SKILL.md) · [Quick reference](skills/some-lang/references/quick-reference.md) · [Examples](examples/README.md) · [Standard library](std/README.md) · [Compiler documentation](docs/README.md)

## Run your first program

Install [Rust](rust-toolchain.toml) with rustup and [Lean](lean-toolchain)
with [Elan](https://github.com/leanprover/elan). Install Git, Clang,
`pkg-config` and [Z3 with its development library](docs/cli.md#toolchain).
For automatic Lean proofs, install [cvc5](docs/cli.md#toolchain) to enable
CPC and Alethe proof replay.

Run these commands from the repository root.

```sh
cargo build --release --locked --no-default-features
target/release/some-lang run examples/println.lang
```

```text
count=3, point=(10, 20)
ready
```

**Compile only trusted projects.** Source transformations, native
dependencies and Lean commands can execute code on the build machine.

## Build a native executable

The default build includes both interpreters and the LLVM backend.
Install LLVM 23.1 and Clang 23 on macOS (arm64 or x86-64) or x86-64 Linux
with glibc. See the [toolchain requirements](docs/cli.md#toolchain).

```sh
cargo build --release --locked
target/release/some-lang build --manifest-path examples/some.toml --entry rule90
examples/build/rule90
```

[Rule 90](examples/rule90.lang) prints a triangle of cells. For the
[HTTPS example](examples/https_digest.lang), follow the
[Botan setup instructions](docs/cli.md#botan-for-crypto-and-tls).

## Next steps

- Start with [Chapter 1](skills/some-lang/references/01-start.md).
- Build a [desktop application](examples/gui/README.md) with the
  [view library](packages/view/README.md). Use the scripted backend to
  [test a window without Qt](packages/view/headless/README.md).
- Learn about [program proofs with Lean](skills/some-lang/references/15-proofs.md),
  [external function specifications](docs/lean-ffi.md) and
  [example contracts for standard library functions](lean/Examples/Contracts/README.md).
- Set up [some-lang in VS Code](editors/vscode/README.md),
  [Lean in VS Code](lean/README.md#lean-in-vs-code) or
  [another language server client](tools/lsp/README.md).
