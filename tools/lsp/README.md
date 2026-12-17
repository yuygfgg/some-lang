# some-lang language server

Install the server separately from the [VS Code extension](../../editors/vscode/README.md).
Run this command from the repository root.

```sh
cargo install --locked --path tools/lsp
```

Configure the editor with the executable path and the standard library directory.
For VS Code, set `some-lang.server.path` and `some-lang.server.stdRoot` in
User Settings. Other clients must start the server with `--std-root DIR`.
For example, from the repository root, run

```sh
some-lang-lsp --std-root "$PWD/std"
```

The directory must contain a `stdlib` manifest named `some.toml`, its
dependencies, and the modules `prelude/clone.lang` and `prelude/output.lang`.
The server validates these inputs before starting the protocol.
It reads library source files from the selected directory.

Associate `*.lang` files with the language ID `some-lang`.
The server uses standard input and output. It accepts local file URIs,
full document changes, and UTF-16 positions.

## Editor features

- Semantic highlighting distinguishes declarations, bindings, types, and members.
- Completion lists visible names. Use `::` for a module or enum and `.` for fields and receiver selectors.
- Hover shows signatures, preceding line comments, and local types when available.
- Inlay hints show inferred types after unannotated `let` bindings, including
  individual names in destructuring patterns. Explicit annotations suppress hints.
- Signature help tracks the active argument and omits the receiver from the argument list.
- Go to Definition follows declarations in the current file and imported modules.
  For built-in functions and types, it opens the matching declaration under
  `DIR/prelude/builtins/`. If the SDK omits that declaration, the compiler
  still provides the signature for hover and completion.
- Go to Implementation opens the `impl` that the compiler selects for a
  concrete call or function reference. This also works with receiver selectors.
  On an interface declaration, a generic call with an unresolved receiver,
  or a dynamic call, the server lists the known implementations.
  For an interface alias, it lists implementations of the required operations
  and markers. It skips removed and excluded members.
- The document outline groups fields and variants under their types.
- Diagnostics include compiler codes, notes, and related locations.

## What the server checks

Each open document is a compilation root. The server uses the nearest
`some.toml` to resolve dependencies. Open buffers override files on disk,
including imported modules. Forward `workspace/didChangeWatchedFiles` events
for `*.lang` and `some.toml` to refresh dependencies edited outside the client.

Go to Implementation searches all open documents and their imports.
Open the project entry file to include implementations from sibling modules.

The server checks types in library modules without requiring `main`.
Ownership analysis starts at `main` when the root defines it. Open the
entry file to check ownership across the functions it calls.

The parser retains partial declarations during edits. A broken import can
limit the available modules. Incomplete expressions and generic receivers
can yield broader suggestions. Inferred types require successful lowering.

## Source transformations

The server expands `@(...)` before type and ownership checks. It follows
the compiler's source map for diagnostics and navigation. A generated
declaration points to the transformation that produced it. The server
never runs the target program's `main`.

| Server option | Behavior |
| --- | --- |
| `--meta interpreted` (default) | Run checked transformations in the MIR interpreter. Skip all native builds. Stop if the interpreter reaches a foreign call. |
| `--meta off` | Parse the source without running transformations. |
| `--meta full` | Permit native builds and foreign calls during expansion. |

In the default mode, an unused C binding or a foreign call in a skipped
branch does not block expansion. A blocked transformation produces
`I003` and stops later checks for that root. The editor retains the
available syntax. The compiler's resource limits apply. Transformations
in one editor check share a 10-second execution deadline.

**Use full mode only for trusted projects and dependencies.** Opening or
editing a file can run build scripts and native code with your permissions.
Foreign calls run in a separate process with standard input disconnected
from the editor. That process can still modify files.

## Development

Run these commands from the repository root.

```sh
cargo build --locked --release -p some-lang-lsp
cargo test --locked -p some-lang-lsp
cargo test --locked --no-default-features --lib driver::editor
```

The [compiler entry point](../../src/driver/editor.rs) returns the original
tokens, expanded syntax, resolved import edges, and diagnostics. The server
indexes the declarations and inferred bindings for one revision. It releases
the syntax trees and typed MIR after indexing. A background worker checks
edits. The protocol loop discards results invalidated by later changes.
