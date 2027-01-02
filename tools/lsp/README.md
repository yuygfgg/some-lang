# some-lang language server

Put [cvc5](../../docs/cli.md#toolchain) on the `PATH` that the editor
passes to the language server. The server uses cvc5 for static analysis.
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
dependencies, and `prelude/clone.lang`.
The server validates these inputs before starting the protocol.
It reads library source files from the selected directory.

Associate `*.lang` files with the language ID `some-lang`.
The server uses standard input and output. It accepts local file URIs,
full document changes, and UTF-16 positions.

## Editor features

- Semantic highlighting distinguishes declarations, bindings, types, and members.
- Completion lists visible names. Use `::` for a module or enum and `.` for fields and receiver selectors.
- In a call chain, the server follows declared return types. A generic selector
  that returns its receiver type keeps the current type. For example, in
  `button("Save").width(90).on_press(Msg::Save).into_view()`, completion
  after `width(90).` includes `on_press`. Go to Definition on `into_view`
  opens the selector for `Button`. This also works with `--meta off`.
- Hover shows signatures, preceding line comments, and local types when available.
- Inlay hints show inferred types after unannotated `let` bindings, including
  individual names in destructuring patterns. Explicit annotations suppress hints.
- Signature help tracks the active argument and omits the receiver from the argument list.
- Proof blocks can refer to markers, type parameters and callable parameters
  in the selected function. Type `#` after `reach` or `holds` for matching
  markers. The server indexes composite law declarations and can open a
  Lean module from its `import law` path. After a proof command reads the
  module, the server uses cached signatures for completion, hover, signature
  help, and navigation to its exported laws. It skips stale entries and
  never runs Lean.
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
  An ownership error can include a [possible counterexample](../../skills/some-lang/references/13-projects.md#checking-a-possible-counterexample).

## What the server checks

Each open document is a compilation root. The server uses the nearest
`some.toml` to resolve dependencies. Open buffers override files on disk,
including imported modules. Forward `workspace/didChangeWatchedFiles` events
for `*.lang` and `some.toml` to refresh dependencies edited outside the client.
Forward `*.lean` and `**/.some-build/lean/laws/*.json` events to refresh law
signatures when a module changes or the compiler writes its index.

Go to Implementation searches all open documents and their imports.
Open the project entry file to include implementations from sibling modules.

The server checks types in library modules without requiring `main`.
Ownership analysis starts at `main` when the root defines it. Open the
entry file to check ownership across the functions it calls.

When the checker identifies a failed requirement, `Diagnostic.data.capabilityCheck`
contains the `requirement` and the `outcome`. The outcome is `unproven`,
`unresolved`, `violated`, or `unsupported`. A selection can include the
locations of earlier borrow holders (`anchors`), possible owner declarations
(`candidates`), or a previous index evaluation (`previous`). A rejected claim
includes the name of the `assumption`. Clients can use these fields even
when the diagnostic has no suggested edit.

An ownership diagnostic can include a [local assumption on array access](../../docs/unsafe-assumptions.md)
for manual review. The server includes the obligation and a preview in
the message. `Diagnostic.data.unsafeSuggestion` carries the replacement,
its location, and the previews. Each entry in `previews` contains
`bindings` and `otherFailingOperations`. A separation preview contains
all the named references. Each source preview contains one array owner.
An initialization preview has an empty `bindings` list. The replacement
preserves the original read, move, or borrow.
If the same access also needs a separation check, the `additional` list
contains the second `kind` and its `bindings`. The preview checks both
claims together. A suggestion inside an existing claim replaces only
the inner access.
`requiresReview` is always `true`. A target
template contains `<owner>`. The server never chooses an owner or applies
the edit automatically.

Hover on a function to see its [preconditions](../../docs/syntax.md#function-preconditions).
The server resolves parameter names in each `requires` clause. Use the
[compiler](../../docs/cli.md#proof-templates) to generate and verify Lean proofs.

The parser retains partial declarations during edits. A broken import can
limit the available modules. Incomplete expressions and generic receivers
can yield broader suggestions. Inferred types require successful lowering.

## Source transformations

The server expands `@(...)` before type and ownership checks. It follows
the compiler's source map for diagnostics and navigation. A generated
declaration points to the transformation that produced it. The server
never runs the target program's `main`.

Place the cursor on `@(table)` or `@(fmt::println)`. **Go to Definition**
and **Go to Implementation** open the function that performs the
transformation. Hover shows its documentation and signature. After expansion,
hover also shows a short preview. The server reads imported declarations
before executing the transformations. Navigation to a named function still
works if expansion fails or is disabled.

### Work inside a transformation

The server indexes declarations written in an item transformation before it runs
the transformation. For example, open the [notes application](../../examples/web_notes/app.lang)
and select `show` inside `@(web::routes)`. Hover shows the handler signature.
Go to Definition on `json.title` in `create` opens the field in `NewNote`.
The server can also use written parameter types and local scopes for completion
and signature help while you edit the handler.

This syntax pass runs without executing project code. It stays available in
`--meta off` and while a previous revision is still being checked. A client
that supports semantic token refresh can display these results immediately.
Other clients receive semantic tokens after the check.

Each complete expansion round supplies a new syntax tree. A later failure
leaves the last complete round available for navigation. Inferred local types
require successful lowering. The notes application uses [typed table commands](../../std/sql/README.md#table-commands).
Its transformations run in interpreted mode. After the check, hover on
`recent` in `list` shows `Array<Note>`. Go to Definition on `note.id` in
the `where` clause of `show` opens the field in `Note`.

[Checked SQLite statements](../../std/sqlite/checked.md) can
require a C call during expansion. If that call stops the check in
interpreted mode, the outer declarations remain available.

After expansion, the server follows the original positions of copied source.
It leaves discarded text and opaque inputs such as SQL to the client's syntax
grammar. A raw string remains a string. A whole-document preview requires all
rounds to finish.

### Inspect generated source

In [VS Code](../../editors/vscode/README.md#source-transformations), use
**some-lang: Show Expansion** or **some-lang: Show Expanded Document**.
Other clients can send the `some-lang/expandMacro` request when
`capabilities.experimental.expandMacro` is true. For example, use these
parameters for the first character of the third line.

```json
{
    "textDocument": { "uri": "file:///work/main.lang" },
    "position": { "line": 2, "character": 0 }
}
```

The response contains `name`, `range` and `expansion`. The range uses UTF-16
positions in the original document. The server returns `null` if the
requested expansion is unavailable.

- On a header, `expansion` includes the primary output and the items added
  through that step. A header that keeps its input retains the input text.
- Inside the input, the request selects the last header of the innermost
  invocation. The result can contain transformations for a later round.
- Omit `position` for the complete source after all expansion rounds.

The server uses the current open buffers, including unsaved dependencies.
Inspecting a result does not rerun the transformation. If a later header
fails, results from earlier successful calls remain available.

### Execution policy

| Server option | Behavior |
| --- | --- |
| `--meta interpreted` (default) | Run checked transformations in the MIR interpreter. Skip all native builds. Stop if the interpreter reaches a foreign call. |
| `--meta off` | Parse the source without running transformations. |
| `--meta full` | Permit native builds and foreign calls during expansion. |

In the default mode, an unused C binding or a foreign call in a skipped
branch does not block expansion. A blocked transformation produces
`I003` and stops later checks for that root. The editor retains the
available syntax. The compiler's resource limits apply. Transformations
in one editor check share 10 seconds of execution time. This budget includes
foreign host startup. Static analysis has separate work limits.

In full mode, the server reuses a temporary CMake build tree for matching
native dependencies and C adapters during one check. Each transformation
starts a fresh C process when it needs one. The server discards the build
tree at the end of the check.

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
tokens, transformation sites and results, expanded syntax, resolved import
edges and diagnostics. One worker indexes syntax while another runs compiler
checks in sequence. Both release the syntax trees and typed MIR after
indexing. The protocol loop discards results invalidated by later edits.
