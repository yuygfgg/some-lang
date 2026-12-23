# some-lang for VS Code

The extension provides semantic highlighting, completion, signature help,
inlay hints, hover information, diagnostics, source expansion previews,
Go to Definition, Go to Implementation, and the document outline.
The VSIX contains the client and a TextMate grammar. Configure the server
executable and standard library separately.

For `.lean` files, install the Lean 4 extension and follow
[Lean in VS Code](../../lean/README.md#lean-in-vs-code). The repository
provides a Lake workspace and tasks to build proof dependencies.

## Install from source

Use VS Code 1.100 or later, Node.js 22 or later, npm, and the repository's
[compiler toolchains](../../docs/cli.md#toolchain). Run these commands from the repository root.

```sh
cargo build --release --locked -p some-lang -p some-lang-lsp
cd editors/vscode
npm ci
npm run package
code --install-extension some-lang-0.1.0.vsix
```

## Configure the server

Both paths are required. Set them in **User Settings** on the machine
that runs the extension. Use absolute paths to existing files and directories.

1. Run **Preferences: Open User Settings (JSON)** in the Command Palette.
2. Add both settings below.
3. Replace `/path/to/some-lang` with the absolute path to your checkout.
4. Save the settings.
5. Open a `.lang` file in a trusted workspace.

```json
{
    "some-lang.server.path": "/path/to/some-lang/target/release/some-lang-lsp",
    "some-lang.server.stdRoot": "/path/to/some-lang/std"
}
```

| Setting | Value |
| --- | --- |
| `some-lang.server.path` | Absolute path to the executable file. The extension does not search `PATH`. |
| `some-lang.compiler.path` | Optional absolute path to the compiler. The default is `some-lang` next to `some-lang-lsp`. |
| `some-lang.server.stdRoot` | Absolute path to the standard library directory that contains a readable `some.toml`. |
| `some-lang.server.meta` | Select which source transformations the server can run. The default is `interpreted`. |

The extension restarts the server when you change a server setting. After a
rebuild, run **some-lang: Restart Language Server** in the Command Palette.
Open **Output** and select **some-lang** to read startup errors.

## Generate Lean proofs

1. Save the source file and any open Lean companions in its package.
2. Place the cursor on a proof keyword or an `extern "C" fn` declaration.
3. Select **Create or Update Lean Proofs** from **Quick Fix**.
4. Review the companion in the adjacent editor.

For `main.lang`, the cursor selects the companion to open.

| Cursor | Companion | Check |
| --- | --- | --- |
| `import law`, `law`, `prove`, `given`, `#marker` or `requires` | `main.lean` | `some-lang check main.lang` |
| `extern "C" fn` | `main.ffi.lean` | `some-lang check main.ffi.lean` |

New [FFI shadows](../../docs/lean-ffi.md) start with `.unknown`.
A module with only C declarations can generate shadows without `main`.
For program goals in imported modules, run the command from the executable
entry. A marker or law definition alone creates no proof file.

Use **Go to Definition** on a marker in a `prove` block to open its
statement. Completion after `holds #` shows only assertions. Completion
after `reach #` also includes markers without assertions.
Use **Go to Definition** on an `import law` path to open its Lean module.
Run **Create or Update Lean Proofs** on the import to load its exported
laws for completion and signature help. An import alone does not create
an empty companion. Use **Go to Definition** on a law to open the Lean
declaration. If the module changes, run the command again.

The same command is available in the Command Palette. It runs
[`some-lang proof add`](../../docs/cli.md#proof-templates) on the saved
file. The command can create or append to both companions for each loaded
module in the entry package. The extension checks for unsaved changes
only in the selected source and its two companions. Save the companions
of imported modules before you run the command.

Use the CLI to select a project entry. The compiler can run source
transformations, native build commands and Lean code independently of the
server's editing mode. Use this command only in a trusted project.

## Check a project

Save new files with the `.lang` extension. The server checks unsaved edits
in open files and uses the nearest `some.toml` to resolve dependencies.

### Navigate an interface

Place the cursor on an interface operation or its receiver selector.
Use **Go to Definition** to open the declaration.
Use **Go to Implementation** to open the selected `impl` or list candidates.

### Source transformations

To inspect a transformation such as `@(table)` in a local `.lang` file,
place the cursor on `table`. Hover to see the function signature and comments.
After expansion, hover also shows a short preview.
**Go to Definition** and **Go to Implementation** open the transformation
function.

Inside an item transformation such as [`@(web::routes)`](../../examples/web_notes/app.lang),
you can hover over a handler, follow a parameter to its declaration and
complete field names before expansion finishes. This also works when
`some-lang.server.meta` is `off`. VS Code keeps its grammar highlighting for
opaque input such as SQL. The server refreshes semantic highlighting after
the check. See [working inside a transformation](../../tools/lsp/README.md#work-inside-a-transformation)
for the limits on generated names and inferred types.

Choose a command from the editor context menu or the Command Palette.

| Command | Preview |
| --- | --- |
| **some-lang: Show Expansion** | The replacement at the cursor and any declarations the transformation adds. |
| **some-lang: Show Expanded Document** | The full file after expansion. |

The read-only preview opens beside the source. It uses the language server's
analysis of the open buffer, including unsaved edits. Run the command again
to see later changes. The commands do not save the file or start a separate
compiler process.

The server can run `@(...)` transformations as you edit. All expansions in
one editor check share 10 seconds of execution time. Static analysis has
separate work limits. Set
`some-lang.server.meta` in **User Settings** to select a mode.

| Mode | Behavior |
| --- | --- |
| `interpreted` | Run transformations in the MIR interpreter with compiler limits. Skip native builds. Stop a transformation if execution reaches a C call. |
| `off` | Skip all transformations. Expansion previews are unavailable. Code that depends on generated declarations may lack type information. |
| `full` | Allow transformations to call C functions and trigger native builds from project manifests. |

In `interpreted` mode, a C call in a branch that the transformation skips
does not prevent expansion.

**Use `full` only for trusted projects.** Native builds and C calls can
modify files or start processes before you save a change. The setting
applies to all trusted workspaces on the machine. Return to `interpreted`
when you finish.

## Test the extension

Run `npm test` in `editors/vscode` to check TypeScript, path validation,
proof file selection and the grammar.

To test the server in a separate VS Code profile, pass the desktop
executable to `npm run test:vscode`. The test builds a debug server and
sets both paths in a temporary profile. It checks navigation, expansion
previews, unsaved edits, diagnostics and server restarts.

```sh
npm run test:vscode -- "/Applications/Visual Studio Code.app/Contents/MacOS/Code"
```

On Linux, use the desktop executable in your VS Code installation, such as
`/usr/share/code/code`.

To test the installed extension, add the path to the VSIX as the second
argument. This test requires the `code` command on `PATH`.

```sh
npm run test:vscode -- "/Applications/Visual Studio Code.app/Contents/MacOS/Code" ./some-lang-0.1.0.vsix
```
