# some-lang Documentation

## Programming and Learning

[First program](../skills/some-lang/references/01-start.md) · [Tutorial contents](../skills/some-lang/SKILL.md) · [Syntax and common interfaces quick reference](../skills/some-lang/references/quick-reference.md) · [Standard library](../std/README.md)

This tutorial is aimed at readers familiar with Python and with some background in Rust or C++. The first seven chapters use measurement data as an example: starting from statistics over a set of readings, they progressively build a command-line tool that can receive data continuously and immediately output the average once two valid readings are available. [Chapter 6](../skills/some-lang/references/06-interfaces.md) uses reading data columns of different types as an example to introduce the design of generics and interfaces.

| Learning goal | Relevant chapters | Further reading |
| --- | --- | --- |
| Write your first program, choose parameters and containers | [01 Basics](../skills/some-lang/references/01-start.md) → [02 Ownership](../skills/some-lang/references/02-ownership.md) → [03 Collections](../skills/some-lang/references/03-collections.md) | [Language guide](language-guide.md), [destructor example](../examples/destructors/main.lang) |
| Design interfaces, process a stream of input | [04 Errors](../skills/some-lang/references/04-results.md) → [05 Iteration](../skills/some-lang/references/05-iteration.md) → [06 Interfaces](../skills/some-lang/references/06-interfaces.md) → [07 I/O](../skills/some-lang/references/07-io.md) | [Formatting example](../examples/println.lang), [built-in declarations](../std/prelude/builtins/) |
| Process data in place, schedule tasks | [08 Matrices](../skills/some-lang/references/08-matrix.md) → [09 Async and concurrency](../skills/some-lang/references/09-tasks.md) | [Matrix pipeline walkthrough](../examples/row_pipeline.md), [complete program](../examples/row_pipeline.lang) |
| Wrap C libraries, generate code | [10 FFI shim](../skills/some-lang/references/10-ffi.md) → [11 Metaprogramming](../skills/some-lang/references/11-meta.md) | [/meta protocol and limits](meta.md), [CRC table generation](../examples/metaprogramming/main.lang) |
| Organize projects, use networking and databases | [12 Modules, packages, and troubleshooting](../skills/some-lang/references/12-projects.md) → [13 Networking and storage](../skills/some-lang/references/13-services.md) | [/net](../std/net/README.md), [SQLite](../packages/sqlite/README.md), [TCP notes service](../examples/tcp_notes.lang) |
| Match text and exchange typed records | [03 Arrays, slices and text](../skills/some-lang/references/03-collections.md) → [04 Data types and error handling](../skills/some-lang/references/04-results.md) | [/string](../std/string/README.md), [/utf8](../std/utf8/README.md), [/unicode](../std/unicode/README.md), [/regex](../std/regex/README.md), [/json](../std/json/README.md) |

**Using it as an agent skill** Copy the entire [some-lang directory](../skills/some-lang/) into the client's skill directory, preserving the relative locations of `SKILL.md`, `references/`, and `agents/`. A coding assistant can also read `SKILL.md` directly and choose chapters according to the task. See [independent acceptance method](tutorial-validation.md) for the evaluation procedure. Test problems and evaluation records are stored outside the skill directory.

## Looking Up Rules and Maintaining the Compiler

- For editor setup, see the [VS Code extension](../editors/vscode/README.md) and the [language server](../tools/lsp/README.md).
- For source syntax and precedence, see [Syntax](syntax.md). For the runtime model, borrowing, and interprocedural inference, see [Semantics](semantics.md). The syntax document contains context-dependent fragments.
- For supported scope and corresponding tests, see [Conformance Map](conformance-map.md). For toolchain, backend, and runtime tradeoffs, see [Implementation Decisions](implementation-decisions.md).
- For false rejections, missed reports, and backend differences encountered in the tutorial examples, see [reproductions and regression records](tutorial-regressions.md). The test tooling has a separate [fuzz guide](../tools/fuzz/README.md).
- The [early prototype](history/compiler-poc.md) and the [historical implementation plan](history/compiler-implementation-plan.md) preserve background on the design's evolution. For day-to-day coding, rely on the current guides and executable examples.
