# some-lang documentation

[Build the compiler](../README.md#run-your-first-program) · [Tutorial](../skills/some-lang/SKILL.md) · [Quick reference](../skills/some-lang/references/quick-reference.md) · [Runnable examples](../examples/README.md)

## Write a program

| Task | Where to start |
| --- | --- |
| Learn some-lang | [Your first program](../skills/some-lang/references/01-start.md) and [ownership and borrowing](../skills/some-lang/references/02-ownership.md) |
| Check whether branches cover every input | [Which conditions can the checker use?](../skills/some-lang/references/02a-conditions.md) |
| Find a library operation | [Standard library](../std/README.md) and [built-in declarations](../std/prelude/builtins/README.md) |
| Build, run, or debug a program | [Command-line reference](cli.md) and [compiler diagnostics](../skills/some-lang/references/13-projects.md#134-locating-errors-from-diagnostics) |
| Prove a program property in Lean | [Chapter 15 · Program Proofs with Lean](../skills/some-lang/references/15-proofs.md) |
| Prove an assertion across an external call | [FFI specifications and trust boundary](lean-ffi.md) |
| Reuse a proof of a standard library function | [Example contracts and caller](../lean/Examples/Contracts/README.md) |
| Configure an editor | [VS Code](../editors/vscode/README.md), [Lean in VS Code](../lean/README.md#lean-in-vs-code) or [another LSP client](../tools/lsp/README.md) |
| Generate code at compile time | [Metaprogramming tutorial](../skills/some-lang/references/12-meta.md) and [source transformation reference](meta.md) |

The [tutorial directory](../skills/some-lang/) also works as an agent skill.
Copy the entire directory to keep the chapters and their relative links together.

## Understand the compiler

- [Syntax](syntax.md) defines the source forms, precedence, and typing rules.
- [Semantics](semantics.md) explains how the checker tracks ownership,
  initialization, and borrows across calls and control flow.
  See [automatic scalar analysis](semantics.md#automatic-scalar-analysis)
  for the integer and Boolean relations available at an access.
- The [implementation notes](implementation-decisions.md) cover native
  targets, the runtime, and analysis algorithms.
- [Local unsafe assumptions](unsafe-assumptions.md) shows how to justify
  one array access and read a conditional suggestion. The [capability diagnostic
  review](capability-diagnostic-review.md) lists the checks behind each code.
- [Conformance map](conformance-map.md) connects language rules to tests
  and lists gaps in coverage.
- [Generator regression tests](../tests/fixtures/generator_callables/README.md)
  cover closures passed through `yield`, `next`, and `collect`.

## Library design

- [Desktop views](../packages/view/README.md) documents the application
  entry point. Try the [desktop examples](../examples/README.md#desktop-applications).
- [Control reference](../packages/view/controls/README.md) lists the builders
  and their events. Try them in the [control gallery](../examples/gui/README.md#explore-the-control-gallery).
- [Native GUI design](gui-design.md) explains typed views, messages,
  background work and the main-thread contract.
- [GUI core](gui-core.md) uses a toolbar, carousel and player to explain
  styles, input, scheduling and compositing.
  The [Qt signal stack probe](../tests/fixtures/qt_signal_stack/README.md)
  checks signal delivery state after a foreign call on macOS.

## Verify a change

Run the [compiler regression suites](conformance-map.md#running-the-regression-suites),
[check the tutorial examples](tutorial-validation.md), or
[run the differential fuzz tests](../tools/fuzz/README.md).

The [archive](history/README.md) preserves earlier designs, guides, and test results.
