# Project Instructions

## Load the some-lang skill first

This repository ships its language tutorial as a project skill in `skills/some-lang/` and exposes it to agent runtimes through the symlink `.agents/skills/some-lang`.

At the start of every session in this repository, load the `some-lang` skill before doing other work:

- **OpenCode:** call the `skill` tool with `id: "some-lang"`.
- **Codex:** read `.agents/skills/some-lang/SKILL.md` from the available-skills list. Users can also invoke it explicitly with `$some-lang`.

After loading `SKILL.md`, read the relevant chapter under `skills/some-lang/references/` for the task at hand. Use the skill's ownership, iteration, concurrency, FFI, metaprogramming, and diagnostics guidance when writing, reviewing, or debugging `.lang` code or `some.toml` projects. Do not guess language behavior when a reference chapter covers it.

## Documentation style

Write documentation and code comments in English. Match the structure, terminology, and
formatting of the adjacent documentation. Use short, direct sentences. Give each step one
action. Name the value or task that owns a resource or performs an action.

For applications and examples, write a short usage guide. Explain how to run the program,
what to expect, and where to find the main implementation. Omit per-function and per-type
references, including for helpers exported between application modules.

Apply the following API reference format only to libraries. Use the detail and organization
of Google-style Python docstrings. Follow the Markdown conventions in
[the wait module](std/wait/README.md).

- Start a module reference with its purpose, import statement, and a linked **Quick lookup**
  table. Group entries by topic. Link to the relevant tutorials and related APIs.
- Give each public type and function a heading, a one-sentence summary, and its full
  some-lang signature. Document the fields or variants of a public data type.
- Use **Args** with one bullet per parameter. Explain each parameter's role, accepted values,
  units, and defaults where applicable. Use **Returns** for a value or **Effect** for `void`.
- Describe **Errors** or **Failure** with the condition for each outcome. Explain ownership,
  borrowing, cleanup, waiting, and cancellation when they affect the caller. Include relevant
  edge cases. Omit sections that do not apply.
- Add a titled **Example** for each distinct usage pattern. Use a complete, runnable
  `some-lang` code block and a matching `output` block for deterministic output.

## Verification

Run `python3 tools/test-tutorial.py` after changing tutorial or reference examples. Add `--native` when native-backend behavior is affected.
For runnable examples outside the tutorial, also pass the changed Markdown files to the
same command. The runner makes adjacent `.lang` modules available to relative imports.
