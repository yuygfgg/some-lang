# Project Instructions

## Load the some-lang skill first

This repository ships its language tutorial as a project skill in `skills/some-lang/` and exposes it to agent runtimes through the symlink `.agents/skills/some-lang`.

At the start of every session in this repository, load the `some-lang` skill before doing other work:

- **OpenCode:** call the `skill` tool with `id: "some-lang"`.
- **Codex:** read `.agents/skills/some-lang/SKILL.md` from the available-skills list. Users can also invoke it explicitly with `$some-lang`.

After loading `SKILL.md`, read the relevant chapter under `skills/some-lang/references/` for the task at hand. Use the skill's ownership, iteration, concurrency, FFI, metaprogramming, and diagnostics guidance when writing, reviewing, or debugging `.lang` code or `some.toml` projects. Do not guess language behavior when a reference chapter covers it.

## Verification

Run `python3 tools/test-tutorial.py` after changing tutorial or reference examples. Add `--native` when native-backend behavior is affected.
