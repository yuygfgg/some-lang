# Tutorial validation

Use the [example runner](../tools/test-tutorial.py) to check the programs in
the [tutorial](../skills/some-lang/SKILL.md). The optional [model evaluation](#model-evaluation)
tests how a model applies the tutorial to ten separate tasks.

## Check the examples

Run the commands from the repository root. Install Python 3, Clang,
CMake 3.20 or later, and a C/C++ toolchain. The network examples use
the loopback interface. For `--native`, install the [LLVM toolchain](cli.md#toolchain).

```sh
cargo build --release --locked
target/release/some-lang check lean/Examples/Contracts/Ascii/Scalar.lean
python3 tools/test-tutorial.py
python3 tools/test-tutorial.py --native
```

The Lean tutorial imports an ASCII contract. Check that module once
before running the timed examples so the compiler can reuse its proof.

The default run covers `SKILL.md` and every Markdown file in
[`references/`](../skills/some-lang/references/), including the quick reference.
The runner uses a temporary directory for each case. It compares successful
programs' output byte for byte. For an expected failure, `check` must exit
with code 1 and report the specified diagnostic.

Use `--compiler PATH` to select another compiler. The runner allows 90 seconds
for each command. Use `--timeout SECONDS` to set a different limit in whole
seconds. The value must be positive.

Pass Markdown files to check a chapter, the transformation reference, or the
library guides.

```sh
python3 tools/test-tutorial.py skills/some-lang/references/05-iteration.md
python3 tools/test-tutorial.py docs/meta.md
python3 tools/test-tutorial.py std/*/README.md
python3 tools/test-tutorial.py --timeout 300 packages/view/controls/timeline.md
```

Library examples require Python 3.11 or later. For guides under `packages/`,
the runner uses the nearest enclosing `some.toml` to resolve imports.
If a project at `tests/some.toml` declares the library as a dependency,
the runner uses that project. This gives the example access to test backends.

Only check trusted sources. Source transformations and C bindings can
execute code on the host.

## Add a test case

| Markdown fence | What the runner does |
| --- | --- |
| `some-lang` | Save the code as `main.lang`. Use `some-lang ops.lang` for a supporting module. |
| `lean main.lean` | Save the proof beside `main.lang` for the compiler to check. |
| `lean device.ffi.lean` | Save the external specifications beside `device.lang`. |
| `c mark.c` | Save the C source beside the program and pass it with `--c-shim`. |
| `stdin` | Supply the exact input, including the final newline. |
| `output` | End a successful case and specify its expected standard output. |
| `some-lang error=C008` | End a single-file case that must fail with the specified diagnostic. |

Use `text` for incomplete source fragments. The runner ignores shell,
TOML, and CMake fences.

## Model evaluation

The [evaluation script](../tools/eval-tutorial.py) reads the prompt and
tasks below. Keep this file outside the skill. Each task starts a separate
session with the skill and the standard library guides. The model sees
only its own task and tool results.

Run this evaluation on Linux with Bubblewrap, `prlimit`, Clang, and the
release compiler with native support. Enable user and network namespaces
for the sandbox. The script calls `Qwen4-35B-A3B` at
`127.0.0.1:8080/v1/chat/completions`. The service must support tool calls.

```sh
python3 tools/eval-tutorial.py
```

Pass task numbers to select a subset. To check a saved submission without
calling the model, pass the results directory printed by the previous run.

```sh
python3 tools/eval-tutorial.py 3 6
python3 tools/eval-tutorial.py --verify /tmp/some-eval-XXXXXXXX
```

Each session allows 16 requests. The `run_program` tool runs the submitted
files in a fresh offline sandbox. It returns a run ID, the exit code, and
up to 4096 bytes from each output stream. The model must select a version
with `submit(run_id)`. Each task directory contains the conversation in
`history.json` and the selected files in `src/`.

### Unified Prompt

```text
Complete a some-lang programming task independently. The following is the only language material. Use language features appropriate to the problem and write idiomatic, reusable some-lang rather than transliterating C or another language. Express states and errors with types, and make data ownership explicit. Use run_program to compile and run, verify the output, and test edge cases yourself. If there are errors, correct them based on the tool feedback and retry. Each run returns a run_id. In the end you must call submit and choose a run_id that satisfies the problem as the final answer. The submitted version should print only what the problem requires, not self-test results.
```

### Fixed Tasks

1. In one function, find the longest contiguous run of positive integers in an integer sequence, returning the starting index and the length. For equal lengths, take the earliest; when there are no positive numbers, represent absence. Demonstrate `[0,2,3,-1,4,5,0]` and the all-non-positive case, printing `1 2` and `none`, each on its own line.
2. Concurrently total the amounts of two batches of orders. Each batch is an integer array. If a negative number appears, the whole summation fails and reports whether the first or the second batch is invalid; if both fail, report the first batch. Demonstrate `[3,5]` and `[7]`, and `[2,-1]` and `[4]`, printing `15` and `bad first`, each on its own line.
3. Implement a reusable infinite triangular-number sequence (starting 1, 3, 6, 10, 15, ...), compute the sum of the squares of the first five terms on demand, and print one line. Do not construct an intermediate array.
4. Interface with a C function that converts ASCII lowercase letters in a given byte buffer to uppercase and returns the number of bytes modified. Provide both the C implementation and the some-lang wrapper. Demonstrate with the byte string `aB3z`, printing `AB3Z` and `2`, each on its own line.
5. Write a reusable compile-time transformation that automatically generates a function returning the number of variants for an enum without generic parameters. Use an enum with one payload-free variant, one variant with a single integer, and one variant with two integers as an example, and print a single line `3`.
6. Read decimal integers line by line from standard input, ignore blank lines, and immediately print `error` and exit when encountering an invalid number. Otherwise print the maximum; print `empty` if there are no numbers. The last line may lack a newline, and all output ends with a newline.
7. There are two delivery options: one charges a fixed fee, and the other charges by weight. Use an extensible design that lets callers place different options in the same sequence, and compute the lowest price for a given weight; an empty sequence must represent no quote. The fixed price is 18 and the rate is 3 per kilogram; for 4 kg, 8 kg, and no options, print `12`, `18`, and `none`, each on its own line.
8. Write a function that partitions a batch of events into two sequences by success and failure, preserving the original order. Success carries an owned integer array; failure carries an integer error code. Do not copy array contents. Demonstrate with success `[2,3]`, failure `7`, and success `[4]`; print the sum of the two success payloads `9` and the first error code `7`, each on its own line.
9. Write a function that takes an integer sequence and returns a new sequence deduplicated in first-occurrence order; the caller can still use the original data. Demonstrate with `[5,2,5,-1,2]`, printing each result on its own line.
10. Implement a generic function that yields differences between adjacent readings on demand; produce no results when the input is empty or has only one reading. Demonstrate with 3, 7, 6, 11, print the sum of all differences, access each reading only once, and do not allocate an extra array to hold the differences.

### Review the results

The script compares each submission's output on both backends. Task 6
also tests blank lines, negative numbers, chunk boundaries, missing final
newlines, and invalid input while the pipe stays open.

Review the selected files for the requested ownership, error handling,
and iteration behavior. For C code, compare the declarations and models
with the implementation. For transformations, inspect the expanded source.
A correct output alone cannot establish these properties.

Count the model's own corrections. Exclude manual edits and keep results
from separate rounds distinct. These ten tasks form a regression set.
Use separate, unpublished tasks to measure generalization.

See the [archived results](history/tutorial-evaluation.md) and
[regression reports](history/tutorial-regressions.md) for earlier evaluations.
