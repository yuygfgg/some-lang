# How to Validate the Tutorial and Skill

Example checks verify the programs in the documentation. Independent programming tests measure whether a reader can apply the method to other problems. The two sets of results are recorded separately.

## Running the Tutorial Examples

In the repository root, use Python 3 and the local compiler. Run only on trusted versions; source transformations and FFI can execute external code. Clang, CMake, a native toolchain, and local loopback network access are required. The script uses a temporary directory and will not overwrite same-named files in the workspace with tutorial programs.

```sh
cargo build --release
python3 tools/test-tutorial.py
python3 tools/test-tutorial.py --native
# validate only one chapter
python3 tools/test-tutorial.py skills/some-lang/references/05-iteration.md
# check the standard library guides separately
python3 tools/test-tutorial.py std/*/README.md
```

By default, it checks the examples in the entry, the 13 chapters, and the quick-reference page one by one. `--native` builds first and then executes. `--compiler PATH` selects another compiler. It runs complete programs and checks the diagnostics of examples marked as expected failures. The script checks the exit code and byte-for-byte standard output of successful cases. For negative cases, `check` must return 1 and include the specified diagnostic code.

When adding examples, use the following Markdown fences. The script does not execute shell commands, exercises, TOML, or CMake fragments scattered in prose.

| Fence tag | Convention |
| --- | --- |
| `some-lang` | Written to main.lang by default. A filename such as `some-lang ops.lang` supplies an auxiliary module |
| `c mark.c` | Placed in the same directory as the example's other files and passed as a `--c-shim` argument |
| `stdin` | Optional standard input; the trailing newline is preserved |
| `output` | Expected standard output; ends a case. SQLite examples use the local library in the repository |
| `some-lang error=C008` | Single-file negative case; ends a case independently |

## Letting the Model Compile and Debug on Its Own

Each problem gets a fresh session. The language materials the model can see are limited to the entire skill and standard library guides, plus the current problem statement, the unified tool description, and the output from its own tool calls. The repository, other problems, evaluation script, test data, reference answers, and human hints are not provided. The model designs inputs, interprets diagnostics, and modifies the program on its own. Independent acceptance is based on the source code the model actively submits. Do not put this page into the skill.

### Reproducing an Acceptance Run

The [evaluation script](../tools/eval-tutorial.py) calls `Qwen4-35B-A3B` directly on the local `127.0.0.1:8080/v1/chat/completions` endpoint. The service must support function calling and have enough context for the complete tutorial and multi-turn dialogue. The script uses Linux, Bubblewrap, prlimit, Clang, and the release compiler. The system must allow creating user and network namespaces. If isolation is unavailable, inspect the environment first and keep the sandbox restrictions.

```sh
cargo build --release
python3 tools/eval-tutorial.py
# debug only the specified problems
python3 tools/eval-tutorial.py 3 6
# do not call the model again; recheck existing results. Replace the path with the temporary directory printed on the first line
python3 tools/eval-tutorial.py --verify /tmp/some-eval-XXXXXXXX
```

1. **Generation**. The script extracts the unified prompt and the individual task text from this page, inserting all `references/*.md` sorted by filename, the entry `SKILL.md`, and all standard-library `std/**/README.md` guides sorted by path in between. It fixes `temperature=0`, `reasoning_effort=low`, and at most 8192 output tokens per request. Each problem allows at most 16 requests; the model stops when it submits or ends its tool calls.
2. **Debugging**. The model calls `run_program` with `main`, optional `extra` modules and C source files, and `stdin`. Omitted files keep the previous version. The tool runs `some-lang run`, automatically links submitted C files, and returns the version number, exit code, and the first 4096 bytes each of standard output and standard error. The model may retest by changing only the input. Each run executes in a new offline sandbox; only `/usr` with the system toolchain, the compiler, and the problem source are mounted read-only from the host. There is no general shell or retrieval tool.
3. **Submission**. The model calls `submit(run_id)` to designate all source files from a run. Temporary tests do not overwrite the recorded version. Failure to submit is treated as failure.
4. **Review**. Each problem directory's `history.json` preserves the conversation and tool results, and `src/` preserves the final submission. Independent checks run only after all sessions finish, interpreting and building the native program for each problem separately. Problem 6 also tests blank lines, negative numbers, cross-chunk input, a missing trailing newline, and invalid lines; one case keeps the write end open and requires exit upon reading the invalid line. Any backend exit code or output mismatch is recorded as failure. Finally, a manual review checks whether the solution meets the design requirements below.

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

### Evaluation Method

- Preserve the tool calls, diagnostics, and final source for each problem. Compile, execute, and verify the output, then check empty input, duplicates, error priority, borrowing, and early stopping. Self-corrections count as passing. Manual revisions do not count.
- Consider whether the program uses language mechanisms suited to the problem, such as enums for absence and failure, borrows or moves to express data ownership, iterators for lazy computation, and task return values to combine concurrent results. Indices may be used when needed. Printing only the answer or splitting state into a set of unconstrained flags does not qualify.
- Actually run FFI and expansion transformations. Check the C prototype, the effects covered by the model, the generated source, and reusability. Compilation success does not guarantee that the model contract is correct.
- Do not combine the best answers from different rounds. Problems 1 through 8 were used to iterate on the tutorial; problems 9 and 10 were added in the final round of the no-tool baseline. Since then the ten problems have been fixed as a regression set. To measure generalization to new problems, reserve separate unpublished problems.

## Measured Record with Tools Allowed

**Version note** The results below come from a version before the tutorial rewrite. At that time the quick-reference content was in the entry. The rewritten tutorial introduces concepts progressively by problem and has a separate [quick-reference page](../skills/some-lang/references/quick-reference.md). The record below is retained for comparison; model acceptance has not yet been rerun on the new version.

### Final Round

**All 10 problems passed output checks on both the interpreter and the native backend.** This round used the unified prompt above and two tools; the model ran 33 times and selected 10 source files itself. For each problem, the single user message in the session and the submission directory were checked to confirm that only the complete tutorial and the current problem statement were attached, and that the accepted source matched the model's selected version. There were no manual changes, no answers selected from other rounds, and no independent check results sent back to the model.

| Problem | Runs | Submitted version | Results from reading the source and tool records |
| --- | ---: | ---: | --- |
| 1 Longest positive run | 2 | 1 | Returned the interval via a slice and an Option tuple. Updated only on strictly greater values, earliest on equal length. Also tested empty sequence, single element, and all-positive sequence |
| 2 Concurrent orders | 2 | 1 | Closures took over the arrays; joined both tasks and used Result and an enum to distinguish the failure source. Also tested both batches failing, only the second failing, and an empty array |
| 3 Triangular numbers | 2 | 1 | Generator with take, map, and fold; no intermediate array. Also tested taking zero and taking one |
| 4 C shim | 3 | 2 | First compilation reported a slice type mismatch; changed to `len(&*data)`. C, model, and wrapper all count with size_t or usize; the write range and return value are consistent |
| 5 Metaprogramming | 4 | 1 | Counted variants by node boundaries and generated the function by type name. Also tested an empty enum, multiple enums, and the expected errors for generic enums and structs |
| 6 Standard input | 5 | 5 | Read in chunks and used Option for the current maximum. Negative numbers, cross-chunk readings, no trailing newline, and an error before the pipe closed all passed |
| 7 Delivery quotes | 6 | 1 | Two implementations with configuration fields shared a dyn interface; Option represented no quote. Two independent single-element arrays in extra tests triggered a checker false positive, see the [issue record](tutorial-regressions.md) |
| 8 Event partition | 3 | 1 | Moved the enum and its array payload, with no deep copy. Corrected a duplicate variable declaration in the same scope during extra tests |
| 9 Stable deduplication | 2 | 2 | Borrowed the input and returned a new array. Used assertions to check empty input, all duplicates, and that the original data remained usable. Duplicate detection used a linear scan, worst-case O(n²) overall |
| 10 Lazy adjacent differences | 4 | 4 | Custom subtraction interface, generic generator, and fold. First got -8, then swapped the subtraction arguments to get 8. Also tested empty sequence, single element, early stopping, and an f64 implementation |

After this round, the C001 false positive triggered by the extra test for problem 7 was fixed. The 10 original submissions and two extra programs were rerun with the fixed release compiler, and both interpreted and native execution passed. The model was not asked to solve the problems again.

These results reflect completion of the fixed problems. Code review still has room for improvement. Problem 2's business function correctly distinguishes the two batch errors, but the first fixed success demonstration displays any failure as a first-batch failure. If the demonstration inputs are replaced, the full error-display logic should be shared. Problem 6 handles invalid numbers, but returns directly when the underlying read fails; a real command-line program should also report the I/O error to the user.

### First Two Rounds

In the first round, **all 10 final programs ran, and 8 passed byte-for-byte output checks on both backends**. Problem 1 printed `none` one extra time for the empty sequence, and problem 10 printed `0` for two extra boundary cases. Both functions and sample computations were correct, but they still failed the output requirements. Problem 4 passed the sample, but the C side still counted with int32_t, which could overflow on large buffers.

The tool records show how the model used feedback. In problem 6's first compilation, it borrowed a mutable reference an extra layer; after comparing the type error, the model fixed it and then passed the test with an unclosed pipe. In problem 8's extra test, it encountered a duplicate binding in the same scope and later omitted `move` when restoring the demonstration; it fixed both on its own. In problem 10, after resolving a generic bound error, it found that the result was `-8` and swapped the subtraction arguments to get `8`.

Both rounds used the source from the last run, with at most 12 requests per problem. The second round's unified prompt required temporary tests and demonstrations to run separately, and added the distinction between status codes and length types in chapter 10. **The second round still had 8 problems pass automated checks.** Problem 4 this time correctly chose size_t and usize. Problem 5 initially produced 3; during an extra test it hit the [method inference issue for payload-free variants](tutorial-regressions.md) and ended at a minimal reproduction. Problem 9's demonstration and boundary inputs were both correct, but two tool calls in one turn caused the temporary program to overwrite the demonstration to be delivered. Problem 6's output passed, but it used a boolean flag plus a placeholder to record the possibly missing maximum; according to the design requirements it should have used Option.

## No-Tool Baseline

The early OpenCode trial had file-access isolation that did not meet expectations, so that round was excluded. The following baseline queries the local model service directly, uses the same set of problems, disables tools, and scores the raw source in the response. The unified prompt asks for a complete program in a Markdown code block, with filenames and run commands. This data measures only the proportion written correctly in one attempt.

Run the model's first source directly and compare the required output byte for byte. First use the interpreter, then recheck runnable ones on the native backend. In the previous eight-problem round, 5 met the samples; the other three confused fields of same-typed tuples, failed to specify a common type for heterogeneous references, and omitted `move` when consuming an enum and its payload. After supplementing the teaching content, the entry self-check table was placed after all chapters, and the full test was rerun with two new problems.

In the ten-problem round, **7 original programs ran and 6 matched the sample output**. The FFI counter width still had a large-input problem. This is not sufficient to conclude that the model can reliably complete general tasks independently.

| Problem | Actual observation |
| --- | --- |
| 1 | Passed. Option, tuple destructuring, and a single pass. Extra checks for empty input, the longest final segment, and earliest on equal length |
| 2 | Passed. Matched results after joining both tasks. Extra checks for both batches failing, only the second failing, and both empty |
| 3 | Did not compile. Missing `import /iter;` when using the generator and lazy adapters |
| 4 | Sample passed. C and model both cover the conditional write; also tested an empty slice and input without lowercase letters. The C counter used int32_t, with overflow risk when the number of modifications exceeds that type's range; the generic interface should use size_t and usize |
| 5 | Passed. Parsed Enum, counted by subtree boundaries, and generated the function by type name. Adding another enum in the same module also produced correct results separately |
| 6 | Did not compile. Chunked reading and line parsing were written, but after matching the result by value it dereferenced an owned struct as a reference |
| 7 | Passed. Two implementations, an explicit array of interface views, and Option for empty input were all correct |
| 8 | Passed. Consumed the enum array, moved the success payloads, and preserved order separately. Also tested two interleaved groups of data |
| 9 | Deduplication was correct, but it printed the original array length and sum extra; failed the output requirements. Also tested empty input and all-duplicate data; the function itself was correct |
| 10 | Did not compile. Missing the /iter import, and assigned T directly to Option. Also had the wrong difference direction |

After testing, the entry self-check table was expanded with imports, field access, Option assignment, and output constraints. The results above preserve the model's original behavior at the time; manual revisions were not counted.
