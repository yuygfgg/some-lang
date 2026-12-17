# Tutorial evaluation results

## Measured Record with Tools Allowed

**Version note** The results below come from a version before the tutorial rewrite. At that time the quick-reference content was in the entry. The rewritten tutorial introduces concepts progressively by problem and has a separate [quick-reference page](../../skills/some-lang/references/quick-reference.md). The record below is retained for comparison; model acceptance has not yet been rerun on the new version.

### Final Round

**All 10 problems passed output checks on both the interpreter and the native backend.** This round used the [evaluation prompt](../tutorial-validation.md#unified-prompt) and two tools; the model ran 33 times and selected 10 source files itself. For each problem, the single user message in the session and the submission directory were checked to confirm that only the complete tutorial and the current problem statement were attached, and that the accepted source matched the model's selected version. There were no manual changes, no answers selected from other rounds, and no independent check results sent back to the model.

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
