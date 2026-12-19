# some-lang differential fuzz harness

The scripts use `target/debug/some-lang` by default. They keep generated programs,
seeds, expected output, and results in the output directory. Set `--out` to
choose a directory or use the temporary directory printed at startup.

## Quick start

Generate and check 600 programs with a reproducible seed:

```sh
cargo build --release
python3 tools/fuzz/verify.py --binary target/release/some-lang --seed 42 --limit 600
```

Without `--seed`, verification chooses and prints a fresh seed. Each group of
three cases contains an expression, an array operation sequence, and a case from
the rotating feature templates. The expression model tracks side effects, operand
order, and the selected branches. The sequence model updates a Python list and
predicts each read, removal, and final traversal. The runner requires these
programs to pass `check`, exit normally, and produce the exact expected bytes.
It writes failed cases to `semantic_results.json` with their source paths.

Run `tools/fuzz/run_smoke.sh` for semantic checks followed by mutation and
determinism checks. Set `FUZZ_BINARY` to select a release build.

A longer manual run:

```sh
out=$(mktemp -d)
python3 tools/fuzz/extract.py --out "$out"
python3 tools/fuzz/baseline.py --out "$out" --seeds "$out/seeds"
python3 tools/fuzz/mutate.py --out "$out" --limit 5000 --seed 20261119
python3 tools/fuzz/run_variants.py --out "$out" --dir "$out/variants" --determinism
```

## Common options

Every script accepts:

| Option | Meaning |
| --- | --- |
| `--root DIR` | repository root; default is two levels above `tools/fuzz` |
| `--binary PATH` | compiler executable; default `<root>/target/debug/some-lang` |
| `--out DIR` | output directory; default is a fresh system temporary directory |
| `--timeout SECS` | per compiler invocation timeout (default 10) |
| `--limit N` | bound the number of programs processed (`0` means no bound) |
| `--seed N` | deterministic generation seed |
| `--jobs N` | parallel workers |
| `--verbose` | progress output |

Baselines and generated manifests store paths relative to their own directory
when possible. A reader can use a separate output directory.

## Exit codes

The harness uses the [compiler exit codes](../../docs/cli.md#exit-codes)
to classify each run.

After a successful check, a mutation can return normally, abort, or exhaust an
execution budget. The last case produces exit `2` and diagnostic `R004`.
`run_variants.py` reports other failures, signals, and timeouts as anomalies.
Cases with a specified outcome must still match their expected exit and output.

Harness scripts exit `0` when their suite is clean, `1` when they detect a real
finding or expectation mismatch, and `2` for usage/setup errors.

## Scripts

### Corpus and baseline

* `extract.py` — extract executable seed programs from `examples/**/*.lang`,
  `tests/cases/**/*.lang`, and embedded `fn main` strings in `tests/*.rs`.
  Deduplicates by source hash and writes `<out>/seeds` plus
  `<out>/extract_manifest.json`.
* `baseline.py` — run `check` on the seeds and write `<out>/baseline.json`; its
  `valid` list feeds mutation and equivalence generation.  `--run` also records
  the runtime class.

### Mutation and differential running

* `mutate.py` — merge of the second-round `mutate.py`, `mutate2.py`, and
  `mutate3.py` strategies.  Select with `--strategy classic|structural|mixed`.
  Writes `<out>/variants` and `<out>/variants_manifest.json`.
* `run_variants.py` — check/run/dump a corpus.  Reports check timeouts,
  compiler crashes and exit-4 defects, hangs, unexpected runtime outcomes, dump
  failures, and nondeterministic dumps/runs (two executions each).  Writes
  `<out>/anomalies.jsonl` and `<out>/run_variants_summary.json`.
* `determinism.py` — standalone two-run comparison of `mir`, `schema`, and
  `analysis` dumps (and optionally `run`) over any corpus.

### Semantic and equivalence generation

* `gen_semantic.py` — random expression trees, array operation sequences, and
  feature templates with known stdout: arithmetic,
  arrays, inline arrays, matching, `Option`/`Result`, closures, generators,
  boxes, parsing, matrices, and slices.
* `run_semantic.py` — compares stdout byte-for-byte and writes
  `<out>/semantic_results.json`.
* `gen_moves.py` — move/use combinations across boxes, tuples, structs, inline
  and owned arrays, references, and nested boxes.
* `run_moves.py` — runs those probes and reports accepted programs that fail at
  run time.
* `gen_equiv.py` — conservative semantics-preserving rewrites: local renames
  outside strings, hex literals, parentheses/blocks, dead bindings, trailing
  commas, and `if` to `match`.
* `run_equiv.py` — compares each rewrite's exit class and stdout with its base
  program.

### Focused suites and probes

* `verify_paths.py` checks initialization, borrow conflicts, index and slice
  overlap, and conditional release. It enumerates the inputs to each set of
  guards. It also tests references stored directly, in a tuple, or in an
  `Option`. Each valid program must run successfully. Each invalid program
  must produce an ownership diagnostic with a counterexample that satisfies
  the conflict conditions. The script keeps only the failing programs
  and writes the results to `paths.json`. Run the default set with
  `python3 tools/fuzz/verify_paths.py --binary target/release/some-lang`.
  The default seed selects 1,200 sets of three to five comparisons.
  Use `--seed N` to select a different sample. Use `--exhaustive` to check
  all sets of these sizes from the 21 comparisons in the script.
* `gen_areas.py` / `run_areas.py` — curated capability/edge cases for array
  holes, nested arrays, matrices, generators, string forms, and vacancy, with
  expected `valid` stdout, `abort`, or `reject`.
* `gen_battery2.py` / `run_battery2.py` — the second-round never/bool/numeric/
  `parse_i64` battery with expected outcomes.
* `edge_probe.py` — broad parser/type/runtime edge probes, including malformed
  programs, zero-sized shapes, partial initialization, closures, and matrices.
* `never_probe.py` — `never` values in every value sink.
* `verify.py` generates and checks semantic cases. To replay an external corpus
  with recorded defect categories, pass both `--findings DIR` and `--expected FILE`.

### Smoke

* `run_smoke.sh` runs 200 semantic cases and 200 source variants by default.
  Set `FUZZ_SEMANTIC_CASES` and `FUZZ_VARIANTS` to change these counts.
  `FUZZ_SEED` reproduces both stages. `FUZZ_JOBS` and `FUZZ_TIMEOUT` control
  parallel workers and the timeout for one invocation.

## Reproducing a reported finding

```sh
out=$(mktemp -d)
python3 tools/fuzz/verify.py --binary target/release/some-lang --out "$out" --seed 42
python3 tools/fuzz/run_semantic.py --binary target/release/some-lang --out "$out"
```

Use a failed row's `file` path to run `some-lang check` or `some-lang run` on
that program alone. The manifest records expected stdout independently of the
compiler. Replaying the manifest also works after updating the compiler.

## Notes on consolidation

The second-round scripts were merged where they were copies of one another:
`mutate2.py`/`mutate3.py` became strategies in `mutate.py`;
`run_variants2.py`/`run_variants3.py` became `run_variants.py`;
`equiv.py`/`equiv2.py`/`equiv_blocks.py` became `gen_equiv.py` with
`run_equiv.py`; and `gen_areas2.py` was folded into `gen_areas.py`.  The
generated corpora, manifests, logs, and wall-clock sampling files from that run
were deliberately not copied.
