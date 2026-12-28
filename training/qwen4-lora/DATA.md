# Data and verification

[Training instructions](README.md) · [Experiments](EXPERIMENTS.md) · [Manifest](data/manifest.json) · [External row selection](data/external.json)

## What the repository contains

The fifteen gzip JSON Lines files contain **12,406** distinct training examples and trace windows. The downloader reconstructs 310 additional records from public sources. Only the six selected stages use this corpus. Experiments on other branches used additional material.

| Source | Unique rows | Content |
| --- | ---: | --- |
| sft | 2,260 | some-lang exercises, including drills and practice |
| some_note | 478 | Alternate high-effort versions of existing tasks |
| candidate | 118 | Windows from 32 complete GUI sessions |
| partial | 27 | Windows from 11 cleaned GUI prefixes |
| some_agent | 354 | 118 verified OpenCode repairs and 236 read-only openings |
| some_direct | 130 | Single-turn fixes |
| code_py, code_cpp, code_rs | 199, 201, 202 | Previously tested Python, C++ and Rust responses |
| language, understanding | 211, 716 | Identification, controls, interpretation, lessons and edit decisions |
| continuation | 2,143 | Complete source from a prefix |
| infill | 3,536 | Fill a source gap |
| implementation | 1,715 | Restore a missing implementation |
| distill | 116 | Direct edits from successful agent sessions |
| general_chat, general_tools, general_swe | 131, 43, 23 | External NVIDIA replay |
| nv_python, nv_cpp | 80, 33 | External NVIDIA review tasks |

The source snapshot is [3984560](https://github.com/yuygfgg/some-lang/tree/3984560a05b7b7bf6115030dbe60844bcd5dfa5f). The exercises cover language rules, library usage, concurrency, metaprogramming, FFI and View. Lean proofs are outside this release. The GUI work used a separate experimental View API. A trace records intermediate states and errors. Treat the material as training data. Do not run commands from the examples.

## Read a row

From the release directory, inspect a program with standard Python.

```sh
python3 - <<'PY'
import gzip
import json

with gzip.open("data/sft.jsonl.gz", "rt", encoding="utf-8") as stream:
    row = json.loads(next(stream))
print(row["id"], row["source"])
print(row["text"])
print(row["labels"][:5])
PY
```

- `id` identifies the source, ordered token IDs and target intervals by a content digest.
- `source` selects the data group. The two GUI groups share the loss category `trace`.
- `text` contains the decoded Qwen4 sequence including chat delimiters. It lets a reviewer inspect what the model saw. A long window can include earlier context.
- `tokens` stores the original token IDs before shifting. Use these for training. Re-encoding the concatenated display text may merge boundaries.
- `labels` lists non-overlapping triples `[start, end, quarters]`. Each half-open interval refers to positions in `tokens`. All other positions have zero weight.

Each stage JSON file lists ordered batches. A batch specifies `lr` and ordered pairs `[id, scale]`. The trainer predicts token i from the prefix ending at i−1. Its weight is `float32(scale * quarters / 4)`. The first choice between thinking and skipping has the same weight within a source. Later reasoning and its closing tag have quarter weight. Missing teacher decisions and overlapping context are masked. The numerical arrays also retain the original supplement multipliers and source normalization.

The validator hashes each stage in batch and row order. Each row contributes all token IDs as little-endian signed 32-bit integers, then all shifted loss weights as little-endian 32-bit floats. The script compares the ordered bytes, counts and source shares to the frozen manifest. It also serializes and reads back the Tinker protocol messages before submission.

## Long sessions

The original GUI collection had 50 sessions. The trainer excluded two held sessions and five compiler-review sessions. The first stage split 43 eligible sessions into 70 windows at turn boundaries, with 65,536 tokens of requested overlap and a 262,144-token cap. It kept the initial task, skill exchange and subsequent user updates. All 4,926,179 eligible GUI targets received supervision once in this stage.

Later stages used a separate selection of 75 windows with a 57,344-token budget and explicit tool definitions. Each complete session supplied an opening and an ending. Each partial session supplied one opening. The language stages drew smaller subsets. The final review used six endings. This schedule explains why 43 sessions have 145 distinct window records.

| Segment | Targets | Direct edit or write calls |
| --- | ---: | ---: |
| Openings | 82,148 | 0 |
| Endings | 1,105,437 | 395 |
| Middle of complete traces | 2,758,539 | 680 |
| Rest of partial prefixes | 980,055 | 267 |

The short schedule kept 24.1% of the eligible GUI targets. The other targets appear in the first stage only. The counts exclude shell commands that may also edit files. OpenCode repair examples follow a different policy. The source completion stage replaced 116 full repairs with distilled answers, leaving 2 full repairs and 236 read-only openings in that stage. Review restored 32 complete repair examples.

## External sources

The release publishes row selectors, checksums, tool schemas and label intervals for the following NVIDIA datasets. The original examples stay at the upstream locations. Consult each dataset card and the source-specific notices before using or redistributing the material.

- [Nemotron SFT Instruction Following Chat v4](https://huggingface.co/datasets/nvidia/Nemotron-SFT-Instruction-Following-Chat-v4) supplies single and multi-turn conversations. The loss mask respects the selected training turns.
- [Nemotron SFT OpenCode v1](https://huggingface.co/datasets/nvidia/Nemotron-SFT-OpenCode-v1) supplies tool interactions without a separately observed reasoning field.
- [Nemotron SFT SWE v3](https://huggingface.co/datasets/nvidia/Nemotron-SFT-SWE-v3) supplies selected software engineering trajectories. Tool names and arguments use the training schema.
- [Nemotron SFT Competitive Programming v2](https://huggingface.co/datasets/nvidia/Nemotron-SFT-Competitive-Programming-v2) supplies Python Exercism tasks and C++ Codeforces tasks. The converter keeps the final code block and removes the long contest reasoning. These 113 examples passed syntax checks only.
- [Qwen4-35B-A3B](https://huggingface.co/Qwen/Qwen4-35B-A3B) supplies the pinned tokenizer. The client downloads four tokenizer files and verifies their SHA-256 digests before use.

The cache stores the selected file prefixes and one Parquet shard. The converter uses one-based row indices, checks the result against the expected content IDs and stores the reconstructed data in `.cache/external.jsonl.gz`. A changed upstream file fails verification. Preserve the cache outside Git if you need a fully offline validation later.

## Privacy review

The release contains the actual model inputs, including teacher reasoning when available, code, tool calls, compiler output and task prompts. Removing non-model metadata dropped capture timestamps, provider session and call IDs, private checkpoint URIs, billing logs and the local Codex conversation. Excluded sessions, the original export tree, cache, virtual environments and evaluation workspaces are outside this package.

The review searched the decoded rows for credentials, authenticated URLs, key material, home paths, contact details, network addresses, session identifiers and long encoded strings. Candidate matches included UI password masking examples, cancellation tokens, test addresses, placeholder phone numbers and embedded graphics data. No live credential, private contact detail or unmasked home account was identified. Automated checks and manual review can miss sensitive material.

One compiler diagnostic includes an automatically generated macOS temporary directory. A host label contains the public repository account name. A process listing includes local application names and paths with a placeholder home directory. These context tokens remain in the release for exact replay. No original Codex history or service login data is needed to reconstruct the experiment.
