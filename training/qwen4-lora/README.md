# some-lang on Qwen4-35B-A3B

This research release reconstructs the **review step 16** LoRA from the original post-trained Qwen4 model. Step 8 is also available during the last stage. The package contains the training examples, the exact batch schedule and a Tinker client. It contains no private sampler weights.

[Experiments and results](EXPERIMENTS.md) · [Data, provenance and privacy](DATA.md) · [Run ledger](experiments.json) · [Corpus manifest](data/manifest.json)

## Quick start

Use Python 3.12 on Linux or macOS. Start at the repository root. The script uses a local CPU for data preparation. Tinker runs the model. No local model weights, GPU, some-lang compiler or original experiment directories are required.

1. Set up an isolated environment.

   ```sh
   cd training/qwen4-lora
   python3.12 -m venv .venv
   .venv/bin/python -m pip install -r requirements.txt
   ```

2. Download the public dependencies and verify all requests.

   ```sh
   .venv/bin/python train.py
   ```

   This command does not start training or contact Tinker. The first run downloads about 215 MB of pinned tokenizer files and NVIDIA excerpts from Hugging Face. The script checks file hashes before it imports the pinned tokenizer code. The tokenizer runs locally. The converter reads the selected examples as data. It never runs the programs or shell commands inside them.

   Expect **12,716 unique rows, 51,530,047 input tokens, 17,169,433 supervised tokens and 278 updates**. The validator reconstructs all 24,022 row uses, including replay. It checks the token order, float32 weights, next-token shift, learning rates and serialization. It stops on a mismatch. For an offline repeat, use `.venv/bin/python train.py --offline`. The local cache lives in `.cache/` unless you set `--cache PATH`.

3. Sign in to your own Tinker account if you want to train.

   ```sh
   .venv/bin/tinker auth login
   ```

   The SDK also accepts the `TINKER_API_KEY` environment variable. Keep account credentials outside Git. The account needs access to both Qwen4 training context sizes and enough room for seven rank 32 samplers. These samplers used about 14.6 GiB in the original setup. The selected updates cost approximately USD 39.10 at the rates recorded during the experiment. Check [Tinker pricing](https://thinkingmachines.ai/tinker/pricing/) before submitting. Storage, retries and evaluation are separate.

4. Submit the paid run.

   ```sh
   .venv/bin/python train.py --submit
   ```

   The script verifies the complete plan before the first paid request. It sends the training tokens to Tinker. It does not upload the original transcripts, directory tree or environment. Each stage uses a fresh optimizer. Stages after the first load the previous sampler from your own run. The trainer prints the run URL and writes local receipts in `.runs/v1/`.

5. Read the two review sampler paths.

   ```sh
   cat .runs/v1/review/sample-0008.json
   cat .runs/v1/review/sampler.json
   ```

   The first file selects review step 8. The second selects step 16. Both are Tinker sampler paths. The underlying service controls retention and access.

## Selected training path

| Stage | Original run | Updates used | LR schedule length | Peak LR | Inputs | Targets |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Foundation | Q15 | 70 | 70 | 0.00010 | 20,763,022 | 7,065,289 |
| Practice | Q16, epoch 1 | 78 | 156 | 0.00024 | 11,160,947 | 3,650,828 |
| Language | Q23 | 24 | 24 | 0.00009 | 3,803,033 | 1,249,640 |
| Concepts | Q24 | 12 | 12 | 0.00008 | 1,755,198 | 623,332 |
| Completion | Q25 | 78 | 78 | 0.00008 | 11,886,419 | 3,710,021 |
| Review | Q27 | 16 | 16 | 0.00005 | 2,161,428 | 870,323 |

Q16 stopped contributing to this branch at step 78. The original job ran a second epoch on a separate branch. Replaying its first epoch requires the first 78 rates of a 156-step schedule. The trainer uses those rates exactly. The language and concepts stages together account for the earlier name “step 36”.

The initial adapter uses rank 32, seed 42 and trains attention, MLP and unembedding parameters. The remaining stage seeds have already determined the saved batch orders. The initial 262,144-token model and the later 65,536-token training model use the same Qwen4 weights. The manifest records the exact service model names.

## Restarting a run

Use the same command and run directory to reuse completed stages. The script checks the recorded parent and manifest before proceeding. A sampler saves model weights only. A failed partial stage cannot restore optimizer state. Inspect the logs, then add `--retry-stage NAME` to restart that stage from its original parent. This incurs another charge for that stage. The script preserves the prior attempt in a separate directory. Use a new `--run-dir PATH` for an independent experiment.

## Reproducibility boundary

The original pipeline was rerun locally against the historical plans and per-example logs. The public package freezes the resulting inputs and targets. Its offline tests verify their identity without relying on an author's machine or model ID. Run `.venv/bin/python -m unittest -q test_train` to test the handoff and restart behavior with fake clients.

This package reproduces the training requests. Changes to the hosted model, optimizer defaults, backend arithmetic or service availability can affect results. The release verification did not pay for a second full training run. The historical scores are observations from one training path. They are not guaranteed scores for another run.
