"""Verify or train the six-stage some-lang LoRA with the original batch order."""

import argparse
from collections import Counter
import json
import math
from pathlib import Path

import numpy as np
import tinker
from tinker import types

from corpus import DATA, prepare
from sources import CACHE, ROOT, checksum, restore


def datums(rows, batch):
    for key, scale in batch["rows"]:
        row = rows[key]
        yield tinker.Datum(
            model_input=tinker.ModelInput.from_ints(row.tokens[:-1].tolist()),
            loss_fn_inputs={
                "target_tokens": row.tokens[1:],
                "weights": row.weights(scale),
            },
        )


def verify_requests(rows, plan):
    """Serialize each batch offline and check the actual next-token alignment."""
    from tinker.proto.request_conv import forward_backward_request_to_proto

    for stage, batches in plan:
        for step, batch in enumerate(batches, 1):
            request = types.ForwardBackwardRequest(
                model_id="offline",
                seq_id=2 * step - 1,
                forward_backward_input=types.ForwardBackwardInput(
                    data=list(datums(rows, batch)), loss_fn="cross_entropy"
                ),
            )
            proto = forward_backward_request_to_proto(request)
            parsed = type(proto).FromString(proto.SerializeToString())
            for (key, scale), item in zip(batch["rows"], parsed.data, strict=True):
                row = rows[key]
                inputs = np.frombuffer(
                    item.model_input[0].encoded_text.tokens, np.int32
                )
                targets = np.frombuffer(
                    item.loss_fn_inputs["target_tokens"].dense, np.int64
                )
                weights = np.frombuffer(
                    item.loss_fn_inputs["weights"].dense, np.float32
                )
                if not (
                    np.array_equal(inputs, row.tokens[:-1])
                    and np.array_equal(targets, row.tokens[1:])
                    and np.array_equal(weights, row.weights(scale))
                ):
                    raise ValueError(f"Serialization changed {key}")
            types.OptimStepRequest(
                model_id="offline",
                seq_id=2 * step,
                optim_params=types.AdamParams(learning_rate=batch["lr"]),
            ).model_dump_json()
        print("Verified", stage["name"], len(batches), "updates", flush=True)


def save(path, value):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)


def train_stage(rows, stage, batches, parent, path):
    """Initialize a fresh optimizer. Load only the previous adapter weights."""
    name = stage["name"]
    with tinker.ServiceClient(display_name="some-lang-" + name) as service:
        if parent is None:
            client = service.create_lora_training_client(
                base_model=stage["model"],
                rank=stage["rank"],
                seed=stage["seed"],
                train_attn=True,
                train_mlp=True,
                train_unembed=True,
            ).result()
        else:
            client = service.create_training_client_from_state(
                parent, base_model=stage["model"]
            ).result()
        print(client.get_console_url(), flush=True)
        for i, batch in enumerate(batches, 1):
            fwd = client.forward_backward(
                list(datums(rows, batch)), loss_fn="cross_entropy"
            )
            update = client.optim_step(types.AdamParams(learning_rate=batch["lr"]))
            result = fwd.result()
            update.result()
            mass = sum(
                rows[k].weights(w).sum(dtype=np.float64) for k, w in batch["rows"]
            )
            loss = float(result.metrics["loss:sum"] / mass)
            if not math.isfinite(loss):
                raise ValueError(f"Non-finite loss at {name} step {i}")
            print(f"{name} {i}/{len(batches)} loss={loss:.5f}", flush=True)
            with (path / "steps.jsonl").open("a", encoding="utf-8") as stream:
                print(
                    json.dumps({"step": i, "lr": batch["lr"], "loss": loss}),
                    file=stream,
                )
            if name == "review" and i == 8:
                mid = client.save_weights_for_sampler("sample-0008").result()
                save(path / "sample-0008.json", {"path": mid.path})
        return client.save_weights_for_sampler("final").result().path


def train(rows, plan, directory, retry):
    directory.mkdir(parents=True, exist_ok=True, mode=0o700)
    parent = None
    digest = checksum(DATA / "manifest.json")
    for stage, batches in plan:
        path = directory / stage["name"]
        checkpoint = path / "sampler.json"
        identity = {"manifest": digest, "parent": parent, "stage": stage["name"]}
        if checkpoint.exists():
            state = json.loads(checkpoint.read_text())
            if any(state[k] != v for k, v in identity.items()):
                raise ValueError(f"Checkpoint belongs to another curriculum: {path}")
            parent = state["path"]
            print("Reusing", stage["name"], flush=True)
            continue
        if path.exists():
            if retry != stage["name"]:
                raise SystemExit(
                    f"Incomplete stage {path}. Use --retry-stage {stage['name']} to pay for a fresh pass."
                )
            # Never overwrite a partial attempt or its intermediate weights.
            from time import time_ns

            path.rename(path.with_name(path.name + "-incomplete-" + str(time_ns())))
        path.mkdir(mode=0o700)
        save(path / "start.json", identity)
        parent = train_stage(rows, stage, batches, parent, path)
        save(checkpoint, dict(identity, path=parent))
        print("Sampler", parent, flush=True)
    return parent


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=CACHE)
    p.add_argument(
        "--offline",
        action="store_true",
        help="Forbid downloading missing data. Requires the cache.",
    )
    p.add_argument(
        "--submit",
        action="store_true",
        help="Start paid Tinker training after validation.",
    )
    p.add_argument("--run-dir", type=Path, default=ROOT / ".runs" / "v1")
    p.add_argument(
        "--retry-stage", help="Explicitly restart one incomplete stage from its parent."
    )
    args = p.parse_args()
    if args.offline and args.submit:
        p.error("--offline is a local check")
    if args.retry_stage and not args.submit:
        p.error("--retry-stage requires --submit")
    cache = args.cache.resolve()
    external = cache / "external.jsonl.gz"
    if not external.is_file():
        external = restore(cache, args.offline)
    rows, plan = prepare(external)
    totals = sum((Counter(s["totals"]) for s, _ in plan), Counter())
    print(
        f"{len(rows):,} unique records, {totals['inputs']:,} inputs, {totals['targets']:,} targets",
        flush=True,
    )
    verify_requests(rows, plan)
    print(f"Verified {sum(len(b) for _,b in plan)} updates.")
    if not args.submit:
        print("Offline request verification complete. No training request sent.")
        return
    # Prevent simultaneous submissions into a single run directory.
    import fcntl

    args.run_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    with (args.run_dir / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        train(rows, plan, args.run_dir, args.retry_stage)


if __name__ == "__main__":
    main()
