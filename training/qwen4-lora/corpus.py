"""Read the frozen six-stage curriculum. Verify every update before training."""

from collections import Counter
from dataclasses import dataclass
import gzip
from hashlib import sha256
import json
import math
from pathlib import Path

import numpy as np

from sources import checksum

DATA = Path(__file__).resolve().parent / "data"
NAMES = ("foundation", "practice", "language", "concepts", "completion", "review")


def manifest():
    spec = json.loads((DATA / "manifest.json").read_bytes())
    if spec["format"] != 1 or tuple(s["name"] for s in spec["stages"]) != NAMES:
        raise ValueError("Unexpected curriculum")
    return spec


def checked(name):
    path = DATA / name
    if checksum(path) != manifest()["files"][name]:
        raise ValueError(f"File checksum mismatch: {name}")
    return path


def read_lock(name):
    return json.loads(checked(name).read_bytes())


def identifier(source, tokens, labels):
    h = sha256(source.encode())
    h.update(np.asarray(tokens, dtype="<i4").tobytes())
    h.update(json.dumps(labels).encode())
    return h.hexdigest()[:24]


@dataclass(frozen=True)
class Example:
    source: str
    tokens: np.ndarray
    labels: list

    def weights(self, scale):
        if not math.isfinite(scale) or scale <= 0:
            raise ValueError("Expected a positive loss coefficient")
        result = np.zeros(len(self.tokens) - 1, dtype="<f4")
        for start, end, quarters in self.labels:
            result[start - 1 : end - 1] = scale * quarters / 4
        return result


def load(external):
    spec = manifest()
    files = [checked(k) for k in spec["files"] if k.endswith(".jsonl.gz")]
    rows = {}
    for path in [*files, external]:
        with gzip.open(path, "rb") as stream:
            for line in stream:
                row = json.loads(line)
                key = row["id"]
                tokens = np.asarray(row["tokens"], dtype="<i4")
                source, labels = row["source"], row["labels"]
                if key in rows or identifier(source, tokens, labels) != key:
                    raise ValueError(f"Duplicate or altered record {key}")
                if (
                    tokens.ndim != 1
                    or len(tokens) < 2
                    or tokens.min() < 0
                    or tokens.max() >= 248320
                ):
                    raise ValueError(f"Invalid Qwen4 token IDs in {key}")
                prev = 1
                for a, b, q in labels:
                    if not prev <= a < b <= len(tokens) or q not in (1, 4):
                        raise ValueError(f"Invalid label interval in {key}")
                    prev = b
                if not labels:
                    raise ValueError(f"No targets in {key}")
                rows[key] = Example(source, tokens, labels)
    if Counter(x.source for x in rows.values()) != spec["rows"]:
        raise ValueError("Unexpected counts by source")
    return rows


def validate(stage, batches, rows):
    """Check exact ordered token and float32 label bytes, including overlap masks."""
    digest = sha256()
    mass, totals, seen = Counter(), Counter(), set()
    limit = 262144 if stage["name"] == "foundation" else 65536
    if len(batches) != stage["steps"] or stage["rank"] != 32:
        raise ValueError("Training schedule changed")
    total = stage["schedule_steps"]
    warmup = max(1, round(0.05 * total))
    for i, batch in enumerate(batches, 1):
        lr = stage["lr_peak"] * min(i / warmup, (total + 1 - i) / (total + 1 - warmup))
        if lr != batch["lr"] or not batch["rows"]:
            raise ValueError(f"Batch or learning rate changed at update {i}")
        for key, scale in batch["rows"]:
            row = rows[key]
            if key in seen or len(row.tokens) > limit:
                raise ValueError(f"Duplicate example or sequence too long: {key}")
            seen.add(key)
            weights = row.weights(scale)
            digest.update(row.tokens.tobytes())
            digest.update(weights.tobytes())
            totals.update(
                rows=1, inputs=len(weights), targets=int(np.count_nonzero(weights))
            )
            source = "trace" if row.source in ("candidate", "partial") else row.source
            mass[source] += float(weights.sum(dtype=np.float64))
    if digest.hexdigest() != stage["sha256"] or totals != stage["totals"]:
        raise ValueError(f"Input or target mismatch in {stage['name']}")
    if mass.keys() != stage["shares"].keys() or any(
        not math.isclose(mass[k] / len(batches), v, rel_tol=1e-6)
        for k, v in stage["shares"].items()
    ):
        raise ValueError("Loss weights changed")
    return seen


def prepare(external):
    rows = load(external)
    plan = []
    used = set()
    for stage in manifest()["stages"]:
        batches = read_lock(stage["name"] + ".json")
        used.update(validate(stage, batches, rows))
        plan.append((stage, batches))
    if used != rows.keys():
        raise ValueError("The corpus contains unused examples")
    return rows, plan
