"""Measure native task, synchronization, socket and buffer operations."""

import argparse
import csv
import os
import random
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BINARY = ROOT / "target/bench-runtime/runtime"
SIZE = 16 * 1024 * 1024
BYTE_CASES = ("read-all", "read", "write", "append", "append-small")
CASES = {
    "join": 32768,
    "fanout": 65536,
    "parallel": 2048,
    "mutex": 65536,
    "contended": 32768,
    "ready": 2000000,
    "udp": 8192,
    "socket-ready": 8192,
    "http-small": 8192,
    "http": 2048,
    "length": 4096,
    "open": 2048,
    **dict.fromkeys(BYTE_CASES, SIZE),
}


def build():
    BINARY.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        ["cargo", "build", "--release", "--locked", "--bin", "some-lang"],
        cwd=ROOT,
        check=True,
        stdout=sys.stderr,
    )
    subprocess.run(
        [
            ROOT / "target/release/some-lang",
            "--std-root",
            ROOT / "std",
            "build",
            HERE / "main.lang",
            "-O2",
            "-o",
            BINARY,
        ],
        cwd=ROOT,
        check=True,
        stdout=sys.stderr,
    )
    return BINARY


def options():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", nargs="+", choices=CASES, default=list(CASES))
    parser.add_argument("--workers", type=int, nargs="+", default=[1, 2, 4, 8])
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument(
        "--baseline", type=Path, help="include a saved main.lang executable"
    )
    parser.add_argument(
        "--binary", type=Path, help="use a prebuilt main.lang executable"
    )
    args = parser.parse_args()
    if args.rounds < 1 or not all(1 <= n <= 256 for n in args.workers):
        parser.error("use at least one round and 1 to 256 workers")
    for path in (args.baseline, args.binary):
        if path and not (path.is_file() and os.access(path, os.X_OK)):
            parser.error(f"expected an executable at {path}")
    if args.baseline and args.baseline.resolve() == (args.binary or BINARY).resolve():
        parser.error("save the baseline at a separate path")
    return args


def measure(binary, case, workers, directory, expected):
    output = directory / "output.bin"
    if case == "write":
        output.unlink(missing_ok=True)
    result = subprocess.run(
        [binary, case, str(CASES[case])],
        cwd=directory,
        env={**os.environ, "SOME_WORKERS": str(workers), "SOME_SCHEDULER_STATS": "0"},
        stdout=subprocess.PIPE,
        check=True,
        timeout=60,
    )
    if case == "write" and output.read_bytes() != expected:
        raise RuntimeError(f"{binary} wrote incorrect data")
    elapsed = int(result.stdout)
    if elapsed <= 0:
        raise RuntimeError(f"{binary} reported an invalid time for {case}")
    return elapsed


def main():
    args = options()
    binaries = {}
    if args.baseline:
        binaries["baseline"] = args.baseline.resolve()
    binaries["current"] = args.binary.resolve() if args.binary else build()
    rng = random.Random(42)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow("case workers round build units elapsed_ns ns_per_unit".split())
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        pattern = bytes(range(251))
        if set(args.cases).intersection({"open", "length", "read", "read-all"}):
            data = (pattern * (SIZE // len(pattern) + 1))[:SIZE]
            (directory / "input.bin").write_bytes(data)
        block = (pattern * 5)[:1024]
        expected = block * (SIZE // len(block)) if "write" in args.cases else None
        for case in args.cases:
            units = CASES[case]
            samples = {(w, name): [] for w in args.workers for name in binaries}
            # Discard one full round to warm the filesystem and executable pages.
            for trial in range(args.rounds + 1):
                for workers, name in rng.sample(list(samples), len(samples)):
                    ns = measure(binaries[name], case, workers, directory, expected)
                    if trial:
                        samples[workers, name].append(ns / units)
                        writer.writerow(
                            (case, workers, trial, name, units, ns, f"{ns/units:.6f}")
                        )
                        sys.stdout.flush()
            unit = "byte" if case in BYTE_CASES else "op"
            for workers in args.workers:
                medians = [
                    f"{name} {statistics.median(samples[workers, name]):.3f}"
                    for name in binaries
                ]
                print(
                    f"{case:12} {workers:3} workers  ns/{unit}  ",
                    *medians,
                    file=sys.stderr,
                )


if __name__ == "__main__":
    main()
