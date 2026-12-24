"""Compare loopback relays with the same Go sender and receiver."""

import argparse
import csv
import math
import os
import random
import select
import statistics
import subprocess
import sys
from contextlib import ExitStack, contextmanager
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "target/bench-relay"
RELAYS = {
    "direct": [],
    "some-lang": [OUT / "some-relay"],
    "go": [OUT / "go-relay"],
    "rust": [OUT / "release/rust-relay"],
    "python": [sys.executable, HERE / "relay.py"],
}
CASES = {
    "stream": (16384, []),
    "echo": (1024, ["-echo"]),
    "tiny": (64, ["-echo"]),
    "tcp": (16384, ["-plain"]),
}


def build(relays):
    def run(*args):
        subprocess.run(args, cwd=ROOT, check=True)

    OUT.mkdir(parents=True, exist_ok=True)
    run("go", "build", "-o", OUT / "load", HERE / "load/main.go")
    if "go" in relays:
        run("go", "build", "-o", OUT / "go-relay", HERE / "relay.go")
    if "rust" in relays:
        run(
            "cargo",
            "build",
            "--release",
            "--locked",
            "--manifest-path",
            HERE / "Cargo.toml",
            "--target-dir",
            OUT,
        )
    if "some-lang" in relays:
        run("cargo", "build", "--release", "--locked", "--bin", "some-lang")
        run(
            ROOT / "target/release/some-lang",
            "--std-root",
            ROOT / "std",
            "build",
            HERE / "relay.lang",
            "-O2",
            "-o",
            OUT / "some-relay",
        )


@contextmanager
def process(command, **env):
    with subprocess.Popen(
        command,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
        env={**os.environ, **env},
    ) as child:
        try:
            if not select.select([child.stdout], [], [], 10)[0]:
                raise TimeoutError(f"{command[0]} did not start")
            port = child.stdout.readline().strip()
            if not port.isdecimal() or not 0 < int(port) <= 65535:
                raise RuntimeError(f"{command[0]} reported invalid port {port!r}")
            yield child, port
        finally:
            if child.poll() is None:
                child.kill()


def measure(args, case, count, name, workers):
    size, flags = CASES[case]
    command = [
        OUT / "load",
        "-connections",
        str(count),
        "-size",
        str(size),
        "-warmup",
        f"{args.warmup}s",
        "-duration",
        f"{args.duration}s",
        *flags,
    ]
    with ExitStack() as stack:
        load, port = stack.enter_context(process(command, GOMAXPROCS="6"))
        if name != "direct":
            workers = str(workers)
            relay, port = stack.enter_context(
                process(
                    [*RELAYS[name], port, str(count)],
                    SOME_WORKERS=workers,
                    TOKIO_WORKER_THREADS=workers,
                    GOMAXPROCS=workers,
                )
            )
        result, _ = load.communicate(port + "\n", timeout=args.warmup + args.duration + 30)
        if load.returncode:
            raise RuntimeError(f"load failed for {name}")
        if name != "direct" and relay.wait(timeout=10):
            raise RuntimeError(f"{name} relay failed")
    blocks, active = map(int, result.split())
    return blocks, active


def options():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--relays", nargs="+", choices=RELAYS, default=list(RELAYS))
    parser.add_argument("--baseline", type=Path, help="also run a previously built relay")
    parser.add_argument("--cases", nargs="+", choices=CASES, default=["stream", "echo"])
    parser.add_argument("--connections", nargs="+", type=int, default=[1, 16, 128])
    parser.add_argument("--workers", nargs="+", type=int, default=[2])
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--duration", type=float, default=3, help="seconds per sample")
    parser.add_argument("--warmup", type=float, default=1, help="seconds per sample")
    args = parser.parse_args()
    if min(args.connections) < 1 or args.rounds < 1:
        parser.error("connection and round counts must be positive")
    if not math.isfinite(args.warmup + args.duration) or args.duration <= 0 or args.warmup < 0:
        parser.error("use a positive duration and a nonnegative warm-up")
    if not all(1 <= n <= 256 for n in args.workers):
        parser.error("use 1 to 256 workers")
    if args.baseline:
        if not args.baseline.is_file() or not os.access(args.baseline, os.X_OK):
            parser.error("the baseline must be an executable relay")
        RELAYS["baseline"] = [args.baseline.resolve()]
        args.relays.insert(0, "baseline")
    return args


def compare(args, case, count, rng, writer):
    size, flags = CASES[case]
    echo = "-echo" in flags
    pools = {"direct": [None], "python": [1]}
    samples = {
        (name, workers): [] for name in args.relays for workers in pools.get(name, args.workers)
    }
    for trial in range(1, args.rounds + 1):
        for name, workers in rng.sample(list(samples), len(samples)):
            blocks, active = measure(args, case, count, name, workers)
            rate = blocks / args.duration
            gbps = rate * size * 8 / 1e9
            row = (
                case,
                count,
                trial,
                name,
                workers,
                args.warmup,
                args.duration,
                size,
                blocks,
                active,
                f"{rate:.2f}",
                f"{gbps:.6f}",
            )
            writer.writerow(row)
            sys.stdout.flush()
            if active != count:
                print(f"Warning: {case} {name} {trial}: {active}/{count} active", file=sys.stderr)
            samples[name, workers].append(rate if echo else gbps)

    unit = "echoes/s" if echo else "Gbit/s"
    print(f"{case} {count:3} ({unit})", end="", file=sys.stderr)
    for (name, workers), values in samples.items():
        label = f"{name}/{workers}" if workers else name
        print(f"  {label} {statistics.median(values):.2f}", end="", file=sys.stderr)
    print(file=sys.stderr)


def main():
    args = options()
    build(args.relays)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(
        "case connections round relay workers warmup_s duration_s "
        "block_bytes blocks active blocks_s gbps".split()
    )
    rng = random.Random(42)
    for case in args.cases:
        for count in args.connections:
            compare(args, case, count, rng, writer)


if __name__ == "__main__":
    main()
