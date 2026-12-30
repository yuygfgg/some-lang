"""Compare single-worker native list operations at optimization level 2."""

import argparse
import os
from pathlib import Path
import re
import shutil
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COMPILER = ROOT / "target/release/some-lang"
CC = os.environ.get("CC", "cc")
SIZES = (400, 800, 1600, 10000, 100000)
TRIALS = 9
PHASES = ("total", "append", "visit", "remove")


def build(directory):
    programs = {}

    def compile_program(name, *args):
        output = directory / name
        subprocess.run([*args, "-o", output], check=True)
        programs[name] = output

    for name, flags in (
        ("C-raw", []),
        ("C-local", ["-DLOCAL_RC"]),
        ("C-atomic", ["-DATOMIC_RC"]),
        ("C-packed", ["-DPACKED"]),
    ):
        compile_program(name, CC, "-O2", *flags, HERE / "benchmark.c")

    for name, flags in (
        ("Rust-std", []),
        ("Rust-Rc", ["--cfg", "rc_cell"]),
        ("Rust-Arc", ["--cfg", "arc_mutex"]),
    ):
        compile_program(name, "rustc", "--edition=2021", "-C", "opt-level=2",
                        *flags, HERE / "benchmark.rs")

    shutil.copy(HERE / "benchmark.lang", directory)
    wrapper = (HERE / "list.lang").read_text()
    for name, module in (("indexed", "indexed"), ("Shared", "shared_nodes")):
        shutil.copy(HERE / f"{module}.lang", directory)
        source, count = re.subn(
            r"^export import \./(?:indexed|shared_nodes);$",
            f"export import ./{module};",
            wrapper,
            flags=re.MULTILINE,
        )
        if count != 1:
            raise ValueError("Expected one list implementation in list.lang")
        (directory / "list.lang").write_text(source)
        compile_program(name, COMPILER, "build", "--std-root", ROOT / "std",
                        "-O2", directory / "benchmark.lang")
    return programs


def measure(binary, samples):
    output = subprocess.check_output(
        [binary], env={**os.environ, "SOME_WORKERS": "1"}, text=True
    )
    expected = [(n, trial) for n in SIZES for trial in range(TRIALS)]
    lines = output.removeprefix(
        "nodes trial elapsed_ns append_ns visit_ns remove_ns\n"
    ).splitlines()
    if len(lines) != len(expected):
        raise ValueError(f"Wrong number of trials in {binary.name}")
    for line, key in zip(lines, expected):
        n, trial, total, append, visit, remove = map(int, line.split())
        if ((n, trial) != key or total != append + visit + remove
                or min(append, visit, remove) < 0):
            raise ValueError(f"Invalid trial in {binary.name}: {line}")
        samples[n].append((total, append, visit, remove))


def compare(programs, passes):
    samples = {name: {n: [] for n in SIZES} for name in programs}
    order = list(programs)
    for _ in range(passes):
        for name in order:
            measure(programs[name], samples[name])
        # Vary which programs run first without timing any process startup.
        step = len(order) // 2
        order = order[step:] + order[:step]
    return {
        name: {n: [median(column) / n for column in zip(*rows)] for n, rows in runs.items()}
        for name, runs in samples.items()
    }


def report(results, passes):
    print(f"Median ns/node, {TRIALS * passes} trials per size, native -O2")
    print(f"{'nodes':>8}", *(f"{name:>9}" for name in results))
    for n in SIZES:
        print(f"{n:8}", *(f"{runs[n][0]:9.2f}" for runs in results.values()))

    n = SIZES[-1]
    print(f"\nPhase medians at {n} nodes (ns/node)")
    print(f"{'list':<12}", *(f"{phase:>9}" for phase in PHASES))
    for name, runs in results.items():
        print(f"{name:<12}", *(f"{time:9.2f}" for time in runs[n]))
    ratio = results["Shared"][n][0] / results["C-packed"][n][0]
    print(f"Shared / C-packed (total): {ratio:.2f}x")

    print(f"\nDifferences at {n} nodes (ns/node)")
    print(f"{'comparison':<22}", *(f"{phase:>9}" for phase in PHASES))
    for a, b in (
        ("C-local", "C-raw"),
        ("C-atomic", "C-local"),
        ("C-packed", "C-atomic"),
        ("Shared", "C-packed"),
        ("Rust-Arc", "Rust-Rc"),
    ):
        delta = [x - y for x, y in zip(results[a][n], results[b][n])]
        print(f"{a + ' - ' + b:<22}", *(f"{value:+9.2f}" for value in delta))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--passes", type=int, default=3, help="runs per executable (default 3)")
    args = parser.parse_args()
    if args.passes < 1:
        parser.error("--passes must be positive")
    with TemporaryDirectory() as tmp:
        results = compare(build(Path(tmp)), args.passes)
    report(results, args.passes)


if __name__ == "__main__":
    main()
