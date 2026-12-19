"""Compare native executables with overflow-checked C programs at -O2.

Run after cargo build --release. Pass --baseline PATH to include an older
some-lang compiler. Timings include process startup and output, exclude builds,
and use a single worker. Clang traps on signed and unsigned integer overflow.
The optimizer can remove checks it proves unnecessary.
"""

import argparse
import os
from pathlib import Path
import random
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
# -ftrapv covers signed arithmetic. Array lengths, capacities and allocation
# sizes use size_t, so check unsigned overflow too, without a sanitizer runtime.
C_FLAGS = (
    "-O2",
    "-ftrapv",
    "-fsanitize=unsigned-integer-overflow",
    "-fsanitize-trap=unsigned-integer-overflow",
)
CASES = {
    "scalar": (
        (ROOT / "tests/support/scalar_loop.lang").read_text(),
        """
        int64_t run(void) {
            int64_t x = 1;
            for (int64_t i = 0; i < 4000000; ++i) x = x * 48271 % 2147483647;
            return x;
        }
        """,
    ),
    "record": (
        """
        import /fmt/raw as out;
        struct Point { x: i64; y: i64; }
        fn step(p: Point, i: i64) -> Point {
            Point { x: (p.x + p.y) % 1000003, y: (p.x + i) % 1000003 }
        }
        fn main() -> void {
            let @p = Point { x: 1, y: 2 };
            for (i in 0..500000) { p = step(p, i); }
            out::write_i64(p.x);
        }
        """,
        """
        typedef struct { int64_t x, y; } Point;
        static Point step(Point p, int64_t i) {
            return (Point){(p.x + p.y) % 1000003, (p.x + i) % 1000003};
        }
        int64_t run(void) {
            Point p = {1, 2};
            for (int64_t i = 0; i < 500000; ++i) p = step(p, i);
            return p.x;
        }
        """,
    ),
    "array": (
        """
        import /fmt/raw as out;
        fn sum(xs: &[i64]) -> i64 {
            let @s = 0;
            for (x in xs) { s += *x; }
            s
        }
        fn main() -> void {
            let @a = array::<i64>();
            for (i in 0..200000) { push(&mut a, i); }
            let @s = 0;
            for (i in 0..10) { s += sum(&a[..]); }
            out::write_i64(s);
        }
        """,
        """
        static int64_t sum(const int64_t *xs, size_t n) {
            int64_t s = 0;
            for (size_t i = 0; i < n; ++i) s += xs[i];
            return s;
        }
        int64_t run(void) {
            int64_t *a = NULL, s = 0;
            size_t n = 0, cap = 0;
            for (int64_t i = 0; i < 200000; ++i) {
                if (n == cap) {
                    cap = cap ? cap * 2 : 1;
                    a = realloc(a, cap * sizeof(*a));
                    if (!a) abort();
                }
                a[n++] = i;
            }
            for (int64_t i = 0; i < 10; ++i) s += sum(a, n);
            free(a);
            return s;
        }
        """,
    ),
    "mut_slice": (
        """
        import /fmt/raw as out;
        fn update(xs: &mut [i64]) -> void {
            for (x in &mut xs[..]) { *x = *x * 48271 % 2147483647; }
        }
        fn main() -> void {
            let @a = [1, 2, 3, 4];
            for (i in 0..500000) { update(&mut a[..]); }
            out::write_i64(a[0] + a[1] + a[2] + a[3]);
        }
        """,
        """
        static void update(int64_t *xs, size_t n) {
            for (size_t i = 0; i < n; ++i) xs[i] = xs[i] * 48271 % 2147483647;
        }
        int64_t run(void) {
            int64_t a[] = {1, 2, 3, 4};
            for (int64_t i = 0; i < 500000; ++i) update(a, 4);
            return a[0] + a[1] + a[2] + a[3];
        }
        """,
    ),
}


def measure(directory, compilers, clang, rounds, source, c_source):
    (directory / "main.lang").write_text(source)
    (directory / "main.c").write_text(
        "#include <inttypes.h>\n#include <stdio.h>\n#include <stdlib.h>\n"
        + c_source + '\nint main(void) { printf("%" PRId64, run()); }\n'
    )
    # Compare code generation with identical library sources on both compilers.
    for name, compiler in compilers.items():
        subprocess.run(
            [compiler, "--std-root", ROOT / "std", "build", "main.lang", "-O2", "-o", name],
            cwd=directory,
            check=True,
        )
    subprocess.run([clang, *C_FLAGS, "main.c", "-o", "c_checked"], cwd=directory, check=True)
    env = dict(os.environ, SOME_WORKERS="1")
    timings = {name: [] for name in [*compilers, "c_checked"]}
    order = list(timings)
    shuffle = random.Random(1).shuffle
    expected = subprocess.check_output([directory / "c_checked"], env=env)
    for iteration in range(rounds + 1):
        shuffle(order)
        for name in order:
            start = time.perf_counter_ns()
            result = subprocess.check_output([directory / name], env=env)
            elapsed = time.perf_counter_ns() - start
            if result != expected:
                raise ValueError(f"{name} produced {result!r}, expected {expected!r}")
            if iteration:
                timings[name].append(elapsed / 1e6)
    return [statistics.median(samples) for samples in timings.values()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/some-lang")
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--rounds", type=int, default=15)
    options = parser.parse_args()
    if options.rounds < 1:
        parser.error("--rounds must be positive")
    compilers = {}
    if options.baseline:
        compilers["baseline"] = options.baseline.resolve()
    compilers["native"] = options.compiler.resolve()
    print("median ms", *compilers, "c_checked", sep="\t")
    with tempfile.TemporaryDirectory(prefix="some-bench-") as tmp:
        for name, programs in CASES.items():
            times = measure(Path(tmp), compilers, options.clang, options.rounds, *programs)
            print(name.ljust(9), *(f"{t:.3f}" for t in times), sep="\t")


if __name__ == "__main__":
    main()
