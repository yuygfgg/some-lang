#!/usr/bin/env python3
"""Compare ownership decisions and reported counterexamples with a finite model."""

from __future__ import annotations

import random
import re
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import chain, combinations, islice, product
from pathlib import Path

import harness


@dataclass
class Case:
    group: str
    source: str
    conflicts: set[tuple[int, ...]]

    def explains_error(self, stderr: str) -> bool:
        for line in stderr.splitlines():
            if "possible counterexample" not in line:
                continue
            values = dict(re.findall(r"\b([ijn]) = (-?\d+)", line))
            if self.group == "release" and "n" in values:
                # All release conditions give the same result for every n >= 2.
                return (min(2, int(values["n"])),) in self.conflicts
            if "i" in values and "j" in values:
                return (int(values["i"]), int(values["j"])) in self.conflicts
        return False


def path_cases(seed: int, exhaustive: bool):
    domain = set(product(range(4), repeat=2))
    comparisons = {
        "i == 0": lambda i, j: i == 0,
        "i == 1": lambda i, j: i == 1,
        "i == 2": lambda i, j: i == 2,
        "i == 3": lambda i, j: i == 3,
        "i >= 3": lambda i, j: i >= 3,
        "j == 0": lambda i, j: j == 0,
        "j > 1": lambda i, j: j > 1,
        "i == j": lambda i, j: i == j,
        "i != j": lambda i, j: i != j,
        "i < j": lambda i, j: i < j,
        "i > j": lambda i, j: i > j,
        "i <= j": lambda i, j: i <= j,
        "i >= j": lambda i, j: i >= j,
        "i + j < 3": lambda i, j: i + j < 3,
        "i + j > 3": lambda i, j: i + j > 3,
        "i + j == 3": lambda i, j: i + j == 3,
        "j == 2": lambda i, j: j == 2,
        "i >= 1": lambda i, j: i >= 1,
        "i + j < 6": lambda i, j: i + j < 6,
        "i + 1 == j": lambda i, j: i + 1 == j,
        "j + 1 >= i": lambda i, j: j + 1 >= i,
    }
    tests = {
        name: comparisons[name]
        for name in [
            "i == j",
            "i != j",
            "i <= j",
            "i > j",
            "i == 0",
            "j == 0",
            "i + j < 3",
        ]
    }
    tests.update(
        {
            "i < 2": lambda i, j: i < 2,
            "j >= 2": lambda i, j: j >= 2,
            "i + j >= 3": lambda i, j: i + j >= 3,
            "i < j && i != 1": lambda i, j: i < j and i != 1,
            "i >= j || i == 1": lambda i, j: i >= j or i == 1,
            "i == j || i == 2": lambda i, j: i == j or i == 2,
            "i != j && i != 2": lambda i, j: i != j and i != 2,
            "i > 3": lambda i, j: i > 3,
            "j < 4": lambda i, j: j < 4,
        }
    )
    guards = {expr: {p for p in domain if test(*p)} for expr, test in tests.items()}

    def case(group, body, conflicts):
        # Run every safe input or pass one actual conflicting pair to the program.
        inputs = [min(conflicts)] if conflicts else sorted(domain)
        calls = " ".join(f"f({i}, {j});" for i, j in inputs)
        source = f"""fn f(i: usize, j: usize) -> void {{
    if (i >= 4 || j >= 4) {{ return; }}
    {body}
}}
fn main() -> void {{ {calls} }}
"""
        return Case(group, source, conflicts)

    for (a, left), (b, right) in product(guards.items(), repeat=2):
        yield case(
            "init",
            f"let @x: i64; if ({a}) {{ x = 2; }} if ({b}) {{ x = 5; }} let _ = x;",
            domain - (left | right),
        )
        yield case(
            "borrow",
            f"let @x = 1; let r = &x; if ({a}) {{ x = 2; }} if ({b}) {{ let _ = *r; }}",
            left & right,
        )

    for guard, inputs in guards.items():
        for a, b, indices in [
            ("i", "j", lambda i, j: (i, j)),
            ("i + 1", "j", lambda i, j: (i + 1, j)),
            ("i + j", "j + 1", lambda i, j: (i + j, j + 1)),
        ]:
            start = f"let @a = [1, 2, 3, 4, 5, 6, 7]; if ({guard}) {{ "
            pairs = {p: indices(*p) for p in inputs}
            yield case(
                "index",
                start + f"let x = &mut a[{a}]; let y = &mut a[{b}]; *x += *y; }}",
                {p for p, (x, y) in pairs.items() if x == y},
            )
            yield case(
                "slice",
                start
                + f"let x = &mut a[..{a}]; let y = &mut a[{b}..]; drop x; drop y; }}",
                {p for p, (x, y) in pairs.items() if x > y},
            )

    covered = {
        expr: {p for p in domain if test(*p)} for expr, test in comparisons.items()
    }
    rng = random.Random(seed)
    for width, count in [(3, 450), (4, 450), (5, 300)]:
        sequences = combinations(covered, width)
        if not exhaustive:
            sequences = rng.sample(list(sequences), count)
        for sequence in sequences:
            assignments = " ".join(
                f"if ({expr}) {{ x = {index}; }}" for index, expr in enumerate(sequence)
            )
            yield case(
                f"guards{width}",
                f"let @x: i64; {assignments} let _ = x;",
                domain.difference(*(covered[expr] for expr in sequence)),
            )


def release_cases():
    owners = [
        ("i64", "1", "x"),
        ("(i64, i64)", "(1, 2)", "x.0"),
        ("((i64, i64), i64)", "((1, 2), 3)", "x.0.0"),
        ("S", "S { a: 1, b: 2 }", "x.a"),
        ("Array<i64>", "[1, 2]", "x[0]"),
        ("Box<i64>", "boxed(1)", "*x"),
    ]
    # A loan exists exactly when n > 0. Keep representatives of each positive
    # input class that also executes the drop or assignment.
    guards = {
        "": {(1,), (2,)},
        "n <= 0": set(),
        "n <= 1": {(1,)},
        "n > 0": {(1,), (2,)},
        "n == 0": set(),
    }
    for (ty, value, target), mode, ready in product(
        owners, ["&", "&mut "], [True, False]
    ):
        declaration = f"let @x: {ty}" + (f" = {value};" if ready else ";")
        initialize = "" if ready else f"x = {value}; "
        ref, borrow = mode + "i64", mode + target
        holders = [
            (ref, borrow),
            (f"({ref}, i64)", f"({borrow}, 1)"),
            (f"Option<{ref}>", f"Option::Some({borrow})"),
        ]
        for (holder, expr), action, guard in product(
            holders, ["drop x;", f"x = {value};"], guards
        ):
            operation = f"if ({guard}) {{ {action} }}" if guard else action
            source = f"""struct S {{ a: i64; b: i64; }}
fn f(n: i64) -> void {{
    {declaration}
    let @r: {holder};
    if (n > 0) {{ {initialize}r = {expr}; }}
    {operation}
    drop r;
}}
fn main() -> void {{ f(1); f(0); f(-1); f(2); }}
"""
            yield Case("release", source, guards[guard])


def main() -> int:
    parser = harness.make_parser(__doc__, seed=3061)
    parser.add_argument(
        "--exhaustive",
        action="store_true",
        help="try every set of three to five comparisons",
    )
    args = harness.resolve_common(parser.parse_args(), "some-lang-paths")
    harness.require_binary(args.binary)
    cases = islice(
        chain(path_cases(args.seed, args.exhaustive), release_cases()),
        args.limit or None,
    )
    print(f"Failures and results in {args.out}", flush=True)

    def check(item):
        number, case = item
        name = f"{number:04}_{case.group}.lang"
        with tempfile.TemporaryDirectory(dir=args.out) as work:
            path = Path(work) / name
            path.write_text(case.source, encoding="utf-8")
            result = harness.run_program(args.binary, path, args.timeout)
        stderr = result["err"].decode("utf-8", "replace")
        if result["rc"] == harness.EXIT_SUCCESS:
            kind = "accepted_conflict" if case.conflicts else "valid"
        elif result["rc"] == harness.EXIT_SOURCE_REJECTED and "error[C0" in stderr:
            if not case.conflicts:
                kind = "false_rejection"
            else:
                kind = "rejected" if case.explains_error(stderr) else "invalid_witness"
        else:
            kind = harness.exit_class(result)
        if kind not in ("valid", "rejected"):
            (args.out / name).write_text(case.source, encoding="utf-8")
            return kind, {"file": name, "kind": kind, "stderr": stderr}
        return kind, None

    counts = Counter()
    failures = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for kind, failure in pool.map(check, enumerate(cases)):
            counts[kind] += 1
            if failure is not None:
                failures.append(failure)
    harness.write_json(
        args.out / "paths.json", {"counts": counts, "failures": failures}
    )
    print(f"{sum(counts.values())} programs, {len(failures)} failures. {dict(counts)}")
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
