#!/usr/bin/env python3
"""Generate deterministic programs with known expected stdout.

The templates cover arithmetic, arrays, inline arrays, matching, Option/Result,
closures, generators, boxes, parsing, matrices, and slice split/recombine.
``run_semantic.py`` compares the compiler's stdout byte-for-byte.
"""

from __future__ import annotations

import random
from pathlib import Path

import harness
from semantic_programs import array_sequence, evaluation_order


def main() -> int:
    parser = harness.make_parser(
        "Generate deterministic semantic test programs", limit=0, seed=987654
    )
    parser.add_argument("--suite", default="semantic")
    args = harness.resolve_common(parser.parse_args(), "some-lang-semantic")
    generate(args)
    return 0


def generate(args) -> Path:
    rng = random.Random(args.seed)
    out = args.out / args.suite
    out.mkdir(parents=True, exist_ok=True)
    cases = []

    def emit(name: str, source: str, expected: str) -> None:
        path = out / (name + ".lang")
        path.write_text(source, encoding="utf-8")
        cases.append(
            {
                "file": harness.record_path(path, args.out),
                "name": name,
                "expected": expected,
            }
        )

    def arith(k: int) -> None:
        count = rng.randint(0, 60)
        left = rng.randint(0, 9)
        right = rng.randint(1, 9)
        op = rng.choice(["+", "-", "*"])
        total = 0
        for index in range(count):
            if op == "+":
                value = left * index + right
            elif op == "-":
                value = left * index - right
            else:
                value = left * index * right
            total += value
        source = """import /fmt/raw as out;
fn main() -> void {{
    let @s: i64 = 0;
    let @i: i64 = 0;
    while (i < {count}) {{
        s += ({left} * i {op} {right});
        i += 1;
    }}
    out::write_i64(s);
    out::write_bytes("\\n");
}}
""".format(count=count, left=left, op=op, right=right)
        emit("arith_%d" % k, source, "%d\n" % total)

    def array(k: int) -> None:
        initial = [rng.randint(-9, 9) for _ in range(rng.randint(0, 5))]
        pushes = [rng.randint(-9, 9) for _ in range(rng.randint(0, 4))]
        values = list(initial)
        lines = [
            "import /fmt/raw as out;",
            "fn main() -> void {",
            "    let @a: Array<i64> = [" + ", ".join(map(str, initial)) + "];",
        ]
        for value in pushes:
            lines.append("    push(&mut a, %d);" % value)
            values.append(value)
        removed = None
        if values and rng.random() < 0.8:
            index = rng.randrange(len(values))
            removed = values.pop(index)
            lines.append("    let r = remove(&mut a, %d);" % index)
        reads = [rng.randrange(len(values)) for _ in range(min(3, len(values)))]
        expected = []
        if removed is not None:
            lines.append('    out::write_i64(r); out::write_bytes(" ");')
            expected.append(str(removed))
        for index in reads:
            lines.append('    out::write_i64(a[%d]); out::write_bytes(" ");' % index)
            expected.append(str(values[index]))
        lines.append('    out::write_i64(len(&a[..]) as i64); out::write_bytes("\\n");')
        expected.append(str(len(values)))
        lines.append("}")
        emit("array_%d" % k, "\n".join(lines), " ".join(expected) + "\n")

    def inline(k: int) -> None:
        count = rng.randint(1, 6)
        values = [rng.randint(-9, 9) for _ in range(count)]
        low = rng.randint(0, count - 1)
        high = rng.randint(low + 1, count)
        source = """import /fmt/raw as out;
fn main() -> void {{
    let @a: [i64; {count}] = [{values}];
    let @s: i64 = 0;
    for (v in &a[{low}..{high}]) {{ s += *v; }}
    a[{low}] = {first}+10;
    out::write_i64(s); out::write_bytes(" "); out::write_i64(a[{low}]); out::write_bytes("\\n");
}}
""".format(
            count=count,
            values=", ".join(map(str, values)),
            low=low,
            high=high,
            first=values[low],
        )
        emit(
            "inline_%d" % k,
            source,
            "%d %d\n" % (sum(values[low:high]), values[low] + 10),
        )

    def matching(k: int) -> None:
        x = rng.randint(0, 5)
        y = rng.randint(0, 5)
        source = """import /fmt/raw as out;
fn main() -> void {{
    let t = ({x}, {y});
    let r = match (t) {{
        (0, _) => 100,
        (1, 0) => 200,
        (2, b) => b + 10,
        (a, b) => a * b,
    }};
    out::write_i64(r); out::write_bytes("\\n");
}}
""".format(x=x, y=y)
        if x == 0:
            result = 100
        elif x == 1 and y == 0:
            result = 200
        elif x == 2:
            result = y + 10
        else:
            result = x * y
        emit("match_%d" % k, source, "%d\n" % result)

    def option(k: int) -> None:
        value = rng.randint(-5, 5)
        present = rng.random() < 0.5
        source_value = "Option::Some(%d)" % value if present else "Option::None"
        source = """import /fmt/raw as out;
fn main() -> void {{
    let o: Option<i64> = {source_value};
    match (o) {{
        Option::Some(x) => {{ out::write_i64(x * 2); }},
        Option::None => {{ out::write_i64(-1); }},
    }}
    out::write_bytes("\\n");
}}
""".format(source_value=source_value)
        emit("opt_%d" % k, source, "%d\n" % ((value * 2) if present else -1))

    def result(k: int) -> None:
        value = rng.randint(-9, 9)
        increment = rng.randint(1, 9)
        use_ok = rng.random() < 0.5
        argument = "true" if use_ok else "false"
        expected = value + increment if use_ok else -1
        source = """import /fmt/raw as out;
enum E {{ Bad }}
fn get(ok: bool) -> Result<i64, E> {{ if (ok) {{ Result::Ok({value}) }} else {{ Result::Err(E::Bad) }} }}
fn add(ok: bool) -> Result<i64, E> {{ let v = get(ok)?; Result::Ok(v + {increment}) }}
fn main() -> void {{
    match (add({argument})) {{ Result::Ok(v) => {{ out::write_i64(v); }}, Result::Err(e) => {{ drop e; out::write_i64(-1); }} }}
    out::write_bytes("\\n");
}}
""".format(value=value, increment=increment, argument=argument)
        emit("res_%d" % k, source, "%d\n" % expected)

    def closure(k: int) -> None:
        base = rng.randint(0, 9)
        count = rng.randint(0, 9)
        increment = rng.randint(1, 4)
        times = rng.randint(1, 5)
        argument = rng.randint(0, 9)
        source = """import /fmt/raw as out;
fn main() -> void {{
    let offset = {base};
    let add = |v: i64| v + offset;
    let @next = || with (count = {count}) {{
        count += {increment};
        count
    }};
    out::write_i64(add({argument})); out::write_bytes(" ");
    let @i=0; while (i < {times}) {{ out::write_i64(next()); out::write_bytes(" "); i += 1; }}
    out::write_bytes("\\n");
}}
""".format(
            base=base, count=count, increment=increment, times=times, argument=argument
        )
        outputs = [str(argument + base)]
        outputs += [str(count + increment * (index + 1)) for index in range(times)]
        emit("clo_%d" % k, source, " ".join(outputs) + " \n")

    def generator(k: int) -> None:
        start = rng.randint(0, 9)
        count = rng.randint(0, 6)
        step = rng.randint(1, 4)
        source = """import /fmt/raw as out;
gen counter(start: i64, n: i64) -> i64 {{
    let @i: i64 = 0;
    let @v: i64 = start;
    while (i < n) {{
        yield v;
        v += {step};
        i += 1;
    }}
}}
fn main() -> void {{
    let @g = counter({start}, {count});
    for (v in &mut g) {{ out::write_i64(v); out::write_bytes(" "); }}
    out::write_bytes("\\n");
}}
""".format(start=start, count=count, step=step)
        outputs = [str(start + step * index) for index in range(count)]
        suffix = " \n"
        emit("gen_%d" % k, source, " ".join(outputs) + suffix if outputs else "\n")

    def boxed(k: int) -> None:
        value = rng.randint(-9, 9)
        delta = rng.randint(-5, 5)
        source = """import /fmt/raw as out;
fn main() -> void {{
    let @b = boxed({value});
    *b += {delta};
    let p = unbox(move b);
    out::write_i64(p); out::write_bytes("\\n");
}}
""".format(value=value, delta=delta)
        emit("box_%d" % k, source, "%d\n" % (value + delta))

    def parse(k: int) -> None:
        value = rng.randint(-1000, 1000)
        source = """import /fmt/raw as out;
fn main() -> void {{
    let r = parse_i64("{value}");
    match (r) {{ Result::Ok(x) => {{ out::write_i64(x); }}, Result::Err(e) => {{ drop e; out::write_i64(-999); }} }}
    out::write_bytes("\\n");
}}
""".format(value=value)
        emit("parse_%d" % k, source, "%d\n" % value)

    def matrix(k: int) -> None:
        rows = rng.randint(1, 4)
        columns = rng.randint(1, 4)
        values = [rng.randint(-9, 9) for _ in range(rows * columns)]
        row = rng.randrange(rows)
        column = rng.randrange(columns)
        increment = rng.randint(1, 9)
        source = """import /fmt/raw as out;
fn main() -> void {{
    let @m = matrix_from_values({rows}, {columns}, [{values}]);
    let @view = matrix_rows(&mut m);
    out::write_i64(row_count(&view) as i64); out::write_bytes(" ");
    out::write_i64(column_count(&view) as i64); out::write_bytes(" ");
    let cell = element_mut(&mut view, {row}, {column});
    *cell += {increment};
    out::write_i64(*cell); out::write_bytes("\\n");
    drop cell;
}}
""".format(
            rows=rows,
            columns=columns,
            values=", ".join(map(str, values)),
            row=row,
            column=column,
            increment=increment,
        )
        emit(
            "mat_%d" % k,
            source,
            "%d %d %d\n" % (rows, columns, values[row * columns + column] + increment),
        )

    def split(k: int) -> None:
        count = rng.randint(2, 8)
        values = [rng.randint(-9, 9) for _ in range(count)]
        index = rng.randint(0, count)
        source = """import /fmt/raw as out;
fn main() -> void {{
    let @a: [i64; {count}] = [{values}];
    let whole = &mut a[..];
    let (l, r) = split_at(move whole, {index});
    out::write_i64(len(&(*l)[..]) as i64); out::write_bytes(" ");
    out::write_i64(len(&(*r)[..]) as i64); out::write_bytes(" ");
    match (recombine_slices(move l, move r)) {{
        Result::Ok(@j) => {{ out::write_i64((*j)[{last}]); drop j; }},
        Result::Err((x, y)) => {{ drop x; drop y; out::write_i64(-1); }},
    }}
    out::write_bytes("\\n");
}}
""".format(
            count=count,
            values=", ".join(map(str, values)),
            index=index,
            last=count - 1,
        )
        emit("split_%d" % k, source, "%d %d %d\n" % (index, count - index, values[-1]))

    templates = [
        arith, array, inline, matching, option, result, closure, generator,
        boxed, parse, matrix, split,
    ]
    for index in range(args.limit or 480):
        round_index, family = divmod(index, 3)
        if family == 0:
            emit(f"evaluation_{round_index}", *evaluation_order(rng))
        elif family == 1:
            emit(f"sequence_{round_index}", *array_sequence(rng))
        else:
            templates[round_index % len(templates)](round_index // len(templates))

    manifest = args.out / (args.suite + "_manifest.json")
    harness.write_json(manifest, {"suite": args.suite, "seed": args.seed, "count": len(cases), "cases": cases})
    print("generated %d semantic cases in %s (seed %d)" % (len(cases), out, args.seed), flush=True)
    print("manifest: %s" % manifest)
    return manifest


if __name__ == "__main__":
    raise SystemExit(main())
