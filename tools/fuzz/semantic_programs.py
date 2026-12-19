"""Generate small value programs and compute their observable results."""

from __future__ import annotations

from dataclasses import dataclass
import random


@dataclass(frozen=True)
class Expression:
    source: str
    value: int | bool
    output: str = ""


def evaluation_order(rng: random.Random) -> tuple[str, str]:
    def integer(depth: int) -> Expression:
        if depth == 0:
            value = rng.randrange(-9, 10)
            return Expression(f"mark({value})", value, f"{value}|")
        kind = rng.choice(("sum", "difference", "call", "branch"))
        if kind == "branch":
            condition = boolean(depth - 1)
            yes, no = integer(depth - 1), integer(depth - 1)
            selected = yes if condition.value else no
            return Expression(
                f"(if ({condition.source}) {{ {yes.source} }} else {{ {no.source} }})",
                selected.value, condition.output + selected.output,
            )
        left, right = integer(depth - 1), integer(depth - 1)
        if kind == "call":
            source = f"pair({left.source}, {right.source})"
            value = 2 * left.value + right.value
        elif kind == "sum":
            source = f"({left.source} + {right.source})"
            value = left.value + right.value
        else:
            source = f"({left.source} - {right.source})"
            value = left.value - right.value
        return Expression(source, value, left.output + right.output)

    def boolean(depth: int) -> Expression:
        if depth == 0 or rng.randrange(3) == 0:
            left, right = integer(max(0, depth - 1)), integer(max(0, depth - 1))
            return Expression(
                f"({left.source} < {right.source})",
                left.value < right.value,
                left.output + right.output,
            )
        left, right = boolean(depth - 1), boolean(depth - 1)
        op = rng.choice(("&&", "||"))
        evaluate_right = bool(left.value) == (op == "&&")
        return Expression(
            f"({left.source} {op} {right.source})",
            right.value if evaluate_right else left.value,
            left.output + (right.output if evaluate_right else ""),
        )

    expr = integer(rng.randint(2, 4))
    source = (
        'import /fmt/raw as out;\n'
        'fn mark(x: i64) -> i64 { out::write_i64(x); out::write_bytes("|"); x }\n'
        'fn pair(a: i64, b: i64) -> i64 { 2 * a + b }\n'
        f'fn main() -> void {{ out::write_i64({expr.source}); }}\n'
    )
    return source, expr.output + str(expr.value)


def array_sequence(rng: random.Random) -> tuple[str, str]:
    values = [rng.randrange(-9, 10) for _ in range(rng.randrange(5))]
    lines = [
        'import /fmt/raw as out;',
        'fn adjusted(x: i64, delta: i64) -> i64 { x + delta }',
        'fn main() -> void {',
        f'    let @a: Array<i64> = [{", ".join(map(str, values))}];',
    ]
    expected = []
    for _ in range(rng.randint(4, 14)):
        op = rng.choice(("push", "remove", "add", "copy", "read")) if values else "push"
        if op == "push":
            value = rng.randrange(-9, 10)
            lines.append(f"    push(&mut a, {value});")
            values.append(value)
        else:
            i = rng.randrange(len(values))
            if op == "remove":
                lines.append(f"    out::write_i64(remove(&mut a, {i}));")
                expected.append(str(values.pop(i)))
            elif op == "add":
                delta = rng.randrange(-9, 10)
                lines.append(f"    a[{i}] = adjusted(a[{i}], {delta});")
                values[i] += delta
            elif op == "copy":
                j = rng.randrange(len(values))
                lines.append(f"    a[{i}] = a[{j}];")
                values[i] = values[j]
            else:
                lines.append(f"    out::write_i64(a[{i}]);")
                expected.append(str(values[i]))
        lines.append('    out::write_bytes("|");')
        expected.append("|")
    lines.append('    for (v in &a[..]) { out::write_i64(*v); out::write_bytes(","); }')
    lines.append("}")
    return "\n".join(lines) + "\n", "".join(expected) + "".join(f"{v}," for v in values)
