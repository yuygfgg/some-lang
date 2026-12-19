#!/usr/bin/env python3
"""Generate deterministic mutated programs from accepted seeds.

The strategies are the useful pieces of the second-round ``mutate.py``,
``mutate2.py`` and ``mutate3.py`` scripts.  They are merged here so one seed
selection, output layout, and manifest format is used throughout the harness.
"""

from __future__ import annotations

import hashlib
import random
import re
from pathlib import Path

import harness


NUMBERS = [
    "0", "1", "2", "3", "4", "5", "7", "8", "10", "15", "16", "255", "256",
    "1024", "65535", "65536", "2147483647", "2147483648", "4294967295",
    "4294967296", "9223372036854775807", "9223372036854775808",
    "18446744073709551615", "-1", "-2", "-128", "-129", "127", "128",
]
TYPES = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "usize", "f32", "f64"]
BINOPS = ["+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||", "&", "|", "^", "<<", ">>"]
REPLACE_OP = {
    "+": ["-", "*", "=="], "-": ["+", "*"], "*": ["+", "-", "/"],
    "/": ["*", "%"], "%": ["/", "*"], "==": ["!=", "<"],
    "!=": ["==", ">"], "<": ["<=", ">"], "<=": ["<", ">="],
    ">": [">=", "<"], ">=": [">", "<="], "&&": ["||", "&"],
    "||": ["&&", "|"], "&": ["&&", "|"], "|": ["||", "&"],
    "^": ["|", "&"], "<<": ["+", "*"], ">>": ["+", "-"],
}
TYPE_RE = re.compile(r"\b(?:" + "|".join(map(re.escape, TYPES)) + r")\b")
NUMBER_RE = re.compile(r"(?<![\w.])\d+(?![\w.])")
OPERATOR_RE = re.compile(
    r"(?<=[\w\)\]])\s*(\+|-|\*|/|%|==|!=|<=|>=|<|>|&&|\|\|)\s*(?=[\w\(\[-])"
)
ALL_OPERATORS = sorted(BINOPS, key=len, reverse=True)
ALL_OPERATOR_RE = re.compile("|".join(re.escape(op) for op in ALL_OPERATORS))


def classic_token(text: str, rng: random.Random) -> str:
    text = TYPE_RE.sub(lambda _: rng.choice(TYPES), text, count=1)
    if rng.random() < 0.5:
        text = NUMBER_RE.sub(
            lambda _: rng.choice(NUMBERS), text, count=rng.randint(1, 2)
        )
    if rng.random() < 0.6:
        text = ALL_OPERATOR_RE.sub(
            lambda m: rng.choice(REPLACE_OP.get(m.group(0), [m.group(0)])),
            text,
            count=1,
        )
    return text


def classic_move(text: str, rng: random.Random) -> str:
    if "move " in text and rng.random() < 0.5:
        return text.replace("move ", "", 1)
    match = re.search(r"\b([a-zA-Z_]\w*)\s*(?=[,;)\]\.])", text)
    if match:
        return text[: match.start()] + "move " + text[match.start() :]
    return classic_token(text, rng)


def classic_mut(text: str, rng: random.Random) -> str:
    if re.search(r"let\s+@", text) and rng.random() < 0.5:
        return re.sub(r"let\s+@", "let ", text, count=1)
    return re.sub(r"\blet\s+", "let @", text, count=1)


def classic_ref(text: str, rng: random.Random) -> str:
    if "&mut" in text and rng.random() < 0.5:
        return text.replace("&mut", "&", 1)
    return text.replace("&", "&mut", 1)


def classic_bool(text: str, rng: random.Random) -> str:
    if rng.random() < 0.5 and "true" in text:
        return text.replace("true", "false", 1)
    if "false" in text:
        return text.replace("false", "true", 1)
    return text


def classic_line(text: str, rng: random.Random) -> str:
    lines = text.split("\n")
    if len(lines) <= 2:
        return text
    index = rng.randrange(len(lines))
    if rng.random() < 0.5:
        del lines[index]
    else:
        lines.insert(index, lines[index])
    return "\n".join(lines)


def classic_drop_del(text: str, rng: random.Random) -> str:
    return re.sub(r"\s*drop\s+[^;]+;", "", text, count=1)


def classic_wrap(text: str, rng: random.Random) -> str:
    return re.sub(r"\bwrite_i64\(([^()]*)\)", r"write_i64({ \1 })", text, count=1)


def classic_index(text: str, rng: random.Random) -> str:
    return re.sub(
        r"\[\s*(\d+)\s*\]",
        lambda m: "[%d]" % max(0, int(m.group(1)) + rng.choice([-1, 1])),
        text,
        count=1,
    )


def classic_type_mix(text: str, rng: random.Random) -> str:
    return re.sub(
        r":\s*(i64|usize)",
        lambda _: ": " + rng.choice(["i8", "i32", "u8", "u32", "usize", "i64"]),
        text,
        count=1,
    )


def classic_add_moves(text: str, rng: random.Random) -> str:
    names = re.findall(r"let\s+@?\s*([a-zA-Z_]\w*)\s*[:=]", text)
    if not names:
        return text
    body = "\n    let _ = move %s;\n" % rng.choice(names)
    if text.rstrip().endswith("}"):
        return text[:-1] + body + "}\n"
    return text


def classic_nest(text: str, rng: random.Random) -> str:
    return re.sub(r"\(([^()]+)\)", r"((\1),)", text, count=1)


def classic_match_arm(text: str, rng: random.Random) -> str:
    return re.sub(r"(=>)", r"_\1", text, count=1)


def classic_loop(text: str, rng: random.Random) -> str:
    return re.sub(r"while\s*\([^)]*\)", "while (true)", text, count=1)


def classic_swap_args(text: str, rng: random.Random) -> str:
    return re.sub(
        r"(\w+)\(([^(),]+),\s*([^(),]+)\)", r"\1(\3, \2)", text, count=1
    )


def classic_neg(text: str, rng: random.Random) -> str:
    return re.sub(
        r"(-?\b\d+\b)",
        lambda m: m.group(1) if m.group(1).startswith("-") else "-" + m.group(1),
        text,
        count=1,
    )


def structural_number(text: str, rng: random.Random) -> str:
    return NUMBER_RE.sub(
        lambda _: rng.choice(NUMBERS), text, count=rng.choice([1, 1, 2])
    )


def structural_type(text: str, rng: random.Random) -> str:
    return TYPE_RE.sub(lambda _: rng.choice(TYPES), text, count=1)


def structural_op(text: str, rng: random.Random) -> str:
    def replace(match):
        op = match.group(1)
        if op in ("+", "-", "*", "/"):
            return " " + rng.choice(["+", "-", "*", "/", "%"]) + " "
        if op in ("<", "<=", ">", ">="):
            return " " + rng.choice(["<", "<=", ">", ">="]) + " "
        if op in ("==", "!="):
            return " " + rng.choice(["==", "!="]) + " "
        return " " + rng.choice(["&&", "||"]) + " "

    return OPERATOR_RE.sub(replace, text, count=1)


def structural_move(text: str, rng: random.Random) -> str:
    if rng.random() < 0.4 and "move " in text:
        return text.replace("move ", "", 1)
    return re.sub(
        r"(\(|,)\s*(?!move\b)([a-z_]\w*)\s*(?=[,)])",
        lambda m: m.group(1) + " move " + m.group(2),
        text,
        count=1,
    )


def structural_mut(text: str, rng: random.Random) -> str:
    if "let @" in text and rng.random() < 0.5:
        return text.replace("let @", "let ", 1)
    return re.sub(r"\blet\s+(?!@)", "let @", text, count=1)


def structural_ref(text: str, rng: random.Random) -> str:
    return classic_ref(text, rng)


def structural_bool(text: str, rng: random.Random) -> str:
    return classic_bool(text, rng)


def structural_struct_dup(text: str, rng: random.Random) -> str:
    match = re.search(r"struct\s+\w+\s*\{([^}]*)\}", text)
    if not match:
        return text
    fields = [field.strip() for field in match.group(1).split(";") if field.strip()]
    if not fields:
        return text
    body = match.group(1).rstrip() + "\n    " + rng.choice(fields) + ";\n"
    return text[: match.start(1)] + body + text[match.end(1) :]


def structural_struct_omit(text: str, rng: random.Random) -> str:
    match = re.search(
        r"\b\w+\s*\{\s*([\w]+\s*:\s*[^,}]+(?:,\s*[\w]+\s*:\s*[^,}]+)*)\s*\}",
        text,
    )
    if not match:
        return text
    parts = [part.strip() for part in match.group(1).split(",")]
    if len(parts) < 2:
        return text
    parts.pop(rng.randrange(len(parts)))
    return text[: match.start()] + "{ " + ", ".join(parts) + " }" + text[match.end() :]


def structural_arm_drop(text: str, rng: random.Random) -> str:
    match = re.search(r"match\s*\(([^)]*)\)\s*\{(.*?)\n\s*\}", text, re.S)
    if not match:
        return text
    arms = re.findall(r"[^\n]*=>\s*[^\n]*,?\n", match.group(2))
    if len(arms) < 2:
        return text
    arms.pop(rng.randrange(len(arms)))
    return (
        text[: match.start()]
        + "match (" + match.group(1) + ") {\n" + "".join(arms) + "    }\n"
        + text[match.end() :]
    )


def structural_swap_stmts(text: str, rng: random.Random) -> str:
    lines = text.split("\n")
    indices = [
        i for i, line in enumerate(lines)
        if line.strip().endswith(";") and not line.strip().startswith("//")
    ]
    if len(indices) < 2:
        return text
    left, right = rng.sample(indices, 2)
    lines[left], lines[right] = lines[right], lines[left]
    return "\n".join(lines)


def structural_for_ref(text: str, rng: random.Random) -> str:
    return text.replace("in &a[..]", "in &mut a[..]", 1)


def structural_yield(text: str, rng: random.Random) -> str:
    return re.sub(r"yield\s+(?!move\b)([^;]+);", r"yield move \1;", text, count=1)


def structural_drop(text: str, rng: random.Random) -> str:
    names = re.findall(r"let\s+@?\s*([a-zA-Z_]\w*)\s*[:=]", text)
    if not names:
        return text
    lines = text.split("\n")
    position = rng.randrange(1, len(lines)) if len(lines) > 1 else 1
    lines.insert(position, "    drop %s;" % rng.choice(names))
    return "\n".join(lines)


def structural_if_wrap(text: str, rng: random.Random) -> str:
    return re.sub(
        r"(\n\s*)((?:\w+::)?write_i64\([^;]*\);)", r"\1if (true) { \2 }", text, count=1
    )


def structural_array_size(text: str, rng: random.Random) -> str:
    return re.sub(
        r"\[\s*(\w+)\s*;\s*(\d+)\s*\]",
        lambda m: "[ %s; %d ]"
        % (m.group(1), max(0, int(m.group(2)) + rng.choice([-1, 1]))),
        text,
        count=1,
    )


def structural_while_if(text: str, rng: random.Random) -> str:
    return text.replace("while (", "if (", 1)


def structural_break(text: str, rng: random.Random) -> str:
    return re.sub(r"(\n(\s*)([^\n]*;))", r"\1\n\2break;", text, count=1)


def structural_annotate(text: str, rng: random.Random) -> str:
    return re.sub(
        r"let\s+(@?)\s*([a-zA-Z_]\w*)\s*=",
        lambda m: "let " + m.group(1) + m.group(2) + ": " + rng.choice(TYPES) + " =",
        text,
        count=1,
    )


def structural_call_arg(text: str, rng: random.Random) -> str:
    if rng.random() < 0.5:
        return text.replace("(&mut", "(&", 1)
    return text.replace("(&", "(&mut", 1)


def structural_template(text: str, rng: random.Random) -> str:
    return re.sub(r"\(([^()]*)\s*\+\s*([^()]*)\)", r"(\2 + \1)", text, count=1)


CLASSIC = [
    classic_token, classic_move, classic_mut, classic_ref, classic_bool,
    classic_line, classic_drop_del, classic_wrap, classic_index,
    classic_type_mix, classic_add_moves, classic_nest, classic_match_arm,
    classic_loop, classic_swap_args, classic_neg,
]
STRUCTURAL = [
    structural_number, structural_number, structural_type, structural_op,
    structural_move, structural_move, structural_mut, structural_mut,
    structural_ref, structural_ref, structural_bool, structural_struct_dup,
    structural_struct_omit, structural_arm_drop, structural_swap_stmts,
    structural_for_ref, structural_yield, structural_drop, structural_if_wrap,
    structural_array_size, structural_while_if, structural_break,
    structural_annotate, structural_call_arg, structural_template,
]


def choose_mutator(rng: random.Random, strategy: str):
    if strategy == "classic":
        return rng.choice(CLASSIC)
    if strategy == "structural":
        return rng.choice(STRUCTURAL)
    return rng.choice(CLASSIC + STRUCTURAL)


def main() -> int:
    parser = harness.make_parser(
        "Generate deterministic mutations from accepted seeds", limit=500
    )
    parser.add_argument(
        "--seeds", type=Path, default=None,
        help="seed directory (default: <out>/seeds when no baseline is given)",
    )
    parser.add_argument(
        "--baseline", type=Path, default=None,
        help="baseline.json produced by baseline.py (default: <out>/baseline.json if present)",
    )
    parser.add_argument("--suite", default="variants", help="output subdirectory name")
    parser.add_argument(
        "--strategy",
        choices=("classic", "structural", "mixed", "all"),
        default="mixed",
    )
    parser.add_argument(
        "--manifest", type=Path, default=None,
        help="manifest path (default: <out>/<suite>_manifest.json)",
    )
    args = harness.resolve_common(parser.parse_args(), "some-lang-mutate")

    seed_input = args.seeds
    baseline = args.baseline
    if baseline is None and seed_input is None:
        candidate = args.out / "baseline.json"
        baseline = candidate if candidate.exists() else None
    if seed_input is None:
        seed_input = args.out / "seeds"

    seeds = harness.load_seeds(baseline, seed_input)

    rng = random.Random(args.seed)
    rng.shuffle(seeds)
    suite_dir = args.out / args.suite
    suite_dir.mkdir(parents=True, exist_ok=True)
    manifest_path = args.manifest or (args.out / (args.suite + "_manifest.json"))

    written = []
    for index in range(args.limit):
        seed = seeds[index % len(seeds)]
        source = seed.read_text(encoding="utf-8", errors="replace")
        mutated = source
        rounds = rng.choice([1, 1, 1, 2, 2, 3, 4])
        for _ in range(rounds):
            mutator = choose_mutator(rng, args.strategy)
            try:
                mutated = mutator(mutated, rng)
            except Exception:
                mutated = source
        if "fn main" not in mutated:
            continue
        digest = hashlib.sha1(
            (str(seed) + str(index) + mutated).encode("utf-8")
        ).hexdigest()[:12]
        path = suite_dir / ("v%05d_%s.lang" % (index, digest))
        path.write_text(mutated, encoding="utf-8")
        written.append(
            {
                "file": harness.record_path(path, manifest_path.parent),
                "seed": harness.record_path(seed, manifest_path.parent),
                "index": index,
            }
        )

    harness.write_json(
        manifest_path,
        {
            "suite": args.suite,
            "strategy": args.strategy,
            "seed": args.seed,
            "count": len(written),
            "cases": written,
        },
    )
    print("wrote %d variants to %s" % (len(written), suite_dir))
    print("manifest: %s" % manifest_path)
    return 0 if written else 2


if __name__ == "__main__":
    raise SystemExit(main())
