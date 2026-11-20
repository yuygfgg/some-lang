#!/usr/bin/env python3
"""Generate semantics-preserving rewrites of accepted seeds.

The transformations are intentionally conservative: they rename local
bindings outside string literals, spell integer literals in hex, add harmless
parentheses/blocks, add an unused binding, add a trailing comma, and rewrite a
simple ``if`` expression as a ``match``.  ``run_equiv.py`` compares each rewrite
against its base program at run time.
"""

from __future__ import annotations

import hashlib
import random
import re
from pathlib import Path

import harness


KEYWORDS = set(
    "fn gen let mut move if else while for in match return break continue yield "
    "drop print print_i64 abort boxed unbox array len push remove clear split_at "
    "recombine_slices matrix_from_values matrix_rows row_count column_count "
    "split_rows take_row append_rows try_row_layout element_mut recombine_rows "
    "parse_i64 true false Option Result Some None Ok Err void never i8 i16 i32 "
    "i64 u8 u16 u32 u64 usize f32 f64 bool Self as with".split()
)
STRING_RE = re.compile(r'"(?:[^"\\]|\\.)*"')


def outside_strings(text: str, transform) -> str:
    parts = []
    position = 0
    for match in STRING_RE.finditer(text):
        parts.append(transform(text[position : match.start()]))
        parts.append(match.group(0))
        position = match.end()
    parts.append(transform(text[position:]))
    return "".join(parts)


def safe_rename(text: str, rng: random.Random):
    masked = STRING_RE.sub('"__STR__"', text)
    declared = set(re.findall(r"let\s+@?\s*([a-z_][a-z0-9_]*)", masked))
    declared |= set(re.findall(r"\(\s*@?\s*([a-z_][a-z0-9_]*)\s*,", masked))
    candidates = [
        name for name in declared
        if name not in KEYWORDS and len(name) > 1 and not name.startswith("__")
    ]
    if not candidates:
        return None
    old = rng.choice(sorted(candidates))
    new = "rn_" + old
    if new in text:
        return None
    return outside_strings(text, lambda chunk: re.sub(r"\b" + re.escape(old) + r"\b", new, chunk))


def hex_literals(text: str, rng: random.Random):
    def replace(match):
        value = int(match.group(0))
        if 0 < value < 2 ** 31 and rng.random() < 0.7:
            return hex(value)
        return match.group(0)

    return outside_strings(
        text,
        lambda chunk: re.sub(r"(?<![\w.])\d+(?![\w.])", replace, chunk, count=1),
    )


def parenthesize(text: str, rng: random.Random):
    return re.sub(
        r"(?m)^(\s*let\s+@?\s*\w+(?:\s*:[^=\n]+)?\s*=\s*)([^;\n{}]*?[+\-*]\s*[^;\n{}]+);",
        r"\1(\2);",
        text,
        count=1,
    )


def block_wrap_let(text: str, rng: random.Random):
    return re.sub(
        r"(?m)^(\s*let\s+@?\s*\w+(?:\s*:[^=\n]+)?\s*=\s*)([^\n{};]+);",
        r"\1{ \2 };",
        text,
        count=1,
    )


def dead_binding(text: str, rng: random.Random):
    return re.sub(
        r"(fn main\(\) -> void \{\n)", r"\1    let _ = ();\n", text, count=1
    )


def trailing_comma(text: str, rng: random.Random):
    def replace(match):
        inner = match.group(2)
        if "," in inner and not inner.rstrip().endswith(","):
            return match.group(1) + inner + "," + match.group(3)
        return match.group(0)

    return re.sub(
        r'(\b[a-zA-Z_]\w*\()([^()\n"{}]*,[^()\n"{}]*)(\))', replace, text, count=1
    )


def if_to_match(text: str, rng: random.Random):
    pattern = re.compile(
        r"let\s+(@?)\s*(\w+)\s*=\s*if\s*\(([^()]*)\)\s*\{\s*([^{};]+?)\s*\}\s*"
        r"else\s*\{\s*([^{};]+?)\s*\}\s*;"
    )

    def replace(match):
        at, name, condition, left, right = match.groups()
        return "let %s%s = match (%s) { true => %s, false => %s, };" % (
            at, name, condition, left, right
        )

    return pattern.sub(replace, text, count=1)


TRANSFORMS = [
    safe_rename,
    hex_literals,
    parenthesize,
    block_wrap_let,
    dead_binding,
    trailing_comma,
    if_to_match,
]


def main() -> int:
    parser = harness.make_parser("Generate semantics-preserving rewrites", limit=200)
    parser.add_argument("--seeds", type=Path, default=None)
    parser.add_argument("--baseline", type=Path, default=None)
    parser.add_argument("--suite", default="equiv")
    args = harness.resolve_common(parser.parse_args(), "some-lang-equiv")
    rng = random.Random(args.seed)

    baseline = args.baseline
    if baseline is None and (args.out / "baseline.json").exists():
        baseline = args.out / "baseline.json"
    seeds = harness.load_seeds(baseline, args.seeds or (args.out / "seeds"))

    out = args.out / args.suite
    out.mkdir(parents=True, exist_ok=True)
    cases = []
    for seed in seeds:
        base = seed.read_text(encoding="utf-8", errors="replace")
        for transform in TRANSFORMS:
            if args.limit and len(cases) >= args.limit:
                break
            try:
                variant = transform(base, rng)
            except Exception:
                variant = None
            if not variant or variant == base or "fn main" not in variant:
                continue
            digest = hashlib.sha1(
                (str(seed) + transform.__name__ + variant).encode("utf-8")
            ).hexdigest()[:10]
            path = out / ("e_%s_%s.lang" % (transform.__name__, digest))
            path.write_text(variant, encoding="utf-8")
            cases.append(
                {
                    "file": harness.record_path(path, args.out),
                    "base": harness.record_path(seed, args.out),
                    "transform": transform.__name__,
                }
            )
        if args.limit and len(cases) >= args.limit:
            break

    manifest = args.out / (args.suite + "_manifest.json")
    harness.write_json(manifest, {"suite": args.suite, "count": len(cases), "cases": cases})
    print("generated %d equivalence cases in %s" % (len(cases), out))
    print("manifest: %s" % manifest)
    return 0 if cases else 2


if __name__ == "__main__":
    raise SystemExit(main())
