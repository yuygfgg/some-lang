#!/usr/bin/env python3
"""Generate move/use combinations for move-path probing."""

from __future__ import annotations

import hashlib
from pathlib import Path

import harness


PREAMBLE = "import /fmt/raw as out;\nstruct S { a: i64; b: i64; }\nstruct N { p: Box<i64>; }\n"

BASES = {
    "box_i": "let @b = boxed(1);",
    "box_t": "let @b = boxed((1,2));",
    "box_s": "let @b = boxed(S{a:1,b:2});",
    "tuple": "let @t = (1,2);",
    "struct": "let @s = S{a:1,b:2};",
    "inline": "let @a: [i64;2] = [1,2];",
    "owned": "let @a: Array<i64> = [1,2];",
    "ref": "let @x: i64 = 1; let @r = &mut x;",
    "nested": "let @n = N{p:boxed(1)};",
}

MOVES = {
    "box_i": ["move b", "move *b"],
    "box_t": ["move b", "move (*b).0"],
    "box_s": ["move b", "move (*b).a"],
    "tuple": ["move t", "move t.0"],
    "struct": ["move s", "move s.a"],
    "inline": ["move a", "move a[0]"],
    "owned": ["move a", "move a[0]"],
    "ref": ["move r", "move *r"],
    "nested": ["move n", "move n.p"],
}

USES = {
    "box_i": ["let _ = *b", "let _ = b", "*b = 5", "b = boxed(3)", "drop b", "out::write_i64(*b)", "out::write_i64(b.0)"],
    "box_t": ["let _ = *b", "let _ = (*b).0", "let _ = b", "(*b).0 = 5", "drop b"],
    "box_s": ["let _ = *b", "let _ = (*b).a", "let _ = b", "(*b).a = 5", "drop b"],
    "tuple": ["let _ = t", "let _ = t.0", "t.0 = 5", "drop t"],
    "struct": ["let _ = s", "let _ = s.a", "s.a = 5", "drop s"],
    "inline": ["let _ = a", "let _ = a[0]", "a[0] = 5", "let _ = len(&a[..])", "push(&mut a, 3)", "drop a"],
    "owned": ["let _ = a", "let _ = a[0]", "a[0] = 5", "let _ = len(&a[..])", "push(&mut a, 3)", "let _ = remove(&mut a, 1)", "drop a"],
    "ref": ["let _ = r", "let _ = *r", "*r = 5", "r = &mut x", "drop r"],
    "nested": ["let _ = n", "let _ = n.p", "let _ = *n.p", "n.p = boxed(2)", "drop n"],
}


def main() -> int:
    parser = harness.make_parser("Generate move/use probe programs", limit=0)
    parser.add_argument("--suite", default="moves")
    args = harness.resolve_common(parser.parse_args(), "some-lang-moves")
    out = args.out / args.suite
    out.mkdir(parents=True, exist_ok=True)
    cases = []

    for base, declaration in BASES.items():
        for move in MOVES[base]:
            for use in USES[base]:
                source = """fn main() -> void {{
    {declaration}
    let q = {move};
    {use};
    out::write_i64(0);
}}
""".format(declaration=declaration, move=move, use=use)
                digest = hashlib.sha1((base + move + use).encode("utf-8")).hexdigest()[:8]
                path = out / ("m_%s_%s.lang" % (base, digest))
                path.write_text(PREAMBLE + source, encoding="utf-8")
                cases.append(
                    {
                        "file": harness.record_path(path, args.out),
                        "base": base,
                        "move": move,
                        "use": use,
                    }
                )
                if args.limit and len(cases) >= args.limit:
                    break
            if args.limit and len(cases) >= args.limit:
                break
        if args.limit and len(cases) >= args.limit:
            break

    manifest = args.out / (args.suite + "_manifest.json")
    harness.write_json(manifest, {"suite": args.suite, "count": len(cases), "cases": cases})
    print("generated %d move probes in %s" % (len(cases), out))
    print("manifest: %s" % manifest)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
