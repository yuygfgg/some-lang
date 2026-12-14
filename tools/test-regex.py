#!/usr/bin/env python3
"""Compare the native /regex API with CPython 3.14 re using identical inputs."""

import argparse
from collections import Counter
from itertools import batched, product
import locale
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile
import warnings

ROOT = Path(__file__).resolve().parents[1]
OPS = ("compile", "search", "match", "fullmatch", "finditer", "findall", "split", "subn", "escape", "is_match")
END = 0x7fffffff


def raw(text):
    return text.encode("utf-8") if isinstance(text, str) else text


def token(value):
    if value is None:
        return "-"
    if isinstance(value, int):
        return str(int(value))
    return "x" + raw(value).hex()


def request(case):
    op, pattern, flags, text, pos, endpos, repl, limit = case
    fields = tuple(map(raw, (pattern, text, repl)))
    header = struct.pack("<BB7I", OPS.index(op), isinstance(pattern, bytes), flags,
                         pos, endpos, limit, *map(len, fields))
    return header + b"".join(fields)


def captures(out, m):
    out.extend(["M", str(m.pos), str(m.endpos), token(m.lastindex), token(m.lastgroup)])
    for i in range(m.re.groups + 1):
        start, end = m.span(i)
        if start == -1:
            out.extend(["-", "-", "-"])
        else:
            out.extend([str(start), str(end), str(len(raw(m.string[:start]))),
                        str(len(raw(m.string[:end]))), token(m.group(i))])


def oracle(case):
    op, pattern, flags, text, pos, endpos, repl, limit = case
    try:
        if op == "escape":
            return token(re.escape(pattern))
        p = re.compile(pattern, flags)
        names = {index: name for name, index in p.groupindex.items()}
        out = [str(p.flags), str(p.groups)]
        out.extend(token(names.get(i)) for i in range(1, p.groups + 1))
        if op in ("match", "search", "fullmatch"):
            if m := getattr(p, op)(text, pos, endpos):
                captures(out, m)
        elif op == "is_match":
            out.append(token(bool(p.search(text))))
        elif op == "finditer":
            for m in p.finditer(text, pos, endpos):
                captures(out, m)
        elif op == "findall":
            for row in p.findall(text, pos, endpos):
                out.append("R")
                out.extend(map(token, row if isinstance(row, tuple) else [row]))
        elif op == "split":
            out.extend(map(token, p.split(text, maxsplit=limit)))
        elif op == "subn":
            result, count = p.subn(repl, text, count=limit)
            out.extend([str(count), token(result)])
        else:
            assert op == "compile"
        return " ".join(out)
    except (re.PatternError, OverflowError, ValueError, IndexError) as error:
        # E alone means CPython supplied no position. Otherwise compare the
        # UTF-8 byte offset in the offending pattern or replacement template.
        pos = getattr(error, "pos", None)
        return "E" if pos is None else f"E {len(raw(error.pattern[:pos]))}"


def case(op, p, text="", *, flags=0, pos=0, endpos=END, repl="", limit=0):
    if isinstance(p, bytes):
        text, repl = raw(text), raw(repl)
    return op, p, int(flags), text, pos, endpos, repl, limit


def examples():
    pairs = [
        ("", ""), ("", "aé水🌙"), (r"\B", ""), (r"\b|\B", "é _9\n"),
        (r"\A.*?\z", "a\nb"), (r"(?m)^|$", "x\n\n"), (r"a*?|b", "abb"),
        (r"(?=(.))|.", "é😀🐱"), (r"(?<=(a))b(?=(c))", "abc"),
        (r"(?P<n>\w+)-(?P=n)", "x-x 中-中"), (r"(?P<π>.)\1", "éé😀😀"),
        (r"(a)?(?(1)b|c)", "cab"), (r"(?:(a)|(b)?)*", "abba"),
        (r"(a+?)\1", "aaaaa"), (r"(a|ab)c", "abc"), (r"(?>a|ab)c", "abc"),
        (r"(a?)*+", "aaa"), (r"(?i)(.)\1", "ıI iİ Σς σΣ kK"),
        (r"(?i)[a-z]+", "İıſKß"), (r"(?ai)[A-Z]+", "İıſKß"),
        (r"(?i)[\U00010400-\U00010427]", "𐐀𐐨"),
        (r"(?a:\w+)(?u:\w+)", "abcπ"), (r"(?x) a [ #] b (?#x)", "a#b"),
        (r"\d+|\s+|\w+", "१२\u2003½ Ⅳ 中🔢"), (r"[\b\141-\143]+", "\bac"),
        (r"\N{SNOWMAN}|\N{LF}", "☃\n"), (r"\N{CJK UNIFIED IDEOGRAPH-4E00}", "一"),
        (r"head|header|head(ing|s)+|headache", "heading"),
        (r"(?:abc|ab|ab(?:cd|ef))+?z", "ababcdabefz"),
        (r"(?:ab|abab|abab)+b", "abababb"),
        (r"(?m)($)", "a\nb\n"), (r"(?m)$\n", "a\n\n"),
        (r"(?<=(ab))\1", "aabab"), (r"(?>\Z)", "x\n"),
        (r"[^\s\S]", "anything"), (r"\x00+", "\0a\0\0"),
    ]
    for p, s in pairs:
        for pattern, text in [(p, s), (raw(p), raw(s))]:
            yield case("is_match", pattern, text)
            for op in OPS[1:7]:
                yield case(op, pattern, text)
            yield case("subn", pattern, text, repl=r"<\g<0>>")
    for p in ("", "aaaab", "aba", "汉汉字", "a😀a", r"\x00", r"\ud800", "ab|abc"):
        for s in ("", "aaaaaaaab", "aababa", "汉汉汉字", "a😀aba", "\0"):
            yield case("is_match", p, s)
            yield case("is_match", raw(p), raw(s))
    for p in ("", r"\b", r"(?m)^.$", r"(?<=a).", r"(?=(.))", r"(?P<n>.)*?"):
        for pattern, text in [(p, "aé\n😀"), (raw(p), b"a\xff\n\0")]:
            for pos, end in product(range(6), repeat=2):
                for op in OPS[1:6]:
                    yield case(op, pattern, text, pos=pos, endpos=end)
    for bad in ["é(", "é[", "é(?P<π>.)\\2", "(?P<π>.)(?P<π>.)", "a{4,1}",
                "a{4294967295}", r"\N{unknown}", r"\N{KEYCAP NUMBER SIGN}",
                r"(?<=a|bb)c", r"(?<=([ab])\1)c", r"(?a-u:x)", r"[\d-a]",
                r"(?i:a)(?m)", r"(?:(?=a)*)**", r"\xGG", r"\U00110000",
                r"[a-\10]", "(?<=a*)[x", "(?(1)ä|(?<=x+))", "(a)\\1\\", "\\1\\",
                "(?iⅩ:a)", "(?iπ:a)"]:
        yield case("compile", bad)
        yield case("compile", raw(bad))
    for pattern in ("(", b"(", "[", b"[", "(?u)[", b"(?a)["):
        flags = re.LOCALE if isinstance(pattern, str) else re.UNICODE
        yield case("compile", pattern, flags=flags)
    for repl in [r"\g<0>", r"<\1>\2", r"\g<x>", r"\g<missing>", r"\0\08\111",
                 r"\n\t\&", r"α\g<2>", r"é\g<3>", r"\400", r"\x", "\\",
                 "\\z\\", "é\\g<3>\\", "\\777\\", "\\g<missing>\\"]:
        for p in [r"(?P<x>a)?(b)", rb"(?P<x>a)?(b)"]:
            for limit in range(3):
                yield case("subn", p, "abb ab", repl=repl, limit=limit)
            yield case("subn", p, "no match", repl=repl)
    for data in [bytes(range(256)), "".join(map(chr, range(256))), "水🌙\n[ ]#"]:
        yield case("escape", data)
    # A replacement octal escape encodes a scalar in text mode and one
    # raw byte in bytes mode. The values 0x80..0xff distinguish the two.
    for n in range(256):
        for p in ["a", b"a"]:
            yield case("subn", p, "aa", repl=f"\\{n:03o}")
    # CPython handles ranges ending outside the BMP with an extra case
    # comparison. The subjects include letters whose uppercase expands.
    for lo, hi in product([0x17f, 0x1fba, 0x1fca, 0x1ffa], [0xffff, 0x10000, 0x10ffff]):
        yield case("findall", rf"[\u{lo:04x}-\U{hi:08x}]", "ŉᾲῂῲ𐐀", flags=re.I)
    for flags in [re.I, re.L, re.I | re.L, re.I | re.A]:
        for p in [rb"[^a]", rb"[^aB]", rb"[^a-z]", rb"[\w\W]", rb"[A-\xff]"]:
            yield case("findall", p, bytes(range(256)), flags=flags)


def large_inputs():
    # The upstream AST extractor bounds constant sizes. Exercise long inputs
    # separately, including the 16-bit and 32-bit SRE count boundaries.
    payload = "x" * 100_000
    for n in (65535, 65536, 2**32 - 2, 2**32 - 1, 2**128):
        for span in (str(n), f",{n}", f"{n},"):
            yield case("match", ".{" + span + "}?", payload)
    for q in ("*", "*?", "*+"):
        yield case("fullmatch", f"(x){q}y", payload + "y")
    yield case("search", r"(?<=((.{128}){128}){128})", "x" * (2**21))
    yield case("fullmatch", "|".join(map(str, range(10_000))), "9999")
    yield case("subn", "()" * 120 + "(a)", "a", repl=r"<\g<121>>")
    # Exercise success and failure after a long, highly overlapping prefix.
    for suffix in ("x", "y"):
        yield case("search", "ab" * 512 + "(?=x)", "ab" * 50_000 + suffix)
    yield case("search", b"a" * 2048 + b"b", b"a" * 100_000)


def combinations():
    # Systematic short inputs catch empty-loop progress and capture rollback.
    atoms = ["a", "[ab]", "(a?)", "(a|ab)", "(a|)", "(?:(a)|(b))", "(?=a)", "(?>ab|a)"]
    words = ["".join(xs) for n in range(5) for xs in product("ab", repeat=n)]
    for atom, repeat in product(atoms, ["?", "*", "+", "*?", "++", "{,2}", "{1,3}?", "{2,}+"]):
        for text in words:
            yield case("finditer", atom + repeat, text)
            yield case("fullmatch", atom + repeat + "b", text)
            yield case("split", atom + repeat, text, limit=len(text) % 3)

    # A self-condition can observe the old end mark after a tail failed.
    # Check final retries, including arms with the same continuation and
    # cases where the parser factors a prefix and eliminates the branch.
    arms = ["a|.", "a|[^a]", ".|[ab]|a", "a|a", "a|b", "a|ab", "a?|a", "a|(a)",
            "a|.|ab", "(?>a)|a", "(?=a)|a", "(?i:a)|a", ".a|.b", "[ab]a|[ab]b",
            r"\wa|\wb", "[^b]a|[^b]b", "a?", "a??", "a?+", "a*", "a*?", "a{1}",
            "a{1}?", "a{1}+", "(?:a?){1}?", "(?:){0,1}", "(?:){0,1}?"]
    for arm, repeat in product(arms, ["", "{1}", "{1}?", "{1}+", "{1,2}", "{1,2}?", "*", "*?"]):
        p = "((a?)(?:" + arm + ")" + repeat + r"(?(1)b|a))\1"
        for text in ("aa", "aaaa", "aaaaaa", "aabaab", "abaa"):
            yield case("fullmatch", p, text)
            yield case("finditer", raw(p), text)
    for q in ("?", "??", "*?", "+?", "{1}?", "{1,2}?"):
        yield case("fullmatch", "(()(?:)" + q + "(?(1)a|))", "a")
    yield case("fullmatch", r"()((aa?)(?:\Ba|\Bb){1}(?(2)b|a))\2", "aaaaaa")
    yield case("fullmatch", r"()((a?)(?:\1a|\1b){1}(?(2)b|a))\2", "aaaa")
    yield case("is_match", rb"^([^a]|[\s\S])+?b", "😀😀é水水a😀水", flags=re.I)


def generated(seed, count):
    rng = random.Random(seed)
    pick = rng.choice
    atoms = ["a", "b", ".", "[^a]", "[a-z]", "[abé]", r"\w", r"\d", r"\s", r"\b",
             r"\B", "^", "$", r"\Z", "(?<=a)", "(?!b)", "(?=.)", "[\\s\\S]"]
    repeats = ["", "", "?", "*", "+", "+?", "*?", "++", "{1,3}", "{,2}+", "{1,}?"]
    # Use short subjects to keep even nested, nullable alternatives bounded.
    captures = ["(a?)", "(ab|a)", "(|b)", "(?=(a?))", "(?!(a)b)", "(?<=(.))",
                "(?:(a)|(b)?)", "((a?)(?(1)b|a))", "(?>((a)|b))"]
    checks = [r"\1", r"\2", r"(?=\1)", r"(?!\1)", "(?(1)b|a)", "(?(2)a|)", "b", "$"]
    for i in range(count):
        if i % 4 == 3:
            # Force retries through captures, assertions and conditional groups.
            capture = pick(captures) + pick(repeats)
            p = (pick(["(?:", "(?>", "(?i:", "(?="]) + capture + "|" +
                 pick(["", "a?", "b", "(a)"]) + ")" + pick(repeats) + pick(checks))
            s = "".join(rng.choices("aabbA", k=rng.randrange(6)))
            op = pick(OPS[1:8])
            if rng.randrange(2):
                p, s = raw(p), raw(s)
            start = rng.randrange(len(s) + 1) if op in OPS[1:6] else 0
            yield case(op, p, s, pos=start, repl=r"<\1>" if op == "subn" else "")
            continue
        body = pick(atoms) + pick(["", "|", "a", "b?"]) + pick(atoms)
        prefix = pick(["(", "(?:", "(?>", "(?i:", "(?a:", "(?P<n>"])
        p = pick(["", "^", "a", "(?i)"]) + prefix + body + ")" + pick(repeats)
        p += pick(["", "|a", "b", "$", r"\1" if prefix in ("(", "(?P<n>") else "[^b]"])
        s = "".join(rng.choices("aaaaabbbB _2\n٣éK水😀", k=rng.randrange(9)))
        op = pick((*OPS[:8], "is_match"))
        if op == "compile":
            p += pick(["[", "(?", "*+", "(?i)", "\\", ")"])
            s = ""
        if rng.randrange(2):
            p, s = raw(p), raw(s)
        flags = pick([0, re.A, re.I, re.M, re.S, re.X, re.I | re.A])
        repl = pick([r"\g<0>-", r"\1", "x", r"\g<n>"]) if op == "subn" else ""
        limit = rng.randrange(4) if op in ("subn", "split") else 0
        yield case(op, p, s, flags=flags, repl=repl, limit=limit)


def run(binary, batch):
    payload = b"".join(map(request, batch))
    try:
        result = subprocess.run([binary], input=payload, capture_output=True,
                                timeout=60 if len(payload) >= 1 << 20 else 10)
        lines = result.stdout.decode("ascii").splitlines()
        if result.returncode == 0 and len(lines) == len(batch):
            yield from (line.rstrip() for line in lines)
            return
        reason = f"status {result.returncode}, {len(lines)} lines, {result.stderr[:500]!r}"
    except subprocess.TimeoutExpired:
        reason = "timed out"
    # Isolate the exact input if the process aborted before returning a batch.
    if len(batch) > 1:
        middle = len(batch) // 2
        for part in (batch[:middle], batch[middle:]):
            list(run(binary, part))
    raise RuntimeError(f"driver {reason} on {len(batch)} inputs starting with {repr(batch[0])[:1000]}")


def compare(binary, rows):
    failures = errors = 0
    for batch in batched(rows, 512):
        for item, result in zip(batch, run(binary, batch), strict=True):
            expected = oracle(item)
            actual = result
            if expected.startswith("E"):
                errors += 1
                # Even without a reference position, require a byte offset
                # and a complete, nonempty hex-encoded diagnostic.
                error = re.fullmatch(r"E ([0-9]+) x(?:[0-9a-f]{2})+", result)
                actual = None
                if error:
                    actual = "E" if expected == "E" else f"E {error[1]}"
            if expected != actual:
                failures += 1
                if failures <= 20:
                    print(f"FAIL {repr(item)[:1000]}\n  expected {expected[:300]}\n  received {result[:300]}",
                          file=sys.stderr)
    print(f"{len(rows) - failures}/{len(rows)} passed ({errors} expected errors)")
    return int(failures != 0)


def literal(pattern, flags):
    source = raw(pattern).decode()
    name = "bytes_literal" if isinstance(pattern, bytes) else "literal"
    transform = f"|f| rx::{name}_flags(f, {int(flags)})" if flags else f"rx::{name}"
    fence = "#"
    while '"' + fence in source:
        fence += "#"
    return f'@({transform}) r{fence}"{source}"{fence}'


def check_literals(compiler):
    """Exercise all four source transformations with the same capture oracle."""
    inputs = [
        (r"(?<=:)(?P<π>x+?)-(?P=π)(?(π)!|\?)(?!.)", 0, "😀:xx-xx!"),
        (rb"\A(?>\xff|[^x]){1,2}\Z", 0, b"\xff\0"),
        (r"^[A-Z]++\s*(\d+)$", re.I, "K ３"),
        (rb"(a)[^x]\1", re.I | re.L, b"A\xffa"),
        (r"\N{SNOWMAN}|[π\d]", 0, "π☃"),
        (r"(?P<z>)|(a)", 0, "a"),
        (r"head(?:er|s)|heading|head", 0, "header heading head"),
        ('abab(?=["#])', 0, 'ababab"'),
    ]
    invalid = [("汉(?P<名>[z-a])", 0), ("(?<=a*)b", 0),
               (rb"\N{LF}", re.I), ("(?P<π>a)".encode(), 0), ("", re.L)]
    with tempfile.TemporaryDirectory() as tmp:
        source, binary = Path(tmp) / "main.lang", Path(tmp) / "app"
        (Path(tmp) / "report.lang").write_bytes((ROOT / "tools/regex-driver.lang").read_bytes())
        cli = [compiler, "--std-root", ROOT / "std"]
        statements = ["import /regex as rx;", "import ./report as d;", "fn main() -> void {"]
        expected = []
        for p, flags, text in inputs:
            data = ", ".join(map(str, raw(text)))
            mode = "true" if isinstance(p, bytes) else "false"
            statements.append(f"    d::report({literal(p, flags)}, &[{data}], {mode});")
            expected.append(oracle(case("finditer", p, text, flags=flags)))
        source.write_text("\n".join([*statements, "}"]), encoding="utf-8")
        for backend in ("interpreter", "native"):
            command = [*cli, "run", "--meta-checks", source]
            if backend == "native":
                subprocess.run([*cli, "build", source, "-O2", "-o", binary], check=True)
                command = [binary]
            lines = subprocess.check_output(command).decode("ascii").splitlines()
            for item, want, line in zip(inputs, expected, lines, strict=True):
                if want != line.rstrip():
                    raise AssertionError(f"{backend} {item!r} expected {want!r}, got {line!r}")
            print(f"{len(inputs)} literals passed on {backend}", flush=True)
        for p, flags in invalid:
            source.write_text(f"import /regex as rx;\nfn main() -> void {{ let p = {literal(p, flags)}; }}",
                              encoding="utf-8")
            result = subprocess.run([*cli, "check", source], capture_output=True, encoding="utf-8")
            message = re.search(r"invalid regular expression at byte (\d+):", result.stderr)
            want = oracle(case("compile", p, flags=flags))
            if result.returncode != 1 or not message or want not in ("E", f"E {message[1]}"):
                raise AssertionError(f"{p!r} expected {want!r}, got {result.stderr}")
        print(f"{len(invalid)} invalid literals rejected at compile time")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/some-lang")
    parser.add_argument("--binary", type=Path, help="reuse a native build of tools/regex-driver.lang")
    parser.add_argument("--cpython", type=Path, help="also collect inputs from this CPython checkout")
    parser.add_argument("--literals", action="store_true",
                        help="also check compile-time patterns on both backends")
    parser.add_argument("--seed", type=int, default=0x5eed)
    parser.add_argument("--random", type=int, default=3000, help="number of generated inputs")
    args = parser.parse_args()
    if sys.version_info[:2] < (3, 14) or sys.implementation.name != "cpython":
        parser.error("use CPython 3.14 or later for the re reference")
    locale.setlocale(locale.LC_CTYPE, "C")
    warnings.simplefilter("ignore", FutureWarning)
    if args.literals:
        check_literals(args.compiler)
    rows = dict.fromkeys(examples())
    rows.update(dict.fromkeys(combinations()))
    rows.update(dict.fromkeys(large_inputs()))
    rows.update(dict.fromkeys(generated(args.seed, args.random)))
    if args.cpython:
        from regex_cpython import cases
        rows.update(dict.fromkeys(cases(args.cpython)))
    print(f"Seed {args.seed}, {len(rows)} distinct inputs", dict(Counter(r[0] for r in rows)), flush=True)
    if args.binary:
        return compare(args.binary.resolve(), rows)
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "regex-driver"
        source = ROOT / "tools/regex-driver.lang"
        subprocess.run([args.compiler, "--std-root", ROOT / "std", "build",
                        source, "-O2", "-o", binary], check=True)
        return compare(binary, rows)


if __name__ == "__main__":
    sys.exit(main())
