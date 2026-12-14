"""Compare /utf8 and /unicode exhaustively with CPython 3.14."""
import argparse
import _sre
from pathlib import Path
import re
import subprocess
import tempfile
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
PROGRAM = r"""
import /utf8 as utf8;
import /unicode as u;
import /io as io;

fn put(out: &mut Array<u8>, cp: u32) -> void {
    push(out, (cp & 255) as u8);
    push(out, ((cp >> 8) & 255) as u8);
    push(out, (cp >> 16) as u8);
}

fn properties(out: &mut Array<u8>) -> void {
    let @buf = array::<u8>();
    for (i in 0..0x110000) {
        let cp = i as u32;
        let @p: u8 = 0;
        if (u::is_alnum(cp)) { p += 1; }
        if (u::is_decimal(cp)) { p += 2; }
        if (u::is_space(cp)) { p += 4; }
        if (u::is_identifier_start(cp)) { p += 8; }
        if (u::is_identifier_continue(cp)) { p += 16; }
        if (u::is_alpha(cp)) { p += 32; }
        push(out, p);
        put(out, u::lower(cp));
        put(out, u::upper_first(cp));
        clear(&mut buf);
        if (utf8::append_scalar(&mut buf, cp)) {
            match (utf8::decode(&buf[..], 0)) {
                Result::Ok((value, n)) => {
                    if (cp != value || n != len(&buf[..])) { abort(); }
                },
                Result::Err(_) => abort(),
            }
        } else if (cp < 0xd800 || cp > 0xdfff) { abort(); }
        for (b in &buf[..]) { push(out, *b); }
    }
}

fn cases(out: &mut Array<u8>, data: &[u8]) -> void {
    let @points = array::<u32>();
    let @pos: usize = 0;
    while (pos < len(data)) {
        match (utf8::decode(data, pos)) {
            Result::Ok((cp, n)) => { push(&mut points, cp); pos += n; },
            Result::Err(_) => abort(),
        }
    }
    for (i in 0..len(&points[..])) {
        let lo = points[i];
        let hi = if (i+1 < len(&points[..])) { points[i+1] } else { lo };
        for (c in &points[..]) {
            let @mask: u8 = 0;
            if (u::case_equal(*c, lo)) { mask += 1; }
            if (u::case_in_range(*c, lo, hi)) { mask += 2; }
            push(out, mask);
        }
    }
}

fn run() -> Result<void, io::IoError> {
    let @scratch = array::<u8>();
    for (i in 0..8192) { push(&mut scratch, 0); }
    let data = io::read_to_end(io::stdin(), &mut scratch[..])?;
    let @out = array::<u8>();
    properties(&mut out);
    let @start: usize = 0;
    for (i in 0..len(&data[..])) {
        if (data[i] == 10) {
            if (start == 0) { cases(&mut out, &data[..i]); }
            else {
                match (u::lookup(&data[start..i])) {
                    Option::Some(cp) => put(&mut out, cp),
                    Option::None => put(&mut out, 0xffffff),
                }
            }
            start = i + 1;
        }
    }
    io::write_all(io::stdout(), &out[..])
}

fn main() -> void {
    match (run()) { Result::Ok(()) => {}, Result::Err(_) => abort(), }
}
"""


def character_names(aliases):
    for cp in range(0x110000):
        name = unicodedata.name(chr(cp), None)
        if name:
            yield name.lower() if cp % 2 else name
        elif 0x17000 <= cp < 0x19000:
            yield f"tangut ideograph-{cp:x}"
    for line in aliases.read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            yield line.split(";")[1]
    yield from ["", "unknown", "LATIN CAPITAL LETTER A ", "LATIN CAPITAL LETTER",
                "CJK UNIFIED IDEOGRAPH-04E00", "CJK UNIFIED IDEOGRAPH-2A6E0",
                "HANGUL SYLLABLE ", "KEYCAP NUMBER SIGN", "VS257", "a" * 100]


def lookup(name):
    try:
        return ord(unicodedata.lookup(name))
    except (KeyError, TypeError):
        return 0xffffff


def compare(binary, aliases):
    points = "".join(chr(c) for c in range(0x110000)
                     if _sre.unicode_iscased(c) or c in (32, 33, 48, 95, 255, 0x10ffff))
    names = list(character_names(aliases))
    payload = (points + "\n" + "\n".join(names) + "\n").encode()
    result = subprocess.run([binary], input=payload, stdout=subprocess.PIPE, check=True).stdout
    i = 0
    for cp in range(0x110000):
        c = chr(cp)
        flags = (int(c.isalnum()) | int(c.isdecimal()) << 1 | int(c.isspace()) << 2 |
                 int(c.isidentifier()) << 3 | int(("a" + c).isidentifier()) << 4 |
                 int(c.isalpha()) << 5)
        expected = bytes([flags]) + _sre.unicode_tolower(cp).to_bytes(3, "little")
        expected += ord(c.upper()[0]).to_bytes(3, "little")
        expected += c.encode("utf8", "ignore")
        if result[i:i+len(expected)] != expected:
            raise AssertionError(f"U+{cp:04X}: {result[i:i+len(expected)]!r} != {expected!r}")
        i += len(expected)
    print("UTF-8, properties and case mappings agree for all 1,114,112 code points")
    n = len(points)
    for k, lo in enumerate(points):
        hi = points[min(k+1, n-1)]
        expected = bytearray(n)
        for m in re.finditer(re.escape(lo), points, re.I):
            expected[m.start()] |= 1
        for m in re.finditer(f"[{re.escape(lo)}-{re.escape(hi)}]", points, re.I):
            expected[m.start()] |= 2
        if result[i:i+n] != expected:
            for j, c in enumerate(points):
                if result[i+j] != expected[j]:
                    raise AssertionError(f"case pair/range {lo!a}..{hi!a} with {c!a}")
        i += n
    print(f"Literal and inclusive range comparisons agree for {n*n:,} pairs")
    for name in names:
        cp = lookup(name)
        if result[i:i+3] != cp.to_bytes(3, "little"):
            raise AssertionError(f"{name!r}: {int.from_bytes(result[i:i+3], 'little')} != {cp}")
        i += 3
    assert i == len(result)
    print(f"{len(names):,} names, aliases and invalid names agree")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/some-lang")
    parser.add_argument("--aliases", type=Path,
                        default=Path("/usr/share/unicode/ucd/NameAliases.txt"))
    args = parser.parse_args()
    if unicodedata.unidata_version != "16.0.0":
        raise SystemExit("Use CPython 3.14 with Unicode 16.0.0")
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "main.lang"
        binary = Path(tmp) / "main"
        source.write_text(PROGRAM, encoding="utf-8")
        subprocess.run([args.compiler, "--std-root", ROOT / "std", "build", source,
                        "-O2", "-o", binary], check=True)
        compare(binary, args.aliases)
