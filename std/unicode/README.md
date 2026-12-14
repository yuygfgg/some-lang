# Unicode characters with `/unicode`

Use `/unicode` for properties of individual code points, case comparisons,
identifier validation and character names. The tables use Unicode 16.0.0
and follow the text conventions of CPython 3.14.

```some-lang
import /unicode as u;
import /utf8 as utf8;

fn main() -> void {
    let @text = array::<u8>();
    match (u::lookup("Greek small letter pi")) {
        Option::Some(cp) => {
            if (!utf8::append_scalar(&mut text, cp)) { abort(); }
        },
        Option::None => abort(),
    }
    if (u::is_identifier(&text[..])) { print(&text[..]); print("\n"); }
    if (u::case_in_range(0x212a, 65, 90)) { print("Kelvin sign matches A-Z\n"); }
}
```

```output
π
Kelvin sign matches A-Z
```

## Character properties

All code points below have type `u32`. The property tests return `false`
for surrogates and values above U+10FFFF.

| Call | Meaning |
| --- | --- |
| `is_alpha(c)` | A Unicode letter according to Python's `str.isalpha()` |
| `is_alnum(c)` | Alphabetic or numeric, including fractions such as ¼ |
| `is_decimal(c)` | A decimal digit, including decimal digits outside ASCII |
| `is_space(c)` | Whitespace according to Python's `str.isspace()` |
| `is_identifier_start(c)` | A valid first identifier character, including underscore |
| `is_identifier_continue(c)` | A valid subsequent character, including decimal digits and some combining marks |
| `is_identifier(name)` | Check a UTF-8 `&[u8]` with the rules of `str.isidentifier()`. Empty or malformed input returns `false`. Keywords pass the same character checks |
| `lookup(name)` | Resolve an ASCII character name or alias case-insensitively. Returns `Option<u32>`. Unknown names and named sequences of several characters return `None` |

## Case comparisons

`lower(c)` gives the simple lowercase value of a single code point. For
example, U+0130 maps to U+0069. Unmapped values are unchanged.
`upper_first(c)` returns the first code point of the uppercase expansion.
For example, the uppercase form of ß is SS, so `upper_first(0xdf)` is 83.

`case_equal(a, b)` tests the case equivalences used for literal characters
by Python's `re.IGNORECASE`. This includes extra pairs such as the Greek
small sigma and final sigma. Those two letters have distinct `lower` values.
`case_in_range(c, lo, hi)` checks whether any equivalent of `c` falls inside
the inclusive interval. Both operations work one code point at a time,
without normalization or multi-character expansions.

## Rebuilding and verifying the tables

The SDK includes the generated tables under the
[Unicode license](Unicode.LICENSE). The library runs in ordinary programs
and compile-time transformations without external dependencies. To regenerate
the data, use CPython 3.14 and the Unicode 16.0.0 UCD file `NameAliases.txt`.
Add `--check` to compare the generated data with the SDK without writing
files. The differential test also needs a native-capable some-lang release
build. Both tools default to `/usr/share/unicode/ucd/NameAliases.txt`.

```sh
python3 tools/generate-unicode.py --aliases /path/to/NameAliases.txt
python3 tools/test-unicode.py --aliases /path/to/NameAliases.txt
```

[Standard library](../README.md) · [UTF-8 decoding](../utf8/README.md)
