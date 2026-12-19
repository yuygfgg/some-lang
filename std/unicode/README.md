# Unicode characters with `/unicode`

Use `/unicode` for properties of individual code points, case comparisons,
identifier validation and character names. The tables use Unicode 16.0.0
and follow the text conventions of CPython 3.14.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Scalar tests](#scalar-tests) | [`is_alpha`](#is_alpha) · [`is_alnum`](#is_alnum) · [`is_decimal`](#is_decimal) · [`is_space`](#is_space) · [`is_identifier_start`](#is_identifier_start) · [`is_identifier_continue`](#is_identifier_continue) |
| [Names and identifiers](#names-and-identifiers) | [`is_identifier`](#is_identifier) · [`lookup`](#lookup) |
| [Case mapping and comparison](#case-mapping-and-comparison) | [`lower`](#lower) · [`upper_first`](#upper_first) · [`case_equal`](#case_equal) · [`case_in_range`](#case_in_range) |

[Look up a character](#lookup) · [Standard library](../README.md) · [UTF-8 decoding](../utf8/README.md)

## Scalar tests

Pass a code point, such as the first component returned by
[`decode`](../utf8/README.md#decode). The six single-character tests return `false` for
surrogates and values above U+10FFFF.

### `is_alpha`

Test the Unicode letter categories.

`fn is_alpha(c: u32) -> bool`

**Args**
- `c` — One code point to classify.

**Returns** — `true` for uppercase, lowercase, titlecase, modifier and other letters. An
underscore or a combining mark alone fails this test.

**Example** — U+0041 (`A`) passes `is_alpha` and `is_alnum`. U+0037 (`7`) passes `is_alnum`
and `is_decimal`. U+005F (`_`) passes both identifier position tests but fails `is_alnum`.

### `is_alnum`

Test for a letter or a numeric character.

`fn is_alnum(c: u32) -> bool`

**Args** — Same as [`is_alpha`](#is_alpha).

**Returns** — `true` for letters and Unicode numeric characters. This includes fractions and
superscript digits. An underscore returns `false`.

### `is_decimal`

Test for a decimal digit.

`fn is_decimal(c: u32) -> bool`

**Args** — Same as [`is_alpha`](#is_alpha).

**Returns** — `true` for a Unicode decimal digit, including digits outside ASCII. A fraction
can pass `is_alnum` and still fail this test.

### `is_space`

Recognize Python-style whitespace.

`fn is_space(c: u32) -> bool`

**Args** — Same as [`is_alpha`](#is_alpha).

**Returns** — `true` for a space separator or a character with bidirectional class WS, B or
S. This includes tabs and line breaks.

### `is_identifier_start`

Check the first position of a Python-style identifier.

`fn is_identifier_start(c: u32) -> bool`

**Args** — Same as [`is_alpha`](#is_alpha).

**Returns** — `true` for underscore or an XID_Start character. Decimal digits fail at this
position.

### `is_identifier_continue`

Check a later identifier position.

`fn is_identifier_continue(c: u32) -> bool`

**Args** — Same as [`is_alpha`](#is_alpha).

**Returns** — `true` for an XID_Continue character. Digits and some combining marks are
valid here.

## Names and identifiers

### `is_identifier`

Check the character rules for a whole identifier.

`fn is_identifier(name: &[u8]) -> bool`

**Args**
- `name` — UTF-8 bytes of the proposed name without delimiters.

**Returns** — `true` when the first scalar passes `is_identifier_start` and each later
scalar passes `is_identifier_continue`. Empty or malformed input returns `false`. Keywords
can pass.

**See also** — [`meta::is_identifier`](../meta/README.md#is_identifier) checks names for
generated some-lang code.

### `lookup`

Resolve a Unicode character name or alias.

`fn lookup(name: &[u8]) -> Option<u32>`

**Args**
- `name` — An ASCII name of 1 to 88 bytes. ASCII letter case is ignored. Preserve spaces and
  punctuation.

**Returns** — `Some(code)` for a single named scalar. Empty, unknown or oversized names and
names for multi-scalar sequences give `None`.

**Example — resolve a name, encode the result and test the identifier**

```some-lang
import /fmt as fmt;
import /unicode as u;
import /utf8 as utf8;
import /unwrap;

fn main() -> void {
    let @text = array::<u8>();
    let cp = u::lookup("Greek small letter pi").unwrap();
    if (!utf8::append_scalar(&mut text, cp)) { abort(); }
    if (u::is_identifier(&text[..])) { @(fmt::println) { &text[..] }; }
    if (u::case_in_range(0x212a, 65, 90)) { @(fmt::println) { "Kelvin sign matches A-Z" }; }
}
```

```output
π
Kelvin sign matches A-Z
```

## Case mapping and comparison

### `lower`

Apply the simple lowercase mapping.

`fn lower(c: u32) -> u32`

**Args**
- `c` — One code point, such as U+0130.

**Returns** — One mapped code point, U+0069 in this example. Values without a mapping pass
through unchanged.

### `upper_first`

Read the first scalar of the uppercase expansion.

`fn upper_first(c: u32) -> u32`

**Args** — Same as [`lower`](#lower).

**Returns** — The first uppercase scalar, or the original value when unmapped. For U+00DF
the uppercase expansion is `SS` and the result is `83`.

### `case_equal`

Compare two units with the case rules used by [`/regex`](../regex/README.md#ignorecase).

`fn case_equal(a: u32, b: u32) -> bool`

**Args**
- `a` — First code point.
- `b` — Second code point.

**Returns** — `true` for identical or case-equivalent values. This includes the two
lowercase Greek sigmas. The operation compares one unit per side.

The uppercase and lowercase forms need not have the same simple lowercase
mapping. For example, the two lowercase Greek sigmas have distinct `lower` results.
Comparisons do not normalize text or expand one scalar into several.

### `case_in_range`

Check whether any case equivalent falls in a closed interval.

`fn case_in_range(c: u32, lo: u32, hi: u32) -> bool`

**Args**
- `c` — Candidate code point. The original value also participates.
- `lo` — Smallest accepted code point, inclusive.
- `hi` — Largest accepted code point, inclusive.

**Returns** — `true` if a candidate lies between the bounds. Reversed bounds return `false`.
U+212A matches the range `65` through `90` via `K`.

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

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [UTF-8 decoding](../utf8/README.md)
