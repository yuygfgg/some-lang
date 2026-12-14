# Regular expressions with `/regex`

Use `import /regex as re;` for the [CPython 3.14 `re` dialect](https://docs.python.org/3.14/library/re.html).
Both entry points produce an owned `re::Pattern`. Reuse it for as many subjects
as needed. The compiler bundles the parser, matcher and Unicode data as
some-lang source. Building and using a pattern requires no Python installation.

## A pattern known at compile time

Write a raw fragment after `@(re::literal)` so backslashes go straight to the
regex parser. The fragment includes all the whitespace between the quotes.

```some-lang
import /regex as re;

fn extract(text: &[u8]) -> Result<void, re::Error> {
    let p = @(re::literal) r#"(?P<key>\w+)=(?P<value>\d+)"#;
    let @it = p.re::finditer(text)?;
    for (m in &mut it) {
        let line = m.re::expand(r#"\g<key> -> \g<value>\n"#)?;
        print(&line[..]);
    }
    Result::Ok(())
}

fn main() -> void {
    match (extract("items=12, 猫=３")) {
        Result::Ok(()) => {},
        Result::Err(e) => print(e.message),
    }
}
```

```output
items -> 12
猫 -> ３
```

The [source transformation](../meta/README.md) runs the same parser as
`compile` and reports a bad pattern at its original source location. It emits
ordinary constructors for the instructions, character sets, group names and
literal prefix table. The generated expression builds the owned arrays at
runtime and skips parsing. Place it outside loops to reuse those arrays.
`some-lang dump expanded main.lang` shows the result. The generated imports,
`precompiled` constructor and instruction layout are internal to the library.

## A pattern supplied at runtime

```some-lang
import /regex as re;

fn redact(pattern: &[u8], text: &[u8]) -> Result<Array<u8>, re::Error> {
    let p = re::compile_flags(pattern, re::ignorecase() | re::ascii())?;
    re::sub(&p, r#"\1=***"#, text)
}

fn main() -> void {
    match (redact(r#"(key|token)=\w+"#, "KEY=red mode=test token=blue")) {
        Result::Ok(data) => { print(&data[..]); print("\n"); },
        Result::Err(e) => {
            print(e.message);
            print(" at byte ");
            print_i64(e.offset as i64);
        },
    }
}
```

```output
KEY=*** mode=test token=***
```

Use `re::compile(pattern)` for default flags. Compilation takes a `&[u8]` and
returns `Result<re::Pattern, re::Error>`. The caller can release the pattern
buffer immediately afterwards.

To match arbitrary bytes, use `re::compile_bytes(data)` or
`re::compile_bytes_flags(data, flags)`. All four compile-time forms produce
the same `Pattern` type.

```text
let word = @(re::literal) r#"\w+"#;
let label = @(|f| re::literal_flags(f, re::ignorecase())) r#"abc"#;
let header = @(re::bytes_literal) r#"\xff+"#;
let any = @(|f| re::bytes_literal_flags(f, re::dotall())) r#".+"#;
```

The flag functions return `u32` masks with Python's numeric values. Combine
them with `|`. A transformation closure can access imports exposed to the
header. It cannot capture local variables in the target program.

| Flag | Inline | Effect |
| --- | --- | --- |
| `ignorecase()` | `i` | Match without regard to case |
| `multiline()` | `m` | Let `^` and `$` match line boundaries |
| `dotall()` | `s` | Let `.` match a newline |
| `verbose()` | `x` | Ignore unescaped whitespace and line comments outside sets |
| `ascii()` | `a` | Use ASCII classes, boundaries and case comparisons |
| `unicode()` | `u` | Use Unicode rules, the text default |
| `locale()` | `L` | Use the C locale for byte patterns |

## Matching and captures

The following calls take a borrowed pattern and a `&[u8]` subject. All return
`Result<_, re::Error>`. In a function with that error type, use
`re::search(&p, text)?` or the equivalent `p.re::search(text)?`.

| Call | Success value |
| --- | --- |
| `search(&p, text)` | `Option<Match>` at the first matching position |
| `match_prefix(&p, text)` | `Option<Match>` at the starting position. Python calls this `match`, a keyword in some-lang |
| `fullmatch(&p, text)` | `Option<Match>` spanning the entire input window |
| `is_match(&p, text)` | `bool` for whether a search succeeds |
| `finditer(&p, text)` | A `Matches` iterator of non-overlapping matches. Use `it.next()` or `for (m in &mut it)` with a mutable binding |
| `findall(&p, text)` | An `Array<Array<&[u8]>>`. Each row holds the whole match if there are no groups, otherwise one slice per group. Absent groups yield empty slices |
| `split(&p, text, maxsplit)` | An `Array<Option<&[u8]>>` of intervening pieces and delimiter captures. Absent captures yield `None`. Zero allows all splits |

`search_in`, `match_in`, `fullmatch_in`, `finditer_in` and `findall_in` take
two further `usize` arguments, `pos` and `endpos`. The bounds are clamped
to the subject length. The end is exclusive. Anchors, lookbehind and word
boundaries can still inspect the prefix before `pos`. After an empty match,
a nonempty alternative can start at the same position.

A `Match` borrows both the pattern and subject and can outlive its iterator.
Its public fields `pos` and `endpos` describe the original search window.
Groups start at 1. Group 0 is the whole match.

| Call | Value |
| --- | --- |
| `flags(&p)`, `is_bytes(&p)`, `group_count(&p)` | Effective global flags, byte mode and number of capturing groups |
| `groupindex(&p, name)`, `groupname(&p, id)` | Look up an index or UTF-8 name, returning `Option` |
| `pattern(&m)`, `subject(&m)` | Original `&Pattern` and subject slice |
| `whole(&m)` | Matched slice |
| `group(&m, id)`, `named(&m, name)` | `Option<&[u8]>`. An unknown or absent group yields `None`. An empty capture yields `Some("")` |
| `groups(&m)`, `groupdict(&m)` | An array of optional captures, or an array of (name, optional capture) pairs in declaration order |
| `start(&m, id)`, `end(&m, id)`, `span(&m, id)` | Optional start, end or pair of positions. Text counts Unicode code points and byte patterns count bytes |
| `byte_span(&m, id)` | Optional pair of byte offsets suitable for slicing the original subject |
| `lastindex(&m)`, `lastgroup(&m)` | Optional index and name of the last group to finish capturing |

For example, matching `(猫)` against `"x猫"` gives `Some((1, 2))` for
`span(&m, 1)` and `Some((1, 4))` for `byte_span(&m, 1)`.

## Using iterator adapters

`Matches` implements `Iterator`. Adapters from [`/iter`](../iter/README.md)
can consume the matches directly. Here `take(2)` stops before the tax amount.

```some-lang
import /regex as re;
import /iter;

fn subtotal(text: &[u8]) -> Result<i64, re::Error> {
    let p = @(re::literal) r#"[0-9]+"#;
    let total = p.re::finditer(text)?
        .take(2)
        .map(|m| {
            match (parse_i64(m.re::whole())) {
                Result::Ok(n) => n,
                Result::Err(_) => abort(),
            }
        })
        .fold(0, |sum, n| sum + n);
    Result::Ok(total)
}

fn main() -> void {
    match (subtotal("food 19, drinks 23, tax 5")) {
        Result::Ok(n) => { print_i64(n); print("\n"); },
        Result::Err(e) => print(e.message),
    }
}
```

```output
42
```

## Replacements

- `sub(&p, template, text)` replaces all matches. `expand(&m, template)`
  expands one match. Each returns `Result<Array<u8>, Error>`.
- `subn(&p, template, text, count)` returns
  `Result<(Array<u8>, usize), Error>` including the number of substitutions.
  Zero means unlimited.
- `sub_with` and `subn_with` take a `fn(&Match) -> Array<u8>` in place of the
  template. Each callback result is inserted literally.
- A template supports `\1`, `\g<name>`, `\g<0>`, octal escapes and escaped
  control characters. A group that did not participate contributes no bytes.
  Templates are checked even if the subject has no matches.
- `escape(data)` returns an `Array<u8>` for inserting literal text into a
  **pattern**. Use a callback for literal replacement data.

## Dialect and execution

Patterns support alternation, negated sets and ranges, Unicode properties
through `\d`, `\s`, `\w` and their inverses, escapes including `\N{...}`,
anchors, word boundaries, comments, named and numbered groups and
backreferences, group conditions, lookahead and fixed-width lookbehind.
Greedy, lazy and possessive repetitions, atomic groups, global flags and
scoped flag changes such as `(?i-s:...)` are supported. As in Python 3.14,
`\z` and `\Z` both require the exact end and `\B` can match empty input.

Text uses strict [UTF-8](../utf8/README.md) and [Unicode 16](../unicode/README.md)
without normalization. Lone surrogates cannot occur in a text subject.
Byte patterns accept any byte, require ASCII group names and reject Unicode
escapes. Use `\xff` in a byte literal fragment to express a raw byte.
Locale matching is fixed to the C locale. The library rejects unsupported
flags including `DEBUG` and `TEMPLATE` and emits no Python warnings.
Errors give a zero-based **byte offset** in the pattern, template or subject
and a short message. Messages omit dynamic details such as group names.

The matcher uses an explicit backtracking stack. It skips impossible starting
positions using minimum width, a leading character test or a Knuth–Morris–Pratt
table for an exact prefix. Alternatives can share a common prefix even when
the branches differ in length. Within a repeat, single-character alternatives
that leave the same position and captures try their common continuation
only once. For a pattern compiled to an exact literal, `is_match` scans the
subject in constant extra space. Text mode still checks the whole subject
for malformed UTF-8.

Patterns with overlapping alternatives or nested
repetitions can still require exponential time. Bound untrusted inputs.
The CLI interpreter's instruction limit also applies to matching.

## Checking compatibility

The [differential tests](../../tools/test-regex.py) use a CPython 3.14
interpreter to compare flags, captures, spans, replacements and error
positions. Pass a [CPython 3.14.6 checkout](https://github.com/python/cpython/tree/v3.14.6)
to include bounded inputs extracted from `Lib/test/test_re.py` and
`Lib/test/re_tests.py`. From the repository root run

```sh
cargo build --release --locked
python3 -B tools/test-regex.py --literals --cpython /path/to/cpython --random 30000
```

[Standard library](../README.md) · [Source transformations](../../docs/meta.md)
