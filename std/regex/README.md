# Regular expressions with `/regex`

Use `import /regex as re;` for the [CPython 3.14 `re` dialect](https://docs.python.org/3.14/library/re.html).
The SDK supplies the matcher and Unicode tables. Only the compatibility tests need Python.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Runtime patterns](#runtime-patterns) | [`Pattern`](#pattern-struct) · [`Error`](#error-struct) · [`compile`](#compile) · [`compile_flags`](#compile_flags) · [`compile_bytes`](#compile_bytes) · [`compile_bytes_flags`](#compile_bytes_flags) · [`escape`](#escape) |
| [Compile-time literals](#compile-time-literals) | [`literal`](#literal) · [`literal_flags`](#literal_flags) · [`bytes_literal`](#bytes_literal) · [`bytes_literal_flags`](#bytes_literal_flags) |
| [Flag masks](#flag-masks) | [`ignorecase`](#ignorecase) · [`locale`](#locale) · [`multiline`](#multiline) · [`dotall`](#dotall) · [`unicode`](#unicode) · [`verbose`](#verbose) · [`ascii`](#ascii) |
| [Inspect a pattern](#inspect-a-pattern) | [`flags`](#flags) · [`is_bytes`](#is_bytes) · [`group_count`](#group_count) · [`groupindex`](#groupindex) · [`groupname`](#groupname) |
| [Search a complete subject](#search-a-complete-subject) | [`search`](#search) · [`match_prefix`](#match_prefix) · [`fullmatch`](#fullmatch) · [`finditer`](#finditer) · [`findall`](#findall) |
| [Windowed searches](#windowed-searches) | [`search_in`](#search_in) · [`match_in`](#match_in) · [`fullmatch_in`](#fullmatch_in) · [`finditer_in`](#finditer_in) · [`findall_in`](#findall_in) |
| [Tests and splitting](#tests-and-splitting) | [`is_match`](#is_match) · [`split`](#split) |
| [Match lifetime and positions](#match-lifetime-and-positions) | [`Matches`](#matches-struct) · [`Match`](#match-struct) · [`pattern`](#pattern) · [`subject`](#subject) · [`span`](#span) · [`byte_span`](#byte_span) · [`start`](#start) · [`end`](#end) |
| [Capture contents](#capture-contents) | [`whole`](#whole) · [`group`](#group) · [`named`](#named) · [`groups`](#groups) · [`groupdict`](#groupdict) · [`lastindex`](#lastindex) · [`lastgroup`](#lastgroup) |
| [Replacement](#replacement) | [`expand`](#expand) · [`sub`](#sub) · [`subn`](#subn) · [`sub_with`](#sub_with) · [`subn_with`](#subn_with) |
| [Compiled pattern exports](#compiled-pattern-exports) | [`parse::compile`](#parsecompile) · [`precompiled`](#precompiled) · [`Program`](#program-struct) · [`Name`](#name-struct) · [`Category`](#category-enum) · [`Term`](#term-enum) · [`Anchor`](#anchor-enum) · [`Mode`](#mode-enum) · [`Op`](#op-enum) · [`unlimited`](#unlimited) · [`unset`](#unset) · [`Hit`](#hit-struct) |

[Text literal](#literal) · [Runtime pattern](#compile_flags) · [Iterator example](#finditer) · [Standard library](../README.md) · [Source transformations](../../docs/meta.md)

## Runtime patterns

The path `/regex/pattern` exports the pattern, search, match and flag operations. Import
`/regex` for the complete application API, including transformations and replacements.

### `Pattern` struct

An owned, reusable regular expression. Its mode determines whether a matching unit is a
Unicode scalar or one byte. Compiling copies all necessary pattern data. Matches and
iterators borrow this owner.

Supported syntax includes alternation, sets, ranges, named groups, backreferences,
conditionals, lookahead, fixed-width lookbehind, atomic groups, possessive
repetition and scoped flags. Both `\z` and `\Z` require the exact end. `\B`
can match empty input. Text uses Unicode 16 without normalization.

Overlapping alternatives or nested repetitions can take exponential time.
Bound untrusted inputs. The interpreter's instruction limit applies to matching.

### `Error` struct

Describe a failed compilation, subject conversion or replacement.

**Fields**
- `offset: usize` — Zero-based byte position in the offending input, even in text mode. The
  end position can indicate missing syntax.
- `message: &[u8]` — Short borrowed explanation. Keep the input and operation name alongside
  the error to identify its source.

### `compile`

Compile a text expression with default options.

`fn compile(pattern: &[u8]) -> Result<Pattern, Error>`

**Args**
- `pattern` — UTF-8 pattern bytes. A raw string keeps backslashes literal for the regex parser.

**Returns** — `Ok(p)` with Unicode matching enabled unless overridden in the pattern.

**Errors** — `Err(e)` for invalid UTF-8 or regex syntax.

### `compile_flags`

Compile a text pattern with global options.

`fn compile_flags(pattern: &[u8], flags: u32) -> Result<Pattern, Error>`

**Args**
- `pattern` — UTF-8 expression to parse.
- `flags` — Bitwise combination of flag masks. Zero uses the text defaults.

**Returns** — `Ok(p)` with the effective global flags. Inline scoped modifiers apply only
inside their groups.

**Errors** — Rejects invalid syntax, malformed UTF-8, unsupported bits, `locale` and the
combination of `ascii` with `unicode`.

**Example — redact matching keys using two flags**

```some-lang
import /fmt as fmt;
import /regex as re;

fn redact(pattern: &[u8], text: &[u8]) -> Result<Array<u8>, re::Error> {
    let p = re::compile_flags(pattern, re::ignorecase() | re::ascii())?;
    re::sub(&p, r#"\1=***"#, text)
}

fn main() -> void {
    match (redact(r#"(key|token)=\w+"#, "KEY=red mode=test token=blue")) {
        Result::Ok(data) => { @(fmt::println) { &data[..] }; },
        Result::Err(e) => {
            @(fmt::println) { "{} at byte {}", e.message, e.offset };
        },
    }
}
```

```output
KEY=*** mode=test token=***
```

### `compile_bytes`

Compile a pattern over individual bytes.

`fn compile_bytes(pattern: &[u8]) -> Result<Pattern, Error>`

**Args**
- `pattern` — Pattern bytes, including arbitrary non-UTF-8 data. Use ASCII names for capture
  groups.

**Returns** — `Ok(p)` using byte positions and default byte classes.

**Errors** — `Err(e)` for malformed patterns, non-ASCII group names or Unicode-only escapes.

### `compile_bytes_flags`

Compile a byte pattern with explicit options.

`fn compile_bytes_flags(pattern: &[u8], flags: u32) -> Result<Pattern, Error>`

**Args**
- `pattern` — Expression over bytes.
- `flags` — Global mask. Zero selects the byte defaults.

**Returns** — `Ok(p)` with the supplied options and any global inline changes.

**Errors** — Rejects invalid byte patterns, unknown flags, `unicode` and the combination of
`locale` with `ascii`.

### `escape`

Quote literal data for insertion into a pattern.

`fn escape(data: &[u8]) -> Array<u8>`

**Args**
- `data` — Unescaped bytes to match literally.

**Returns** — An owned array with regex metacharacters and special whitespace escaped. No
UTF-8 validation occurs. For literal replacement text use `sub_with`.

[Quick lookup](#quick-lookup)

## Compile-time literals

Here `m` refers to [`/meta`](../meta/README.md). The source transformation parses the
fragment at compile time. Its generated expression constructs a `Pattern` directly at run
time.

### `literal`

Check a fixed Unicode pattern during compilation.

`fn literal(f: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args**
- `f` — Pattern fragment, including all whitespace within its delimiters.

**Returns** — `Ok(expansion)` constructing the same pattern as `compile` with default flags.

**Errors** — `Err(m::Error)` pointing at the failed pattern position.

**Example — extract named captures from Unicode text**

```some-lang
import /fmt as fmt;
import /regex as re;

fn extract(text: &[u8]) -> Result<void, re::Error> {
    let p = @(re::literal) r#"(?P<key>\w+)=(?P<value>\d+)"#;
    let @it = p.re::finditer(text)?;
    for (m in &mut it) {
        let line = m.re::expand(r#"\g<key> -> \g<value>"#)?;
        @(fmt::println) { &line[..] };
    }
    Result::Ok(())
}

fn main() -> void {
    match (extract("items=12, café=３")) {
        Result::Ok(()) => {},
        Result::Err(e) => { @(fmt::println) { e.message }; },
    }
}
```

```output
items -> 12
café -> ３
```

Raw fragments pass backslashes directly to the parser. Construct the pattern
once outside a loop to reuse its arrays.

### `literal_flags`

Check a fixed text pattern with options.

`fn literal_flags(f: &m::Fragment, flags: u32) -> Result<m::Expansion, m::Error>`

**Args**
- `f` — Source fragment containing the expression.
- `flags` — Text-mode flag mask computed by the transformation header.

**Returns** — `Ok(expansion)` constructing the pattern selected by `compile_flags`.

**Errors** — Invalid syntax or incompatible text flags produce a source diagnostic.

### `bytes_literal`

Check a fixed byte pattern.

`fn bytes_literal(f: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args**
- `f` — Source fragment. Use a spelling such as `\xff` to express a non-UTF-8 byte in source.

**Returns** — `Ok(expansion)` constructing a byte pattern with default options.

**Errors** — `Err(m::Error)` for an invalid byte pattern.

### `bytes_literal_flags`

Check a fixed byte pattern with options.

`fn bytes_literal_flags(f: &m::Fragment, flags: u32) -> Result<m::Expansion, m::Error>`

**Args**
- `f` — Source fragment containing the byte expression.
- `flags` — Compile-time mask accepted by `compile_bytes_flags`.

**Returns** — `Ok(expansion)` constructing the requested byte pattern.

**Errors** — Invalid byte syntax or incompatible flags produce a compile-time diagnostic.

**Compare the four literal forms**

```text
let word = @(re::literal) r#"\w+"#;
let label = @(|f| re::literal_flags(f, re::ignorecase())) r#"abc"#;
let header = @(re::bytes_literal) r#"\xff+"#;
let any = @(|f| re::bytes_literal_flags(f, re::dotall())) r#".+"#;
```

[Quick lookup](#quick-lookup)

## Flag masks

Inline options use `i` for case, `m` for multiline, `s` for dotall, `x` for
verbose, `a` for ASCII, `u` for Unicode and `L` for locale. For example,
`(?i-s:...)` enables case-insensitive matching and disables dotall inside
the group. Unsupported flags include `DEBUG` and `TEMPLATE`.

Each function returns a single `u32` bit. Combine the desired bits with bitwise OR. Passing
zero enables mode defaults.

### `ignorecase`

Enable case-insensitive matching.

`fn ignorecase() -> u32`

**Returns** — `2`. Text patterns use Unicode case equivalents unless restricted to ASCII.

### `locale`

Select locale rules for word boundaries and case in byte mode.

`fn locale() -> u32`

**Returns** — `4`. This library uses the C locale. Incompatible with `ascii`.

### `multiline`

Allow line anchors inside the input.

`fn multiline() -> u32`

**Returns** — `8`. A line feed permits `^` immediately after it and `$` immediately before it.

### `dotall`

Include newlines in matches for the dot operator.

`fn dotall() -> u32`

**Returns** — `16`. This changes `.` independently of the line anchors.

### `unicode`

Select Unicode classes and case comparisons.

`fn unicode() -> u32`

**Returns** — `32`. Implicit for text patterns unless `ascii` is selected. Invalid for byte
patterns.

### `verbose`

Allow readable patterns with whitespace and comments.

`fn verbose() -> u32`

**Returns** — `64`. Ignores unescaped formatting whitespace and line comments outside
character sets.

### `ascii`

Restrict character classes, boundaries and case comparisons to ASCII.

`fn ascii() -> u32`

**Returns** — `256`. Text positions still count scalars. Incompatible with explicit
`unicode` or `locale`.

[Quick lookup](#quick-lookup)

## Inspect a pattern

### `flags`

Inspect global options.

`fn flags(p: &Pattern) -> u32 = .flags`

**Method** — `p.flags()`.

**Args**
- `p` — Compiled pattern.

**Returns** — Effective mask including defaults and global inline options. Local changes
inside groups stay local.

### `is_bytes`

Determine how to interpret positions.

`fn is_bytes(p: &Pattern) -> bool = .is_bytes`

**Method** — `p.is_bytes()`.

**Args** — Same as [`flags`](#flags).

**Returns** — `true` for byte mode and `false` for Unicode text mode.

### `group_count`

Count capturing groups.

`fn group_count(p: &Pattern) -> usize = .group_count`

**Method** — `p.group_count()`.

**Args** — Same as [`flags`](#flags).

**Returns** — Number of numbered captures, including named groups. The whole match at index
zero is excluded.

### `groupindex`

Resolve a capture name.

`fn groupindex(p: &Pattern, name: &[u8]) -> Option<usize> = .groupindex`

**Method** — `p.groupindex(name)`.

**Args**
- `p` — Pattern that defines the names.
- `name` — Exact bytes of the name without group syntax.

**Returns** — `Some(id)` with a one-based group number, or `None` for an unknown name.
Matching flags do not change name equality.

### `groupname`

Look up the name assigned to a capture number.

`fn groupname(p: &Pattern, id: usize) -> Option<&[u8]> = .groupname`

**Method** — `p.groupname(id)`.

**Args**
- `p` — Pattern owning the name bytes.
- `id` — One-based capture number.

**Returns** — `Some(name)` borrowing the name, or `None` for zero, an unknown number or an
unnamed group.

[Quick lookup](#quick-lookup)

## Search a complete subject

All subject operations check the complete input in text mode. Matches borrow both the
pattern and subject. A successful search without a match gives `Ok(None)`. An empty match
gives `Ok(Some(m))` with equal start and end positions.

### `search`

Find the first match anywhere in the subject.

`fn search(p: &Pattern, text: &[u8]) -> Result<Option<Match>, Error> = .search`

**Method** — `p.search(text)`.

**Args**
- `p` — Compiled pattern that selects text or byte mode.
- `text` — Complete UTF-8 subject in text mode, or arbitrary bytes in byte mode.

**Returns** — `Ok(Some(m))` for the leftmost match, including a zero-width match. `Ok(None)`
when no position matches.

**Errors** — Malformed UTF-8 in a text subject yields `Err(Error)` at the invalid byte sequence.

**Example** — For pattern `"cat"` and subject `"a cat"`, `search` finds span `(2, 5)`. Both
`match_prefix` and `fullmatch` give `Ok(None)`. For `"cats"`, only `fullmatch` fails.

### `match_prefix`

Test only the beginning of the subject.

`fn match_prefix(p: &Pattern, text: &[u8]) -> Result<Option<Match>, Error> = .match_prefix`

**Method** — `p.match_prefix(text)`.

**Args and errors** — Same as [`search`](#search).

**Returns** — `Ok(Some(m))` for a match starting at zero. A suffix may remain. Otherwise
`Ok(None)`.

### `fullmatch`

Require a match covering the entire subject.

`fn fullmatch(p: &Pattern, text: &[u8]) -> Result<Option<Match>, Error> = .fullmatch`

**Method** — `p.fullmatch(text)`.

**Args and errors** — Same as [`search`](#search).

**Returns** — `Ok(Some(m))` only if the match covers the whole subject. Otherwise `Ok(None)`.

### `finditer`

Enumerate non-overlapping matches in order.

`fn finditer(p: &Pattern, text: &[u8]) -> Result<Matches, Error> = .finditer`

**Method** — `p.finditer(text)`.

**Args and errors** — Same as [`search`](#search).

**Returns** — `Ok(it)` with a `Matches` cursor. Input decoding occurs now. Calling `next`
performs the searches.

**Example — sum the first two amounts with [`/iter`](../iter/README.md)**

```some-lang
import /fmt as fmt;
import /regex as re;
import /iter;
import /unwrap;

fn subtotal(text: &[u8]) -> Result<i64, re::Error> {
    let p = @(re::literal) r#"[0-9]+"#;
    let total = p.re::finditer(text)?
        .take(2)
        .map(|m| parse_i64(m.re::whole()).unwrap())
        .fold(0, |sum, n| sum + n);
    Result::Ok(total)
}

fn main() -> void {
    match (subtotal("food 19, drinks 23, tax 5")) {
        Result::Ok(n) => { @(fmt::println) { n }; },
        Result::Err(e) => { @(fmt::println) { e.message }; },
    }
}
```

```output
42
```

### `findall`

Collect one row of slices per non-overlapping match.

`fn findall(p: &Pattern, text: &[u8]) -> Result<Array<Array<&[u8]>>, Error> = .findall`

**Method** — `p.findall(text)`.

**Args and errors** — Same as [`search`](#search).

**Returns** — `Ok(rows)` in match order, empty for no matches. With no captures each row
holds group zero. Otherwise each row holds groups 1 through N. Absent groups become empty
slices.

[Quick lookup](#quick-lookup)

## Windowed searches

Both bounds clamp independently to the subject length. Lookbehind, anchors and word
boundaries can inspect the prefix before `pos`. Positions always count from the original
subject. A reversed interval has no search or full match. A prefix test can still satisfy a
zero-width assertion at `pos`.

### `search_in`

Find the leftmost match inside a window.

```text
fn search_in(
    p: &Pattern,
    text: &[u8],
    pos: usize,
    endpos: usize
) -> Result<Option<Match>, Error> = .search_in
```

**Method** — `p.search_in(text, pos, endpos)`.

**Args**
- `p` — Compiled pattern that selects text or byte mode.
- `text` — Complete UTF-8 subject in text mode, or arbitrary bytes in byte mode.
- `pos` — Earliest allowed start in Unicode scalars or bytes.
- `endpos` — Exclusive upper bound in the same units. A zero-width match can occur here.

**Returns** — `Ok(Some(m))` for the first match inside the window. `Ok(None)` if none fits.

**Errors** — Malformed UTF-8 in a text subject yields `Err(Error)` at the invalid byte sequence.

**Example** — With `"cat"` in `"a cat!"`, bounds `(2, 5)` let all three windowed tests
succeed. Expanding the window to `(2, 6)` leaves a trailing `!`, so `fullmatch_in` fails.

### `match_in`

Anchor a prefix test at a chosen position.

```text
fn match_in(
    p: &Pattern,
    text: &[u8],
    pos: usize,
    endpos: usize
) -> Result<Option<Match>, Error> = .match_in
```

**Method** — `p.match_in(text, pos, endpos)`.

**Args and errors** — Same as [`search_in`](#search_in).

**Returns** — `Ok(Some(m))` only if the match starts at `pos`. It may end before `endpos`.
Otherwise `Ok(None)`.

### `fullmatch_in`

Require an exact match of the window.

```text
fn fullmatch_in(
    p: &Pattern,
    text: &[u8],
    pos: usize,
    endpos: usize
) -> Result<Option<Match>, Error> = .fullmatch_in
```

**Method** — `p.fullmatch_in(text, pos, endpos)`.

**Args and errors** — Same as [`search_in`](#search_in).

**Returns** — `Ok(Some(m))` only if the match starts at `pos` and ends at `endpos`.
Otherwise `Ok(None)`.

### `finditer_in`

Iterate over matches within a window.

```text
fn finditer_in(
    p: &Pattern,
    text: &[u8],
    pos: usize,
    endpos: usize
) -> Result<Matches, Error> = .finditer_in
```

**Method** — `p.finditer_in(text, pos, endpos)`.

**Args and errors** — Same as [`search_in`](#search_in).

**Returns** — `Ok(it)` with a `Matches` cursor. Input decoding occurs now. Calling `next`
performs the searches.

### `findall_in`

Collect captured slices within a window.

```text
fn findall_in(
    p: &Pattern,
    text: &[u8],
    pos: usize,
    endpos: usize
) -> Result<Array<Array<&[u8]>>, Error> = .findall_in
```

**Method** — `p.findall_in(text, pos, endpos)`.

**Args and errors** — Same as [`search_in`](#search_in).

**Returns** — `Ok(rows)` in match order, empty for no matches. With no captures each row
holds group zero. Otherwise each row holds groups 1 through N. Absent groups become empty
slices.

[Quick lookup](#quick-lookup)

## Tests and splitting

### `is_match`

Check whether any position matches.

`fn is_match(p: &Pattern, text: &[u8]) -> Result<bool, Error> = .is_match`

**Method** — `p.is_match(text)`.

**Args and errors** — Same as [`search`](#search).

**Returns** — `Ok(true)` when `search` would find a match, including an empty match.
`Ok(false)` otherwise. Use `fullmatch` for whole-input validation.

### `split`

Separate the input at matching delimiters.

`fn split(p: &Pattern, text: &[u8], maxsplit: usize) -> Result<Array<Option<&[u8]>>, Error> = .split`

**Method** — `p.split(text, maxsplit)`.

**Args**
- `p` — Delimiter pattern. Capturing groups add entries to the output.
- `text` — Complete subject to partition.
- `maxsplit` — Maximum number of delimiters to consume. Zero means unlimited.

**Returns** — `Ok(parts)`. Each gap is `Some(slice)`, including empty leading and trailing
gaps. After each gap come the delimiter captures, with `None` for absent groups. The last
entry is the unsplit remainder.

**Errors** — Invalid UTF-8 in a text subject produces `Err(e)`.

[Quick lookup](#quick-lookup)

## Match lifetime and positions

Group zero always means the whole match. Other groups start at one. Missing or out-of-range
groups produce `None`. A participating empty group has equal endpoints.

### `Matches` struct

A cursor returned by `finditer` or `finditer_in`. It owns decoded units and borrows the
subject and pattern.

**Iteration** — `it.next()` advances a mutable cursor and returns `Some(m)` or `None` at
exhaustion. After an empty match, a nonempty alternative may start there. Repeated calls
after exhaustion return `None`.

### `Match` struct

One successful result. It can outlive the iterator while the original pattern and subject
remain live.

**Fields**
- `pos: usize` — Clamped start of the original search window, shared by all its matches. Use
  `start` for the actual hit.
- `endpos: usize` — Exclusive end of that window. Both fields use scalars in text mode and
  bytes in byte mode.

### `pattern`

Recover the pattern used for a match.

`fn pattern(m: &Match) -> &Pattern = .pattern`

**Method** — `m.pattern()`.

**Args**
- `m` — Match to inspect.

**Returns** — A shared reference to its original compiled pattern.

### `subject`

Recover the original input.

`fn subject(m: &Match) -> &[u8] = .subject`

**Method** — `m.subject()`.

**Args** — Same as [`pattern`](#pattern).

**Returns** — All borrowed subject bytes, including bytes outside the search window.

### `span`

Read both endpoints of a capture.

`fn span(m: &Match, id: usize) -> Option<(usize, usize)> = .span`

**Method** — `m.span(id)`.

**Args**
- `m` — The successful match.
- `id` — Group number, including zero.

**Returns** — `Some((start, end))` in scalar positions for text and byte positions for
bytes. The end is exclusive. Missing groups give `None`.

### `byte_span`

Obtain bounds suitable for slicing the subject.

`fn byte_span(m: &Match, id: usize) -> Option<(usize, usize)> = .byte_span`

**Method** — `m.byte_span(id)`.

**Args** — Same as [`span`](#span).

**Returns** — `Some((a, b))` with the capture in `subject(m)[a..b]` in either mode. Absent
groups give `None`.

**Example** — Matching `é` at the beginning of UTF-8 text gives scalar span `(0, 1)` and
byte span `(0, 2)`.

### `start`

Read the first endpoint of `span`.

`fn start(m: &Match, id: usize) -> Option<usize> = .start`

**Method** — `m.start(id)`.

**Args** — Same as [`span`](#span).

**Returns** — `Some(i)` for the inclusive start in pattern units, or `None` for a missing group.

### `end`

Read the second endpoint of `span`.

`fn end(m: &Match, id: usize) -> Option<usize> = .end`

**Method** — `m.end(id)`.

**Args** — Same as [`span`](#span).

**Returns** — `Some(i)` for the exclusive end in pattern units, or `None` for a missing group.

[Quick lookup](#quick-lookup)

## Capture contents

### `whole`

Borrow the entire matched substring.

`fn whole(m: &Match) -> &[u8] = .whole`

**Method** — `m.whole()`.

**Args**
- `m` — Successful match.

**Returns** — The subject slice for group zero. An empty slice represents a successful
zero-width match.

### `group`

Extract a capture by number.

`fn group(m: &Match, id: usize) -> Option<&[u8]> = .group`

**Method** — `m.group(id)`.

**Args** — Same as [`span`](#span).

**Returns** — `Some(bytes)` borrowing the captured subject range. `None` means an
unavailable or nonparticipating group.

### `named`

Extract a capture by name.

`fn named(m: &Match, name: &[u8]) -> Option<&[u8]> = .named`

**Method** — `m.named(name)`.

**Args**
- `m` — Successful match.
- `name` — Exact name bytes as declared by the pattern.

**Returns** — `Some(bytes)` for a participating group. Unknown and unmatched names both
yield `None`. Use `groupindex` to distinguish them.

### `groups`

Collect all numbered captures.

`fn groups(m: &Match) -> Array<Option<&[u8]>> = .groups`

**Method** — `m.groups()`.

**Args** — Same as [`whole`](#whole).

**Returns** — An owned array in group order. Entry `i` refers to group `i + 1` and contains
a borrowed slice or `None`. The whole match is excluded.

### `groupdict`

Collect name and value pairs.

`fn groupdict(m: &Match) -> Array<(&[u8], Option<&[u8]>)> = .groupdict`

**Method** — `m.groupdict()`.

**Args** — Same as [`whole`](#whole).

**Returns** — An array of `(name, value)` pairs for named groups in declaration order. Names
borrow the pattern. Values borrow the subject or are `None`.

### `lastindex`

Identify the capture that closed last.

`fn lastindex(m: &Match) -> Option<usize> = .lastindex`

**Method** — `m.lastindex()`.

**Args** — Same as [`whole`](#whole).

**Returns** — `Some(id)` for the last closed group, which can be an enclosing group with a
smaller number. `None` if no group participated.

### `lastgroup`

Identify the last closed capture by name.

`fn lastgroup(m: &Match) -> Option<&[u8]> = .lastgroup`

**Method** — `m.lastgroup()`.

**Args** — Same as [`whole`](#whole).

**Returns** — The borrowed name in `Some` if the last closed capture is named. Returns
`None` for an unnamed last capture or no capture.

[Quick lookup](#quick-lookup)

## Replacement

### `expand`

Render one template for a specific match.

`fn expand(m: &Match, replacement: &[u8]) -> Result<Array<u8>, Error> = .expand`

**Method** — `m.expand(replacement)`.

**Args**
- `m` — Match supplying captures and the pattern mode.
- `replacement` — Template bytes. Use `\g<0>` for the whole match and `\g<name>` for a named
  capture.

**Returns** — `Ok(bytes)` containing only the expansion. A nonparticipating group
contributes zero bytes.

**Errors** — Unknown references, bad escapes or invalid UTF-8 in a text template give `Err(e)`.

Templates also accept `\1`, octal escapes and escaped control characters. Use [`sub_with`](#sub_with) to insert backslashes literally.

### `sub`

Replace every non-overlapping occurrence with a template.

`fn sub(p: &Pattern, replacement: &[u8], text: &[u8]) -> Result<Array<u8>, Error> = .sub`

**Method** — `p.sub(replacement, text)`.

**Args**
- `p` — Pattern selecting matches.
- `replacement` — Template interpreted as in `expand`. It is checked even for no matches.
- `text` — Original subject bytes.

**Returns** — `Ok(bytes)` with substitutions and untouched gaps in order. No matches yields
an owned copy.

**Errors** — Invalid templates or malformed text subjects return `Err(e)`.

### `subn`

Limit template substitutions and count them.

```text
fn subn(
    p: &Pattern,
    replacement: &[u8],
    text: &[u8],
    count: usize
) -> Result<(Array<u8>, usize), Error> = .subn
```

**Method** — `p.subn(replacement, text, count)`.

**Args**
- `p` — Pattern selecting matches.
- `replacement` — Template with escapes or group references, checked before matching.
- `text` — Original subject bytes.
- `count` — Maximum replacements. Zero replaces all matches.

**Returns** — `Ok((bytes, n))` containing the complete output and actual number replaced.
The suffix after the limit is copied verbatim.

**Errors** — Propagates template or subject errors.

### `sub_with`

Compute a literal replacement for every match.

```text
fn sub_with(
    p: &Pattern,
    replacement: fn(&Match) -> Array<u8>,
    text: &[u8]
) -> Result<Array<u8>, Error> = .sub_with
```

**Method** — `p.sub_with(replacement, text)`.

**Args**
- `p` — Pattern selecting matches.
- `replacement` — Callback taking one borrowed match per call, in order. Return owned
  replacement bytes. Backslashes remain literal.
- `text` — Original subject bytes.

**Returns** — `Ok(bytes)` with all substitutions. With no matches the callback never runs.

**Errors** — Invalid UTF-8 in the subject or a callback result fails text-mode substitution.

### `subn_with`

Compute a bounded number of literal replacements.

```text
fn subn_with(
    p: &Pattern,
    replacement: fn(&Match) -> Array<u8>,
    text: &[u8],
    count: usize
) -> Result<(Array<u8>, usize), Error> = .subn_with
```

**Method** — `p.subn_with(replacement, text, count)`.

**Args**
- `p` — Pattern selecting matches.
- `replacement` — Callback from a borrowed match to owned literal bytes.
- `text` — Complete subject to rewrite.
- `count` — Maximum callback invocations. Zero means unlimited.

**Returns** — `Ok((bytes, n))` with the final output and how many matches were replaced.

**Errors** — Invalid text input or replacement bytes stop processing. Earlier callback side
effects remain.

[Quick lookup](#quick-lookup)

## Compiled pattern exports

The public paths `/regex/parse` and `/regex/code` support generated patterns. The `c`
qualifier below means `/regex/code`. The application-level constructors above handle these
details for you.

### `parse::compile`

Use `import /regex/parse as parse;` to compile an instruction program.

`fn compile(pattern: &[u8], flags: u32, bytes: bool) -> Result<Program, Error>`

**Args**
- `pattern` — Pattern source bytes.
- `flags` — Requested global flag mask.
- `bytes` — Use `true` for byte mode and `false` for UTF-8 text.

**Returns** — `Ok(program)` ready for `precompiled`. Its owned arrays outlive the source.

**Errors** — Invalid syntax, flags or text encoding yield `Err(Error)`.

### `precompiled`

Wrap a checked program as a pattern.

`fn precompiled(program: c::Program) -> Pattern`

**Args**
- `program` — Owned `Program` from the parser or literal expansion. Its instruction offsets
  and capture slots must be consistent.

**Returns** — A `Pattern` owning the program. This constructor performs no validation.

### `Program` struct

The representation returned by the parser. The remaining types and constants in this section
belong to `/regex/code`, which also exposes the flag functions and `Error`.

**Fields**
- `prefix: Array<(u32, usize)>` — Leading literal units and their prefix overlap lengths.
- `ops: Array<Op>` — Ordered matcher instructions.
- `terms: Array<Term>` — Character set entries addressed by `Set`.
- `names: Array<Name>` — Named capture descriptors.
- `groups: usize` — Count of groups excluding zero.
- `flags: u32` — Effective global mask.
- `bytes: bool` — Whether matching units are bytes.
- `minimum: usize` — Lower bound on consumed units for a successful match.

### `Name` struct

A named capture in the program.

**Fields**
- `id: usize` — One-based group number.
- `text: Array<u8>` — Owned bytes of the identifier.

### `Category` enum

Class test within a character set.

**Variants**
- `Digit` — Decimal digit.
- `Space` — Whitespace.
- `Word` — Word character, including underscore.

### `Term` enum

One member of a character set.

**Variants**
- `Literal(u32)` — One literal input unit.
- `Range(u32, u32)` — Closed range with lower and upper bounds.
- `Class(Category, bool)` — A class and a boolean that inverts its test when true.

### `Anchor` enum

A test of the current position that consumes no input.

**Variants**
- `Start` — Absolute beginning of the subject.
- `End` — Exact end of the window.
- `LineStart` — Start or a permitted line start.
- `LineEnd` — End or a permitted line end, including before a final newline.
- `Boundary` — Word boundary.
- `NonBoundary` — Position with no word boundary.

### `Mode` enum

Policy for choosing a repetition count.

**Variants**
- `Greedy` — Try more repetitions first.
- `Lazy` — Try fewer repetitions first.
- `Possessive` — Keep the chosen repetitions when later matching fails.

### `Op` enum

One compiled instruction. A forward skip is relative to the instruction itself. A nested
body starts at the next instruction.

**Variants**
- `Char(u32, u32)` — Match a unit with flags.
- `NotChar(u32, u32)` — Match any unit except the given one under the flags.
- `Any(u32)` — Match a dot with flags.
- `Set(usize, usize, bool, u32)` — Use a half-open term range, a negation bit and flags.
- `At(Anchor, u32)` — Check an anchor with flags.
- `Open(usize)` — Record a group start by number.
- `Close(usize)` — Record its end and mark it as the last closed group.
- `Ref(usize, u32)` — Match the earlier group by number with flags.
- `IfUnset(usize, usize)` — Skip by the given distance if the group is unset.
- `Split(usize)` — Try the next instruction before the alternative at the given distance.
- `Jump(usize)` — Advance by the given distance.
- `Repeat(usize, usize, Mode, usize)` — Minimum, maximum, repetition mode and skip past the
  body.
- `Again(usize)` — Distance back to the repeat instruction.
- `Assert(bool, usize, usize)` — Negation bit, lookbehind width in units and skip past the
  assertion. Zero width denotes a forward check.
- `Atomic(usize)` — Enter an atomic body with the given skip past its end.
- `End` — Close an assertion or atomic group.
- `Accept` — Complete a successful path.

### `unlimited`

Represent an unbounded repetition maximum.

`fn unlimited() -> usize`

**Returns** — The reserved `usize` value `4294967295`.

### `unset`

Represent a capture endpoint that was never recorded.

`fn unset() -> usize`

**Returns** — The reserved `usize` value `9223372036854775807`.

### `Hit` struct

Raw outcome in scalar or byte positions.

**Fields**
- `slots: Array<usize>` — Alternating start and exclusive end at `2*i` and `2*i+1`,
  including group zero. Absent endpoints use `unset()`.
- `last: usize` — Last capture number to close, or zero if none closed.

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

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Source transformations](../../docs/meta.md)
