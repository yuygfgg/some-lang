# Comma-separated records with `/csv`

Use `import /csv as csv;` to read records from a byte slice or append
records to a buffer. Fields can contain commas, quotes and line breaks.
The module leaves whitespace, encoding and header interpretation to the
caller.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Read records](#read-records) | [`records`](#records) · [`Error`](#error-enum) |
| [Write records](#write-records) | [`write_record`](#write_record) |

[Generators](../../skills/some-lang/references/05-iteration.md) · [Read a file](../io/README.md#read_file) · [Validate text](../string/README.md#from_utf8)

## Read records

### `records`

Parse one record per request.

`gen records(data: &[u8]) -> Result<Array<Array<u8>>, Error>`

**Args**
- `data` — Complete input bytes. The generator borrows the input until
  it is dropped. Keep the bytes alive during iteration.

**Yields** — `Ok(row)` for each record. Each row owns its field arrays.
You can keep a row after requesting the next one. A record ends at LF,
CRLF, CR or the end of the input. A quoted field preserves embedded
line breaks. A pair of quotes inside a quoted field becomes one quote.

An empty input yields no rows. A blank line yields one empty field.
A trailing comma adds an empty field. A final line ending adds no row.
The field count can vary between records.

**Errors** — The generator yields `Err(error)` once for the first invalid
record, drops that partial record and stops.

**Example — read a quoted comma and an embedded newline**

```some-lang
import /fmt as fmt;
import /csv as csv;
import /unwrap;

fn main() -> void {
    let @rows = csv::records("1,\"a,b\"\r\n2,\"c\nd\"");
    for (item in &mut rows) {
        let row = (move item).unwrap();
        @(fmt::println) { &row[1][..] };
    }
}
```

```output
a,b
c
d
```

### `Error` enum

Report the first syntax error with a zero-based byte offset into the input.

`enum Error { UnexpectedQuote(usize), UnclosedQuote(usize), AfterQuote(usize) }`

**Variants**
- `UnexpectedQuote(offset)` — A quote occurs inside an unquoted field.
- `UnclosedQuote(offset)` — The opening quote at this offset has no closing quote.
- `AfterQuote(offset)` — The byte after the closing quote is neither a
  comma nor a record terminator.

**Example — report a missing closing quote**

```some-lang
import /fmt as fmt;
import /csv as csv;
import /unwrap;

fn main() -> void {
    let @rows = csv::records("42,\"unfinished");
    match (rows.next().unwrap().unwrap_err()) {
        csv::Error::UnclosedQuote(i) => { @(fmt::println) { i }; },
        _ => abort(),
    }
}
```

```output
3
```

## Write records

### `write_record`

Append one comma-separated record and its CRLF terminator.

`fn write_record(out: &mut Array<u8>, fields: &[&[u8]]) -> void`

**Args**
- `out` — Exclusive access to the destination buffer. Existing contents remain.
- `fields` — Borrowed byte slices in column order.

**Effect** — Fields containing a comma, quote, CR or LF receive surrounding
quotes. Each embedded quote becomes a pair of quotes. An empty field list
appends a blank line, which [`records`](#records) reads as one empty field.

**Example — inspect the encoded fields before the terminator**

```some-lang
import /fmt as fmt;
import /csv as csv;

fn main() -> void {
    let @out = array::<u8>();
    csv::write_record(&mut out, &["A", "one,two", "5\""]);
    let end = len(&out[..]) - 2;
    @(fmt::println) { &out[..end] };
}
```

```output
A,"one,two","5"""
```
