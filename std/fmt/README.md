# Formatted output with `/fmt`

Each `{}` takes one borrowed argument in order. Write `{{` and `}}` to
print literal braces. The argument slice has type `&[&dyn fmt::Format]`,
so the same call can include values of different types.

```some-lang
import /fmt as fmt;

fn main() -> void {
    let station = "north";
    let count: usize = 3;
    match (fmt::println("{{{} readings={}}}", &[&station, &count])) {
        Result::Ok(()) => {},
        Result::Err(_) => abort(),
    }
}
```

```output
{north readings=3}
```

The literal bound to `station` is already a byte slice. The argument
`&station` borrows that slice for formatting. Pass `&[]` when the format
string contains no placeholders. Unmatched braces and argument count
mismatches abort the program.

## Choosing a destination

| Call | Destination and behavior |
| --- | --- |
| `fmt::println(pattern, args)` | Standard output, followed by a newline |
| `fmt::eprintln(pattern, args)` | Standard error, followed by a newline |
| `fmt::write_fmt(&mut out, pattern, args)` | An existing formatter, with no automatic newline |

All three return `Result<void, io::IoError>`. Create a formatter with
`fmt::formatter(fd)` using a descriptor from [`/io`](../io/README.md).
The formatter retains the first write error and skips later writes. After
writing raw bytes with `fmt::write_bytes(&mut out, data)`, check
`fmt::status(&out)`.

## Formatting a type

The library supports integers, `f32`, `f64`, `bool`, `void`, byte slices
and [`String`](../string/README.md). To add a type, implement
`fmt::format(value: &T, out: &mut fmt::Formatter)`. Write to the supplied
formatter so nested output uses the same destination and error state.
The [point example](../../examples/println.lang) formats two coordinates
inside one placeholder.

[Standard library](../README.md) · [Input, output and pipelines](../../skills/some-lang/references/07-io.md)
