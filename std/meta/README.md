# Source transformations with `/meta`

A transformation receives a source fragment at compile time and returns
`Result<m::Expansion, m::Error>`. The compiler checks the generated code
in the calling module. Compile trusted projects only. Even `check` and
`dump` can execute transformations and their C dependencies.

## Expanding an expression

Save the transformation in `ops.lang`. The template binds the input
expression once, so doubling a value never evaluates the expression twice.

```some-lang ops.lang
import /meta as m;

export fn twice(f: &m::Fragment) -> Result<m::Expansion, m::Error> {
    let expr = m::expression(f)?;
    let tmp = m::fresh("value");
    let code = @(m::quote) { { let $tmp = $expr; $tmp + $tmp } };
    m::replace(move code)
}
```

Import it from a sibling `main.lang`.

```some-lang
import /fmt as fmt;
import ./ops as ops;

fn main() -> void {
    let base = 20;
    let result = @(ops::twice) { base + 1 };
    @(fmt::println) { result };
}
```

```output
42
```

Use `some-lang dump expanded main.lang` to inspect the generated block.
The reference to `base` resolves in `main`. The fresh name belongs to
the generated binding even if a local variable has the same spelling.

## Choosing an operation

| Task | Operations |
| --- | --- |
| Inspect tokens or syntax | `lex`, `parse_item`, `parse_expr`, `parse_type`, `parse_pattern` |
| Inspect a struct or enum | `parse_type_decl` and `members` expose fields, variants and generic parameters |
| Build a fragment | `text`, `emit`, `emit_string` and `quote` |
| Keep source locations | `source`, `slice` and `rewrite` preserve the origins of copied code |
| Return an expansion | `keep` preserves the input, `replace` substitutes a fragment and `append` adds module items |
| Report an error | Return `Result::Err(m::error_at(f, message))` or call `report` to collect several diagnostics |

The [transformation guide](../../docs/meta.md) covers expansion order,
identifier hygiene, compiler services and execution limits. The
[CRC example](../../examples/metaprogramming/main.lang) generates a lookup table.

[Standard library](../README.md) · [Metaprogramming tutorial](../../skills/some-lang/references/11-meta.md)
