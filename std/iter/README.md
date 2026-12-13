# Iterator adapters with `/iter`

Import `/iter` to use `map`, `take` and `fold` on a generator or another
implementation of `Iterator`. The [prelude](../prelude/README.md) supplies
`Iterator` and `next`.

```some-lang
import /iter;

gen readings(data: &[i64]) -> i64 {
    for (n in data) {
        if (*n >= 0) { yield *n; }
    }
}

fn main() -> void {
    let data = [-1, 3, 4, 8];
    let total = readings(&data[..])
        .take(2)
        .map(|n| n * n)
        .fold(0, |sum, n| sum + n);
    print_i64(total);
    print("\n");
}
```

```output
25
```

The generator skips `-1`. The first two values it yields are `3` and `4`.
Once `fold` has added their squares, `take` stops without requesting `8`.

| Adapter | Behavior |
| --- | --- |
| `.map(transform)` | Produce one transformed value each time the next item is requested |
| `.take(count)` | Yield at most `count` items. A count of zero leaves the source unadvanced |
| `.fold(initial, combine)` | Consume the iterator and return the final accumulator. An empty source returns `initial` |

All three take ownership of their source. For an existing generator
binding, use `(move source).take(2)` or `take(move source, 2)`. To advance
a cursor and keep it for later, use `next(&mut source)` or a loop over
`&mut source`.

Arrays and ranges work directly in `for` loops. A generator such as
`readings` lets you choose how to turn their elements into iterator items.

[Standard library](../README.md) · [Closures, generators and iterators](../../skills/some-lang/references/05-iteration.md)
