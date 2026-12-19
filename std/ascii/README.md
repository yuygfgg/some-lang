# ASCII bytes with `/ascii`

Use `import /ascii as ascii;` to classify individual bytes or compare
ASCII letters without regard to case. Bytes above 127 fail every
classification test and keep their values in conversions.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Classification](#classification) | [`is_lower`](#is_lower) · [`is_upper`](#is_upper) · [`is_alpha`](#is_alpha) · [`is_digit`](#is_digit) · [`is_alphanumeric`](#is_alphanumeric) · [`is_whitespace`](#is_whitespace) |
| [Digits](#digits) | [`is_hex_digit`](#is_hex_digit) · [`digit_value`](#digit_value) |
| [Case](#case) | [`lower`](#lower) · [`upper`](#upper) · [`equal_ignore_case`](#equal_ignore_case) |

[Arrays, slices and text](../../skills/some-lang/references/03-collections.md) · [Unicode properties](../unicode/README.md) · [Trim spaces](../string/README.md#trim)

## Classification

### `is_lower`

Test for a lowercase ASCII letter.

`fn is_lower(b: u8) -> bool`

**Args**
- `b` — Input byte.

**Returns** — `true` for `a` through `z`.

### `is_upper`

Test for an uppercase ASCII letter.

`fn is_upper(b: u8) -> bool`

**Args**
- `b` — Input byte.

**Returns** — `true` for `A` through `Z`.

### `is_alpha`

Test for a letter in either ASCII case.

`fn is_alpha(b: u8) -> bool`

**Args**
- `b` — Input byte.

**Returns** — `true` for `A` through `Z` or `a` through `z`.

### `is_digit`

Test for a decimal digit.

`fn is_digit(b: u8) -> bool`

**Args**
- `b` — Input byte.

**Returns** — `true` for `0` through `9`.

### `is_alphanumeric`

Test for an ASCII letter or decimal digit.

`fn is_alphanumeric(b: u8) -> bool`

**Args**
- `b` — Input byte.

**Returns** — `true` if `is_alpha` or `is_digit` succeeds. Underscore fails.

### `is_whitespace`

Test for an ASCII space character or spacing control.

`fn is_whitespace(b: u8) -> bool`

**Args**
- `b` — Input byte.

**Returns** — `true` for space, tab, line feed, vertical tab, form feed or
carriage return.

**Example — count the digits in a tag**

```some-lang
import /fmt as fmt;
import /ascii as ascii;

fn main() -> void {
    let @count = 0;
    for (b in "a72-b9") {
        if (ascii::is_digit(*b)) { count += 1; }
    }
    @(fmt::println) { count };
}
```

```output
3
```

## Digits

### `is_hex_digit`

Test for a hexadecimal digit.

`fn is_hex_digit(b: u8) -> bool`

**Args**
- `b` — Input byte.

**Returns** — `true` for decimal digits, `a` through `f` or `A` through `F`.

### `digit_value`

Convert an ASCII digit or letter to its numeric value.

`fn digit_value(b: u8) -> Option<u8>`

**Args**
- `b` — Input byte.

**Returns** — `Some(0)` through `Some(9)` for digits, `Some(10)` through
`Some(35)` for letters in either case or `None` for all other bytes.
Check the result against the input base.

**Example — decode a hexadecimal digit**

```some-lang
import /fmt as fmt;
import /ascii as ascii;
import /unwrap;

fn main() -> void {
    let digit = "E"[0];
    if (ascii::is_hex_digit(digit)) {
        @(fmt::println) { ascii::digit_value(digit).unwrap() };
    }
}
```

```output
14
```

## Case

### `lower`

Convert one ASCII letter to lowercase.

`fn lower(b: u8) -> u8`

**Args**
- `b` — Input byte.

**Returns** — The lowercase counterpart for `A` through `Z` or `b` unchanged.

### `upper`

Convert one ASCII letter to uppercase.

`fn upper(b: u8) -> u8`

**Args**
- `b` — Input byte.

**Returns** — The uppercase counterpart for `a` through `z` or `b` unchanged.

### `equal_ignore_case`

Compare two slices after folding ASCII case.

`fn equal_ignore_case(a: &[u8], b: &[u8]) -> bool`

**Args**
- `a` — First byte slice.
- `b` — Second byte slice.

**Returns** — `true` when lengths match and `lower` gives the same value
for each pair of bytes.

**Example — recognize a command**

```some-lang
import /fmt as fmt;
import /ascii as ascii;

fn main() -> void {
    if (ascii::equal_ignore_case("Stop", "STOP")) { @(fmt::println) { "stop" }; }
}
```

```output
stop
```
