# Program arguments and environment with `/env`

Use `import /env as env;` to read the program arguments, an environment
variable or the working directory. Each call returns owned bytes. Use
[`/string`](../string/README.md#from_utf8) to validate UTF-8 when necessary.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Program input | [`args`](#args) · [`var`](#var) |
| File locations | [`current_dir`](#current_dir) · [Path operations](../path/README.md) |

[Command line](../../docs/cli.md#program-arguments) · [Input and output](../../skills/some-lang/references/07-io.md) · [Process information](../os/README.md) · [Standard library](../README.md)

### `args`

Return the arguments that the caller passed to this program.

`fn args() -> Array<Array<u8>>`

**Returns** — One byte array per argument, in order. The first item is the
first user argument. The program name and compiler options are excluded.
Empty arguments and non-UTF-8 bytes are preserved.

With `some-lang run`, put the arguments after `--`. For a native executable,
put the arguments directly after its name. Compile-time transformations
receive an empty argument list.

**Example — count arguments**

Run this example without arguments. Run it again with
`some-lang run main.lang -- first "two words"` to get `2`.

```some-lang
import /env as env;
import /fmt as fmt;

fn main() -> void {
    let values = env::args();
    @(fmt::println) { len(&values[..]) };
}
```

```output
0
```

### `var`

Read one variable from the process environment.

`fn var(name: &[u8]) -> Result<Option<Array<u8>>, IoError>`

**Args**
- `name` — A nonempty variable name without an equals sign or a zero byte.

**Returns** — `Ok(Some(value))` for a defined variable, including an empty
value. `Ok(None)` means that the variable is absent. The caller owns the
copy. Keep the environment stable while a call is in progress.

**Errors** — [`IoError::Os`](../io/README.md#ioerror-enum) reports
`EINVAL` for an invalid name or `ENOMEM` if the system cannot allocate
storage for the name.

**Example — choose a default for a missing setting**

```some-lang
import /fmt as fmt;
import /env as env;
import /unwrap;

fn main() -> void {
    let setting = env::var("SOME_EXAMPLE_COLOR").unwrap();
    let color = match (&setting) {
        Option::None => "blue",
        Option::Some(value) => if (len(&value[..]) == 0) { "blue" } else { &value[..] },
    };
    if (len(color) > 0) { @(fmt::println) { "color configured" }; }
}
```

```output
color configured
```

### `current_dir`

Read the absolute path of the current working directory.

`fn current_dir() -> Result<Array<u8>, IoError>`

**Returns** — An owned path without a terminating zero byte.

**Errors** — [`IoError::Os`](../io/README.md#ioerror-enum) reports the
operating system error if the directory is inaccessible or no longer exists.

**Example — check the working directory**

```some-lang
import /fmt as fmt;
import /env as env;
import /path as path;
import /unwrap;

fn main() -> void {
    let dir = env::current_dir().unwrap();
    if (path::is_absolute(&dir[..])) { @(fmt::println) { "absolute" }; }
}
```

```output
absolute
```

[Quick lookup](#quick-lookup) · [Standard library](../README.md)
