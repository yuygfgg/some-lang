# POSIX paths with `/path`

Use `import /path as path;` to inspect or combine byte paths without
accessing the file system. Only `/` separates components. These functions
accept arbitrary bytes, including zero. File system calls can reject a
path that contains zero.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Build paths](#build-paths) | [`is_absolute`](#is_absolute) · [`combine`](#combine) · [`normalize`](#normalize) |
| [Borrow components](#borrow-components) | [`parent`](#parent) · [`file_name`](#file_name) · [`extension`](#extension) |

[Arrays, slices and text](../../skills/some-lang/references/03-collections.md) · [File system](../fs/README.md) · [Open files](../io/README.md#open-and-close-files)

## Build paths

### `is_absolute`

Check for a leading slash.

`fn is_absolute(path: &[u8]) -> bool`

**Args**
- `path` — Path bytes.

**Returns** — `true` if the first byte is `/`. An empty path returns `false`.

### `combine`

Append a relative path to a base directory.

`fn combine(base: &[u8], child: &[u8]) -> Array<u8>`

**Args**
- `base` — Directory path.
- `child` — A path that can contain multiple components.

**Returns** — A new array. An absolute `child` replaces `base`. An empty
operand leaves the other operand unchanged. Otherwise the function inserts
a slash if `base` lacks a trailing slash. It preserves existing separators
and dot components.

### `normalize`

Reduce a path by applying lexical rules to its components.

`fn normalize(path: &[u8]) -> Array<u8>`

**Args**
- `path` — Absolute or relative path.

**Returns** — A new byte array with repeated separators, trailing separators
and `.` components removed. Each `..` cancels a preceding name. Leading `..`
components survive only in relative paths. An empty result becomes `.` for
a relative path or `/` for an absolute path.

**Limit** — This operation does not resolve symbolic links. A link followed
by `..` can point to a different directory after normalization.

**Example — build a display path**

```some-lang
import /fmt as fmt;
import /path as path;

fn main() -> void {
    let input = path::combine("/srv/cache", "../logs//today");
    let display = path::normalize(&input[..]);
    if (path::is_absolute(&display[..])) {
        @(fmt::println) { &display[..] };
    }
}
```

```output
/srv/logs/today
```

## Borrow components

These functions ignore trailing separators and preserve dot components.
A returned slice borrows the input bytes. Keep the path alive and unchanged
until you finish using the slice.

### `parent`

Borrow the path before the final component.

`fn parent(path: &[u8]) -> Option<&[u8]>`

**Args**
- `path` — Path to inspect.

**Returns** — `Some(prefix)` without the separators before the last name.
The parent of `/a` is `/`. The parent of `a` is an empty slice. An empty path
or a path of only slashes returns `None`.

### `file_name`

Borrow the last component.

`fn file_name(path: &[u8]) -> Option<&[u8]>`

**Args**
- `path` — Path to inspect.

**Returns** — `Some(name)`, including literal `.` and `..` components.
An empty path or a path of only slashes returns `None`.

### `extension`

Borrow the suffix after the last eligible dot in a name.

`fn extension(path: &[u8]) -> Option<&[u8]>`

**Args**
- `path` — Path to inspect.

**Returns** — `Some(suffix)` excluding the dot. A trailing dot gives an
empty suffix. The initial dot in a hidden name does not count. Missing names,
names without an eligible dot and `..` return `None`.

**Example — inspect an archive name**

```some-lang
import /fmt as fmt;
import /path as path;
import /unwrap;

fn main() -> void {
    let file = "dist/archive.tar.gz";
    let parent = path::parent(file).unwrap();
    let name = path::file_name(file).unwrap();
    let extension = path::extension(file).unwrap();
    @(fmt::println) { "{} {} {}", parent, name, extension };
}
```

```output
dist archive.tar.gz gz
```
