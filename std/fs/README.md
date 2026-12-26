# Files and directories with `/fs`

Use `import /fs as fs;` for operations on paths. Use
[`/io`](../io/README.md) to transfer data through an open file.
Use [`/path`](../path/README.md) to combine or split path components.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Inspect a path](#inspect-a-path) | [`FileKind`](#filekind-enum) · [`Metadata`](#metadata-struct) · [`metadata`](#metadata) · [`symlink_metadata`](#symlink_metadata) · [`exists`](#exists) |
| [List a directory](#list-a-directory) | [`DirEntry`](#direntry-struct) · [`read_dir`](#read_dir) |
| [Create and remove entries](#create-and-remove-entries) | [`create_dir`](#create_dir) · [`create_dir_all`](#create_dir_all) · [`remove_file`](#remove_file) · [`remove_dir`](#remove_dir) |
| [Move and copy files](#move-and-copy-files) | [`rename`](#rename) · [`copy`](#copy) |
| [Save a complete file](#save-a-complete-file) | [`write_atomic`](#write_atomic) · [`write_atomic_if_unchanged`](#write_atomic_if_unchanged) |

[Standard library](../README.md) · [File ownership](../../skills/some-lang/references/08-io.md#85-lifetimes-of-files-and-descriptors) · [Generators](../../skills/some-lang/references/05-iteration.md)

Paths are nonempty byte slices on macOS and Linux. The OS resolves
relative paths from the working directory. A zero byte gives
[`IoError::Os(EINVAL)`](../io/README.md#ioerror-enum). A path that
cannot fit in the system path buffer gives `Os(ENAMETOOLONG)`.
Other system errors carry a positive errno.

The C shim performs path and directory operations synchronously. A slow
filesystem can block a worker. A cancellation request cannot interrupt
these calls. File copies and writes to temporary files use `/io` and
can park the task. Run each example in an empty working directory.

## Inspect a path

### `FileKind` enum

Classify the object observed by a metadata query.

`enum FileKind { File, Directory, Symlink, Other }`

**Variants**
- `File` — A regular file.
- `Directory` — A directory.
- `Symlink` — A symbolic link seen by [`symlink_metadata`](#symlink_metadata).
- `Other` — A pipe, socket, device or another special file.

### `Metadata` struct

A snapshot of the attributes of one object.

`struct Metadata { kind: FileKind; size: i64; mode: u32; modified: i64; }`

**Fields**
- `kind: FileKind` — The object type.
- `size: i64` — File length in bytes. For symbolic links, the length of
  the stored target path. Other types use the system value of `st_size`.
- `mode: u32` — The low 12 mode bits, including permission and special bits.
- `modified: i64` — Last data change in whole [Unix seconds](../time/README.md#unix_seconds).

### `metadata`

Read the attributes of a path after following symbolic links.

`fn metadata(path: &[u8]) -> Result<Metadata, io::IoError>`

**Args**
- `path` — The file, directory or other object to inspect.

**Returns** — A snapshot independent of `path`.

**Errors** — `Os(code)` if the system cannot resolve or inspect the object.
A dangling link gives `Os(ENOENT)`.

### `symlink_metadata`

Read the attributes of the final directory entry itself.

`fn symlink_metadata(path: &[u8]) -> Result<Metadata, io::IoError>`

**Args**
- `path` — The entry to inspect. Omit a trailing slash to inspect a link.

**Returns** — A snapshot of the link even if its target is missing.
The OS still follows links in parent components.

**Errors** — `Os(code)` if a parent is inaccessible or the entry is missing.

### `exists`

Check whether a path resolves to an object.

`fn exists(path: &[u8]) -> Result<bool, io::IoError>`

**Args**
- `path` — The path to check. This call follows links.

**Returns** — `Ok(true)` on a successful lookup. `Ok(false)` for a missing
entry, a dangling link or a parent component that is not a directory.
The result can change before the next file operation.

**Errors** — `Os(code)` for all other failures, including permission errors.

**Example — inspect a file**

```some-lang
import /fmt as fmt;
import /fs as fs;
import /io as io;
import /unwrap;

fn main() -> void {
    io::write_file("value", "42").unwrap();
    let size = fs::metadata("value").unwrap().size;
    @(fmt::println) { size };
    fs::remove_file("value").unwrap();
    if (!fs::exists("value").unwrap()) { @(fmt::println) { "removed" }; }
}
```

```output
2
removed
```

[Quick lookup](#quick-lookup)

## List a directory

### `DirEntry` struct

An owned entry from [`read_dir`](#read_dir).

`struct DirEntry { name: Array<u8>; }`

**Fields**
- `name: Array<u8>` — The file name without the parent path or a
  terminating zero. The bytes remain valid after the next read and
  after the directory closes.

### `read_dir`

Visit the immediate children of a directory in filesystem order.

`gen read_dir(path: &[u8]) -> Result<DirEntry, io::IoError>`

**Args**
- `path` — The directory path. The generator borrows the bytes.

**Returns** — A lazy generator. The first advance opens the directory.
Each successful item owns a name. The generator skips `.` and `..`.
The order can differ between calls. Dropping the generator closes the
directory even if the loop stopped early.

**Errors** — An open or read failure yields one `Err(Os(code))` and
ends iteration. An empty directory yields no items.

**Example — list names under a new directory**

```some-lang
import /fmt as fmt;
import /fs as fs;
import /io as io;
import /unwrap;

fn main() -> void {
    fs::create_dir("notes").unwrap();
    io::write_file("notes/title", "Hello").unwrap();
    let @entries = fs::read_dir("notes");
    for (item in &mut entries) {
        let entry = (move item).unwrap();
        @(fmt::println) { &entry.name[..] };
    }
    fs::remove_file("notes/title").unwrap();
    fs::remove_dir("notes").unwrap();
}
```

```output
title
```

[Quick lookup](#quick-lookup)

## Create and remove entries

### `create_dir`

Create one directory.

`fn create_dir(path: &[u8]) -> Result<void, io::IoError>`

**Args**
- `path` — A new name under an existing directory.

**Effect** — Requests mode `0777`. The process creation mask applies.

**Errors** — `Os(code)` if the name exists, a parent is missing or creation fails.

### `create_dir_all`

Create all missing directories along a path.

`fn create_dir_all(path: &[u8]) -> Result<void, io::IoError>`

**Args**
- `path` — The directory to create. Existing directory links are followed.

**Effect** — Creates each missing component as in [`create_dir`](#create_dir).
An existing directory is a success.

**Errors** — `Os(code)` if a component is a file or a lookup or creation
fails. Directories created before a failure remain in place.

### `remove_file`

Unlink a file or symbolic link.

`fn remove_file(path: &[u8]) -> Result<void, io::IoError>`

**Args**
- `path` — The name to remove. Omit a trailing slash to unlink a symbolic link.

**Effect** — Removes the directory entry. Unlinking a symbolic link
leaves the target in place.

**Errors** — `Os(code)` if the name is missing, refers to a directory or
cannot be removed.

### `remove_dir`

Remove an empty directory.

`fn remove_dir(path: &[u8]) -> Result<void, io::IoError>`

**Args**
- `path` — An existing empty directory.

**Effect** — Removes the directory. This function does not recurse.

**Errors** — `Os(code)` if the directory has entries, is missing or
cannot be removed.

[Quick lookup](#quick-lookup)

## Move and copy files

### `rename`

Move a directory entry within a filesystem.

`fn rename(src: &[u8], dst: &[u8]) -> Result<void, io::IoError>`

**Args**
- `src` — The existing name.
- `dst` — The new name under an existing parent.

**Effect** — Uses POSIX `rename`. An existing destination file can be
replaced. A source symbolic link moves with its stored target path.

**Errors** — `Os(code)` for an invalid move, an incompatible destination
or a system failure. A move across filesystems gives `Os(EXDEV)`.

### `copy`

Copy the contents of a regular file.

`fn copy(src: &[u8], dst: &[u8], buffer: &mut [u8]) -> Result<usize, io::IoError>`

**Args**
- `src` — A readable regular file.
- `dst` — A new path or an existing writable regular file. Both paths follow links.
- `buffer` — A nonempty workspace borrowed until the copy completes.

**Returns** — The byte count after both files close successfully.
The call truncates an existing destination. It creates a new file with
mode `0666` subject to the process creation mask. It copies only file data.

**Errors** — `EmptyBuffer` before any file operation for an empty workspace.
`Os(EINVAL)` if both names refer to the same file, even through links.
The identity check precedes truncation. Other open, transfer and close
failures use [`IoError`](../io/README.md#ioerror-enum). A failed copy
can leave a partial destination.

**Example — create parent directories and copy a file**

```some-lang
import /fmt as fmt;
import /fs as fs;
import /io as io;
import /unwrap;

fn main() -> void {
    fs::create_dir_all("out/data").unwrap();
    io::write_file("input", "sample").unwrap();
    let @buf: [u8; 2] = [0, 0];
    let n = fs::copy("input", "out/data/temp", &mut buf[..]).unwrap();
    fs::rename("out/data/temp", "out/data/result").unwrap();
    @(fmt::println) { "{} bytes", n };
    fs::remove_file("out/data/result").unwrap();
    fs::remove_dir("out/data").unwrap();
    fs::remove_dir("out").unwrap();
    fs::remove_file("input").unwrap();
}
```

```output
6 bytes
```

[Quick lookup](#quick-lookup)

## Save a complete file

Both functions write a temporary file in the destination directory.
They sync and close the file before one [`rename`](#rename) publishes it.
Readers that open the path see the old file or the complete new file.
Open descriptors and other hard links still refer to the old file.
The functions try to remove the temporary file on failure. A process
crash can leave a temporary file. The functions do not sync the directory.

An existing destination must be a writable regular file. A final
symbolic link stays in place. The operation follows the link to its
target. The replacement copies the nine permission bits. It does not
copy ownership, special mode bits, ACLs or extended attributes.

### `write_atomic`

Create or replace a file in one step visible to readers.

`fn write_atomic(path: &[u8], data: &[u8]) -> Result<void, io::IoError>`

**Args**
- `path` — The destination under an existing writable directory.
- `data` — All bytes to save. An empty slice produces an empty file.

**Returns** — `Ok(())` after the rename. A new file requests mode `0600`
subject to the process creation mask. Both slices remain with the caller.

**Errors** — An [`IoError`](../io/README.md#ioerror-enum) if the path,
temporary file, write, sync, close or rename fails. A dangling symbolic
link gives `Os(ENOENT)`. The operation never truncates the destination.

**Example — replace a settings file**

```some-lang
import /fs as fs;
import /io as io;
import /unwrap;

fn main() -> void {
    fs::write_atomic("settings", "zoom=1\n").unwrap();
    fs::write_atomic("settings", "zoom=2\n").unwrap();
    let @buf: [u8; 2] = [0, 0];
    let saved = io::read_file("settings", &mut buf[..]).unwrap();
    io::write_all(io::stdout(), &saved[..]).unwrap();
    fs::remove_file("settings").unwrap();
}
```

```output
zoom=2
```

### `write_atomic_if_unchanged`

Check the previous contents before replacing a file.

`fn write_atomic_if_unchanged(path: &[u8], expected: &[u8], data: &[u8]) -> Result<bool, io::IoError>`

**Args**
- `path` — A readable and writable file under a writable directory.
- `expected` — The exact bytes from the last read or successful save.
  An empty slice requires an existing empty file.
- `data` — Complete replacement contents, including any line endings.

**Returns** — `Ok(true)` after a successful replacement. `Ok(false)` if
the file disappeared, the contents differ or the name changed to another
file during the comparison. The caller retains all three slices.

The comparison reads the file in blocks before the rename. It can block
a worker. It does not lock the file. A concurrent writer can still change
the file between the check and the rename.

**Errors** — The same errors as [`write_atomic`](#write_atomic), plus
errors when reading the current contents. A missing target, including a
dangling link, gives `Ok(false)`.

**Example — detect an external edit**

```some-lang
import /fmt as fmt;
import /fs as fs;
import /unwrap;

fn main() -> void {
    fs::write_atomic("note", "draft").unwrap();
    let saved = fs::write_atomic_if_unchanged("note", "draft", "reviewed").unwrap();
    if (saved) { @(fmt::println) { "saved" }; }
    let stale = fs::write_atomic_if_unchanged("note", "draft", "older edit").unwrap();
    if (!stale) { @(fmt::println) { "changed on disk" }; }
    fs::remove_file("note").unwrap();
}
```

```output
saved
changed on disk
```

[Quick lookup](#quick-lookup)
