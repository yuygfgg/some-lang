# some-lang standard library

The compiler bundles the standard library. Import a module by its absolute
path in a standalone file or a project. For example, `import /io as io;`
makes `io::read` available. With `import /iter;` the exported names and
receiver selectors such as `.take` are in scope directly.

| Module | Use it to |
| --- | --- |
| [Prelude and `/clone`](prelude/README.md) | Use the default types, copy owned data and print simple values |
| [`/fmt`](fmt/README.md) | Format numbers, text and application types for a stream |
| [`/io`](io/README.md) | Read and write bytes, open files and handle short transfers |
| [`/iter`](iter/README.md) | Transform, limit and reduce an iterator |
| [`/json`](json/README.md) | Encode and decode typed records, arrays and enums |
| [`/meta`](meta/README.md) | Inspect source fragments and generate checked code at compile time |
| [`/net`](net/README.md) | Exchange TCP streams and UDP datagrams |
| [`/regex`](regex/README.md) | Search, capture, split and replace text or bytes using runtime or compile-time patterns |
| [`/sql`](sql/README.md) | Compose typed queries, join and group rows, and stream results |
| [`/sqlite`](sqlite/README.md) | Open SQLite databases, bind parameters and read rows |
| [`/string`](string/README.md) | Own, validate and append UTF-8 text |
| [`/unicode`](unicode/README.md) | Look up Unicode names, character properties and case equivalents |
| [`/unwrap`](unwrap/README.md) | Extract values from `Option` and `Result` or supply a fallback |
| [`/utf8`](utf8/README.md) | Decode, validate and encode UTF-8 scalars |
| [`/wait`](wait/README.md) | Wait for completion, select an event or set a timer |

## Running the examples

Save a complete example as `main.lang` and run `some-lang run main.lang`.
When a page names an auxiliary file, place it beside `main.lang`. To check
all module examples from the repository root after a release build, run

```sh
python3 tools/test-tutorial.py std/*/README.md std/sqlite/checked.md
python3 tools/test-tutorial.py --native std/*/README.md std/sqlite/checked.md
```

## Working on the library

Declare each absolute import path in `[some.exports]` in the
[SDK manifest](some.toml) or a component manifest. Include paths that
source transformations emit, such as `/json/codec`. Use relative imports
for private modules. [Networking](net/some.toml) and [SQLite](sqlite/some.toml)
each declare their own exports and CMake target. The compiler extracts the
native sources for the components a program imports.

Use `some-lang check main.lang --std-root std` from the repository root
to try edits to library source before rebuilding the SDK.

The [built-in declarations](prelude/builtins/README.md) are embedded in
the compiler. The [runtime bindings](runtime/README.md) connect library
operations to the interpreter and native scheduler. Changes to those
interfaces require a matching compiler build.
