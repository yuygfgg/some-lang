# some-lang standard library

Use the [module index](#module-index) to find a task. Each module starts
with a **Quick lookup** table. Follow a name to its signature, arguments,
result and failure conditions. For a narrower import, see
[additional import paths](#additional-import-paths).

## Module index

| Module | Common tasks | Direct links |
| --- | --- | --- |
| [Built-ins](prelude/builtins/README.md) | Manage values, collections, matrices and tasks without an import | [Arrays](prelude/builtins/README.md#arrays-and-boxes) · [Slices](prelude/builtins/README.md#exclusive-slices) · [Rows](prelude/builtins/README.md#matrix-ownership) · [Tasks](prelude/builtins/README.md#tasks-and-cancellation) · [Atomics](prelude/builtins/README.md#atomic-cells) |
| [Prelude and `/clone`](prelude/README.md) | Copy values and write simple output | [`clone`](prelude/README.md#clone) · [`print`](prelude/README.md#print) · [`print_i64`](prelude/README.md#print_i64) |
| [`/crypto`](crypto/README.md) | Hash bytes and authenticate messages | [`hash`](crypto/README.md#hash) · [`verify_hmac`](crypto/README.md#verify_hmac) · [`hkdf`](crypto/README.md#hkdf) · [`random_bytes`](crypto/README.md#random_bytes) |
| [`/fmt`](fmt/README.md) | Format values or implement a formatter | [Input forms](fmt/README.md#println) · [`write_fmt`](fmt/README.md#write_fmt) · [`Format`](fmt/README.md#format-interface) |
| [`/http`](http/README.md) | Read and encode HTTP/1.1 messages | [Parsing](http/README.md#parse-one-message) · [Reading](http/README.md#read-from-a-connection) · [Encoding](http/README.md#encode-a-complete-message) · [Chunks](http/README.md#send-data-in-chunks) |
| [`/io`](io/README.md) | Open files and transfer bytes | [Open modes](io/README.md#open-and-close-files) · [Transfers](io/README.md#transfer-a-slice) · [Deadlines](io/README.md#io-deadlines) · [Errors](io/README.md#ioerror-enum) |
| [`/iter`](iter/README.md) | Adapt an iterator or consume it | [`map`](iter/README.md#map) · [`take`](iter/README.md#take) · [`fold`](iter/README.md#fold) |
| [`/json`](json/README.md) | Exchange typed JSON | [`parse`](json/README.md#parse) · [`to_string`](json/README.md#to_string) · [`derive`](json/README.md#derive) · [Wire types](json/README.md#wire-representation) |
| [`/meta`](meta/README.md) | Inspect and transform source at compile time | [Quotation](meta/README.md#quote) · [Syntax](meta/README.md#parse-syntax) · [Declarations](meta/README.md#type-declarations) |
| [`/net`](net/README.md) | Address hosts and exchange data | [Addresses](net/README.md#ip-addresses) · [TCP](net/README.md#tcp-streams) · [UDP](net/README.md#udp-datagrams) |
| [`/regex`](regex/README.md) | Search, capture, split and replace | [`literal`](regex/README.md#literal) · [`compile`](regex/README.md#compile) · [Search](regex/README.md#search) · [Captures](regex/README.md#capture-contents) · [Replacement](regex/README.md#replacement) |
| [`/sql`](sql/README.md) | Create tables, query rows and write data | [Tables](sql/README.md#table) · [Table commands](sql/README.md#table-commands) · [Queries](sql/README.md#build-a-query) · [Aggregation](sql/README.md#aggregation) · [Execution](sql/README.md#commands-and-execution) |
| [`/sqlite`](sqlite/README.md) | Store rows in a file or memory | [Connections](sqlite/README.md#connections) · [Bindings](sqlite/README.md#bind-values) · [Columns](sqlite/README.md#columns-and-storage-classes) · [Checked SQL](sqlite/checked.md) |
| [`/string`](string/README.md) | Own UTF-8 text and edit it | [Construction](string/README.md#construct-owned-text) · [`push_str`](string/README.md#push_str) · [Comparison](string/README.md#compare-byte-slices) |
| [`/task`](task/README.md) | Collect task results or wait for a group | [Batches](task/README.md#join_all) · [Scopes](task/README.md#scope) |
| [`/tls`](tls/README.md) | Secure a TCP stream with TLS 1.3 | [Handshake settings](tls/README.md#handshake-settings) · [Connections](tls/README.md#tls-connections) · [Deadlines](tls/README.md#deadlines) · [HTTPS example](../examples/https_digest.lang) |
| [`/unicode`](unicode/README.md) | Inspect code points and names | [Properties](unicode/README.md#scalar-tests) · [`lookup`](unicode/README.md#lookup) · [Case](unicode/README.md#case-mapping-and-comparison) |
| [`/unwrap`](unwrap/README.md) | Extract payloads or supply defaults | [`Option`](unwrap/README.md#option-methods) · [`Result`](unwrap/README.md#result-methods) |
| [`/utf8`](utf8/README.md) | Decode, validate or encode scalars | [`decode`](utf8/README.md#decode) · [`validate`](utf8/README.md#validate) · [`append_scalar`](utf8/README.md#append_scalar) |
| [`/wait`](wait/README.md) | Coordinate tasks and deadlines | [Events](wait/README.md#event-lifetime) · [Timers](wait/README.md#timers) · [Selectors](wait/README.md#select-among-events) |

## Read a signature

An absolute import such as `import /io as io;` works in a standalone file
or a project. Use `io::read(fd, &mut buf[..])` with the alias. A direct
import such as `import /iter;` also brings receiver selectors into scope.

The **Method** lines show the direct-import form. With an alias, qualify the
selector too. For example, `import /regex as re;` gives `p.re::search(text)`.
A call such as `(move source).take(2)` consumes an existing iterator.
A newly created iterator can take `.take(2)` directly.

| Notation | How to use it |
| --- | --- |
| `fn` and `gen` | A function returns a value. Calling a generator creates a frame. Its arrow names the type of each yielded item. |
| `value: T` | Pass a fresh value directly. Transfer a named noncopyable value with `move value`. |
| `@value: T` | The callee can update its local binding. Ownership still follows `T`. |
| `&T` and `&mut T` | Lend shared or exclusive access. A returned view can keep its input borrowed. |
| `= .name` and `= q.name` | The first or named parameter supplies the receiver. For example, `(move q).execute(conn)` uses `q` as the receiver. Only this parameter can borrow automatically. |
| `Result<T, E>` | `Ok` carries `T` and `Err` carries `E`. Use `?` to propagate a matching error type. `Ok(())` means success without data. |
| `Option<T>` | `Some` carries `T`. `None` represents absence. In `Result<Option<T>, E>`, `Ok(None)` is a successful lookup with no value. |
| `@(name) { ... }` | The transformation receives source at compile time. Its generated expression can have a different result type at run time. |

## Similar names

| If you need to… | Choose |
| --- | --- |
| Convert text or produce JSON | [`data.to_string()`](string/README.md#from) copies UTF-8. [`value.to_json()`](json/README.md#to_string) serializes a value and escapes string contents. |
| Limit a stream of items or a query | [`iter::take`](iter/README.md#take) limits requests to a cursor. [`sql::take`](sql/README.md#take) limits a result page. |
| Wait for a child or combine rows | [`join`](prelude/builtins/README.md#join) collects a task result. [`(move left).join(move right, on)`](sql/README.md#inner_join) builds an SQL join. |
| Find a position in UTF-8 text | [`span`](regex/README.md#span) counts Unicode scalars in text mode. [`byte_span`](regex/README.md#byte_span) returns byte indices for slicing. |
| Build a query from source | [`sql::query`](sql/README.md#query) translates `from … select` clauses. [`sqlite::query`](sqlite/README.md#query) checks a SQLite statement. |
| Wait for several events or project columns | [`wait::select`](wait/README.md#select) returns a ready index. [`sql::select`](sql/README.md#select) selects the output fields. |

## Additional import paths

These paths expose subsets of the main modules or supporting operations.
Follow the links for the full signatures and the meaning of each parameter.

| Path | Available operations |
| --- | --- |
| [`/fmt/decimal`](fmt/README.md#decimal-sinks) | Byte sinks and decimal rendering |
| [`/fmt/digits`](fmt/README.md#digit-buffers) | Signed and unsigned decimal digits in a caller buffer |
| [`/fmt/float`](fmt/README.md#floating-point-output) | Decimal rendering from IEEE floating-point bits |
| [`/io/bytes`](io/README.md#byte-helpers) | Raw writes and a complete-write loop for callbacks |
| [`/io/error`](io/README.md#ioerror-enum) | The `IoError` type also exported by `/io` |
| [`/json/codec`](json/README.md#read-and-write-values) | Encoders, decoders, cursors and scanning helpers |
| [`/regex/pattern`](regex/README.md#runtime-patterns) | Runtime compilation, flags, pattern inspection, searching and captures |
| [`/regex/parse`](regex/README.md#parsecompile) | Compile a pattern to a program |
| [`/regex/code`](regex/README.md#program-struct) | Compiled program types, flag masks and errors |
| [`/sql/core`](sql/README.md#build-a-query) | Query operations and driver interfaces without the source transformations |
| [`/string/utf8`](utf8/README.md#validation-and-encoding) and [`/utf8/encoding`](utf8/README.md#validation-and-encoding) | `Utf8Error`, `width`, `validate` and `append_scalar` |

## Running the examples

Save a complete example as `main.lang` and run `some-lang run main.lang`.
When a page names an auxiliary file, place it beside `main.lang`. To check
all module examples from the repository root, build the release compiler
and [set up Botan](../docs/cli.md#botan-for-crypto-and-tls). Then run

```sh
python3 tools/test-tutorial.py std/*/README.md std/sqlite/checked.md
python3 tools/test-tutorial.py --native std/*/README.md std/sqlite/checked.md
```
