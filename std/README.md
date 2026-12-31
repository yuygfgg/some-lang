# some-lang standard library

Use the [module index](#module-index) to find a task. Each module starts
with a **Quick lookup** table. Follow a name to its signature, arguments,
result and failure conditions. For a narrower import, see
[additional import paths](#additional-import-paths).

## Module index

| Module | Common tasks | Direct links |
| --- | --- | --- |
| [Built-ins](prelude/builtins/README.md) | Manage values, collections, matrices and tasks without an import | [Arrays](prelude/builtins/README.md#arrays-and-boxes) · [Slices](prelude/builtins/README.md#exclusive-slices) · [Rows](prelude/builtins/README.md#matrix-ownership) · [Tasks](prelude/builtins/README.md#tasks-and-cancellation) · [Atomics](prelude/builtins/README.md#atomic-cells) |
| [Prelude and `/clone`](prelude/README.md) | Copy views and clone values | [`copy`](prelude/README.md#copy) · [`clone`](prelude/README.md#clone) |
| [`/algorithm`](algorithm/README.md) | Search, sort and reverse slices | [`sort_by`](algorithm/README.md#sort_by) · [`stable_sort_by`](algorithm/README.md#stable_sort_by) · [`binary_search_by`](algorithm/README.md#binary_search_by) · [`reverse`](algorithm/README.md#reverse) |
| [`/algorithm/laws`](algorithm/README.md#comparison-laws) | Specify comparator and equality properties in proofs | [`Ascending`](algorithm/README.md#ascending) · [`StrictWeakOrder`](algorithm/README.md#strictweakorder) · [`Equivalence`](algorithm/README.md#equivalence) |
| [`/ascii`](ascii/README.md) | Classify and convert ASCII bytes | [`is_alpha`](ascii/README.md#is_alpha) · [`digit_value`](ascii/README.md#digit_value) · [`equal_ignore_case`](ascii/README.md#equal_ignore_case) |
| [`/bytes`](bytes/README.md) | Copy, compare and encode byte slices | [`copy`](bytes/README.md#copy) · [`append`](bytes/README.md#append) · [`read_be`](bytes/README.md#read_be) · [`write_le`](bytes/README.md#write_le) |
| [`/collections`](collections/README.md) | Store values by key, membership or priority | [`Map`](collections/maps.md#map-struct) · [`Set`](collections/maps.md#set-struct) · [`Deque`](collections/queues.md#deque-struct) · [`BinaryHeap`](collections/queues.md#binaryheap-struct) |
| [`/crypto`](crypto/README.md) | Hash bytes and authenticate messages | [`hash`](crypto/README.md#hash) · [`verify_hmac`](crypto/README.md#verify_hmac) · [`hkdf`](crypto/README.md#hkdf) · [`random_bytes`](crypto/README.md#random_bytes) |
| [`/csv`](csv/README.md) | Read and write CSV records | [`records`](csv/README.md#records) · [`write_record`](csv/README.md#write_record) |
| [`/encoding/base64`](encoding/README.md) | Encode and decode standard and URL-safe Base64 | [Base64](encoding/README.md#base64) |
| [`/encoding/hex`](encoding/README.md) | Encode and decode hexadecimal text | [Hexadecimal](encoding/README.md#hexadecimal) |
| [`/env`](env/README.md) | Read program arguments, variables and the working directory | [`args`](env/README.md#args) · [`var`](env/README.md#var) · [`current_dir`](env/README.md#current_dir) |
| [`/fmt`](fmt/README.md) | Format values or implement a formatter | [Input forms](fmt/README.md#println) · [`write_fmt`](fmt/README.md#write_fmt) · [`Format`](fmt/README.md#format-interface) |
| [`/fs`](fs/README.md) | Inspect paths, manage directories and save files | [`metadata`](fs/README.md#metadata) · [`read_dir`](fs/README.md#read_dir) · [`create_dir_all`](fs/README.md#create_dir_all) · [`copy`](fs/README.md#copy) · [`write_atomic`](fs/README.md#write_atomic) |
| [`/http`](http/README.md) | Read and encode HTTP/1.1 messages | [Parsing](http/README.md#parse-one-message) · [Reading](http/README.md#read-from-a-connection) · [Encoding](http/README.md#encode-a-complete-message) · [Chunks](http/README.md#send-data-in-chunks) |
| [`/io`](io/README.md) | Open files and transfer bytes | [Open modes](io/README.md#open-and-close-files) · [`seek`](io/README.md#seek) · [`read_line`](io/README.md#read_line) · [Transfers](io/README.md#transfer-a-slice) · [Deadlines](io/README.md#io-deadlines) · [Errors](io/README.md#ioerror-enum) |
| [`/iter`](iter/README.md) | Adapt an iterator or consume it | [`map`](iter/README.md#map) · [`filter`](iter/README.md#filter) · [`collect`](iter/README.md#collect) · [`fold`](iter/README.md#fold) |
| [`/json`](json/README.md) | Exchange typed JSON | [`parse`](json/README.md#parse) · [`to_string`](json/README.md#to_string) · [`derive`](json/README.md#derive) · [Wire types](json/README.md#wire-representation) |
| [`/math`](math/README.md) | Clamp values, select integer steps and compute floating-point functions | [`clamp`](math/README.md#clamp) · [Intervals and steps](math/README.md#intervals-and-steps) · [`sqrt`](math/README.md#sqrt) · [`atan2`](math/README.md#atan2) · [`is_finite`](math/README.md#is_finite) · [`pi`](math/README.md#pi) |
| [`/mem`](mem/README.md) | Move out a value and leave a replacement | [`replace`](mem/README.md#replace) · [`take`](mem/README.md#take) |
| [`/meta`](meta/README.md) | Inspect and transform source at compile time | [Quotation](meta/README.md#quote) · [Syntax](meta/README.md#parse-syntax) · [Declarations](meta/README.md#type-declarations) |
| [`/net`](net/README.md) | Resolve hosts and exchange data | [Addresses](net/README.md#ip-addresses) · [`resolve`](net/README.md#resolve) · [TCP](net/README.md#tcp-streams) · [UDP](net/README.md#udp-datagrams) |
| [`/num`](num/README.md) | Parse numbers and convert integer bases | [`parse`](num/README.md#parse) · [`parse_radix`](num/README.md#parse_radix) · [`format_radix`](num/README.md#format_radix) · [`limits`](num/README.md#limits) |
| [`/ops`](prelude/ops.md) | Define operators and compare values | [`add`](prelude/ops.md#add) · [`PartialOrd`](prelude/ops.md#partialord) · [`Ord`](prelude/ops.md#ord) · [`cmp`](prelude/ops.md#cmp) |
| [`/os`](os/README.md) | Inspect the process and operating system | [`pid`](os/README.md#pid) · [`name`](os/README.md#name) · [`cpu_count`](os/README.md#cpu_count) |
| [`/path`](path/README.md) | Work with path components and normalize paths | [`combine`](path/README.md#combine) · [`parent`](path/README.md#parent) · [`extension`](path/README.md#extension) · [`normalize`](path/README.md#normalize) |
| [`/random`](random/README.md) | Sample and shuffle with a reproducible generator | [`seed`](random/README.md#seed) · [`range`](random/README.md#range) · [`shuffle`](random/README.md#shuffle) |
| [`/regex`](regex/README.md) | Search, capture, split and replace | [`literal`](regex/README.md#literal) · [`compile`](regex/README.md#compile) · [Search](regex/README.md#search) · [Captures](regex/README.md#capture-contents) · [Replacement](regex/README.md#replacement) |
| [`/slice`](slice/README.md) | Borrow regularly spaced elements or process interleaved channels in place | [`strided`](slice/README.md#strided) · [`strided_mut`](slice/README.md#strided_mut) · [`split_lanes_mut`](slice/README.md#split_lanes_mut) · [Mix two channels](slice/README.md#process-two-channels-together) |
| [`/sql`](sql/README.md) | Create tables, query rows and write data | [Tables](sql/README.md#table) · [Table commands](sql/README.md#table-commands) · [Queries](sql/README.md#build-a-query) · [Aggregation](sql/README.md#aggregation) · [Execution](sql/README.md#commands-and-execution) |
| [`/sqlite`](sqlite/README.md) | Store rows in a file or memory | [Connections](sqlite/README.md#connections) · [Bindings](sqlite/README.md#bind-values) · [Columns](sqlite/README.md#columns-and-storage-classes) · [Checked SQL](sqlite/checked.md) |
| [`/string`](string/README.md) | Edit UTF-8 text and split byte slices | [Construction](string/README.md#construct-owned-text) · [`push_str`](string/README.md#push_str) · [`split`](string/README.md#split) · [Comparison](string/README.md#compare-byte-slices) |
| [`/sync`](sync/README.md) | Protect a value, limit concurrency and coordinate phases | [`Shared`](sync/README.md#try-one-operation) · [`Mutex`](sync/README.md#mutex-struct) · [`Semaphore`](sync/README.md#semaphore-struct) · [`Barrier`](sync/README.md#barrier-struct) |
| [`/task`](task/README.md) | Collect task results or wait for a group | [Batches](task/README.md#join_all) · [Scopes](task/README.md#scope) |
| [`/time`](time/README.md) | Read timestamps and measure elapsed time | [`unix_ms`](time/README.md#unix_ms) · [`now`](time/README.md#now) · [`elapsed_ns`](time/README.md#elapsed_ns) |
| [`/tls`](tls/README.md) | Secure a TCP stream with TLS 1.3 | [Handshake settings](tls/README.md#handshake-settings) · [Connections](tls/README.md#tls-connections) · [Deadlines](tls/README.md#deadlines) · [HTTPS example](../examples/https_digest.lang) |
| [`/unicode`](unicode/README.md) | Inspect code points and names | [Properties](unicode/README.md#scalar-tests) · [`lookup`](unicode/README.md#lookup) · [Case](unicode/README.md#case-mapping-and-comparison) |
| [`/unwrap`](unwrap/README.md) | Extract payloads or supply defaults | [`Option`](unwrap/README.md#option-methods) · [`Result`](unwrap/README.md#result-methods) |
| [`/url`](url/README.md) | Encode URL components and parse query parameters | [`percent_encode`](url/README.md#percent_encode) · [`percent_decode`](url/README.md#percent_decode) · [`parse_query`](url/README.md#parse_query) |
| [`/utf8`](utf8/README.md) | Decode, validate or encode scalars | [`decode`](utf8/README.md#decode) · [`validate`](utf8/README.md#validate) · [`append_scalar`](utf8/README.md#append_scalar) |
| [`/uuid`](uuid/README.md) | Generate version 4 UUIDs and convert UUID text | [`new_v4`](uuid/README.md#new_v4) · [`parse`](uuid/README.md#parse) · [`format`](uuid/README.md#format) |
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
| Share a value between tasks | [Lend `&T`](../skills/some-lang/references/10a-sharing.md#10a1-reading-in-parallel) for concurrent reads. Use [`Shared<T>`](sync/README.md#try-one-operation) to try once or [`Mutex<T>`](sync/README.md#mutex-struct) to wait for a turn. |
| Store or transform items | [`collections::map`](collections/maps.md#map) creates a hash map. [`iter::map`](iter/README.md#map) transforms each item of a cursor. |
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
| [`/fmt/raw`](fmt/README.md#raw-standard-output) | Write bytes and decimal integers without adding a newline |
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
python3 tools/test-tutorial.py std/*/*.md std/prelude/builtins/README.md
python3 tools/test-tutorial.py --native std/*/*.md std/prelude/builtins/README.md
```
