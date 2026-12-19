# SQLite with `/sqlite`

Import `/sqlite` in a standalone file or a project. The SDK includes SQLite
3.53.2 with FTS5, R*Tree and math functions. The build requires CMake 3.20
or later and a C/C++ toolchain. You do not need a system SQLite installation.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Connections](#connections) | [`Connection`](#connection-struct) · [`OpenMode`](#openmode-enum) · [`open`](#open) · [`open_with_mode`](#open_with_mode) · [`open_memory`](#open_memory) · [`close`](#close) · [`exec`](#exec) · [`busy_timeout`](#busy_timeout) · [`interrupt`](#interrupt) |
| [Connection state](#connection-state) | [`last_insert_rowid`](#last_insert_rowid) · [`changes`](#changes) · [`total_changes`](#total_changes) · [`in_transaction`](#in_transaction) |
| [Prepared statements](#prepared-statements) | [`Statement`](#statement-struct) · [`Step`](#step-enum) · [`prepare`](#prepare) · [`prepare_single`](#prepare_single) · [`step`](#step) · [`reset`](#reset) · [`clear_bindings`](#clear_bindings) · [`finalize`](#finalize) |
| [Parameter slots](#parameter-slots) | [`bind_parameter_count`](#bind_parameter_count) · [`bind_parameter_index`](#bind_parameter_index) · [`bind_parameter_name`](#bind_parameter_name) |
| [Bind values](#bind-values) | [`bind`](#bind) · [`sqlite_bind`](#sqlite_bind) · [`bind_null`](#bind_null) · [`bind_i64`](#bind_i64) · [`bind_f64`](#bind_f64) · [`bind_text`](#bind_text) · [`bind_blob`](#bind_blob) · [`bind_value`](#bind_value) |
| [Columns and storage classes](#columns-and-storage-classes) | [`ColumnType`](#columntype-enum) · [`Value`](#value-enum) · [`result_column_count` (`.column_count`)](#result_column_count) · [`column_name`](#column_name) · [`column_name_len`](#column_name_len) · [`column_name_copy_to`](#column_name_copy_to) · [`column_type`](#column_type) · [`column_is_null`](#column_is_null) · [`column_value`](#column_value) · [`column_i64`](#column_i64) · [`column_f64`](#column_f64) |
| [Text and blob buffers](#text-and-blob-buffers) | [`column_text`](#column_text) · [`column_blob`](#column_blob) · [`column_text_len`](#column_text_len) · [`column_blob_len`](#column_blob_len) · [`column_text_copy_to`](#column_text_copy_to) · [`column_blob_copy_to`](#column_blob_copy_to) · [`column_text_slice`](#column_text_slice) · [`column_blob_slice`](#column_blob_slice) · [`query_blob`](#query_blob) |
| [Scoped callbacks](#scoped-callbacks) | [`SqliteWithError`](#sqlitewitherror-enum) · [`with_memory`](#with_memory) · [`with_open`](#with_open) · [`with_statement`](#with_statement) · [`SqliteTransactionError`](#sqlitetransactionerror-enum) · [`with_transaction`](#with_transaction) |
| [Typed SQLite commands](#typed-sqlite-commands) | [`SQLite`](#sqlite-struct) · [`table`](#table) · [`Row`](#row-struct) · [`argument`](#argument) · [`statement`](#statement) · [`query`](#query) · [`query_with`](#query_with) |
| [SQLite pattern predicates](#sqlite-pattern-predicates) | [`glob`](#glob) · [`like`](#like) · [`nullable_glob` (`.glob`)](#nullable_glob) · [`nullable_like` (`.like`)](#nullable_like) |
| [Diagnostics](#diagnostics) | [`SqliteError`](#sqliteerror-struct) · [`error_message`](#error_message) · [`last_error_message`](#last_error_message) · [`error_offset`](#error_offset) · [`version`](#version) |

[Bind and read a value](#step) · [Checked SQL](checked.md) · [Standard library](../README.md) · [Networking and databases](../../skills/some-lang/references/14-services.md)

## Connections

Most operations report `Err(SqliteError { code })` for a SQLite failure. The
[diagnostics](#diagnostics) section explains how to get a message and location. File names,
SQL source and parameter names must fit in a signed 32-bit length and contain no NUL byte.

### `Connection` struct

Own a task-local SQLite connection, including its transaction state and diagnostics. A live
statement borrows the connection. Release all statements and row cursors before closing it.

**Lifetime** — Scope exit closes the connection and discards the status. Use `close` or a
[scoped callback](#scoped-callbacks) to check cleanup.

### `OpenMode` enum

Choose access when opening a database file.

**Variants**
- `ReadWriteCreate` — Request read and write access. Create a missing database.
- `ReadOnly` — Request read-only access to an existing database.
- `ReadWrite` — Request read and write access to an existing database without creating it.

### `open`

Open a database with creation enabled.

`fn open(path: &[u8]) -> Result<Connection, SqliteError>`

**Args**
- `path` — File name or SQLite URI as bytes. The special path `":memory:"` requests a
  private in-memory database.

**Returns** — `Ok(db)` using `ReadWriteCreate`, or `Err(e)` if the path is invalid or SQLite
cannot open it.

### `open_with_mode`

Select file access explicitly.

`fn open_with_mode(path: &[u8], mode: OpenMode) -> Result<Connection, SqliteError>`

**Args**
- `path` — Same path as [`open`](#open).
- `mode` — One of the [`OpenMode`](#openmode-enum) variants.

**Returns** — `Ok(db)` with the opened connection. A missing file fails in either
existing-file mode.

**Errors** — SQLite open errors propagate. Embedded zero bytes yield code 21.

### `open_memory`

Create a separate temporary database in memory.

`fn open_memory() -> Result<Connection, SqliteError>`

**Returns** — `Ok(db)` with an initially empty database. Closing it discards its contents.
Setup failures return `Err(e)`.

### `close`

Release a connection and report cleanup.

`fn close(@db: Connection) -> Result<void, SqliteError>`

**Args**
- `db` — Connection to consume after ending all loans.

**Returns** — `Ok(())` on success or `Err(e)` if close fails. The caller relinquishes the
handle on either path.

### `exec`

Execute a script and discard result rows.

`fn exec(db: &Connection, sql: &[u8]) -> Result<void, SqliteError>`

**Args**
- `db` — Connection whose schema or data to change.
- `sql` — Trusted SQL containing zero or more statements. Use `prepare` and binding when
  supplying values separately.

**Returns** — `Ok(())` when all statements finish. No result rows or change count are returned.

**Errors** — Execution stops on the first error. Earlier statements can have taken effect.
Use `with_transaction` for a transaction boundary.

### `busy_timeout`

Configure how long SQLite retries a busy lock.

`fn busy_timeout(db: &Connection, milliseconds: i64) -> Result<void, SqliteError>`

**Args**
- `db` — Connection whose busy handler to configure.
- `milliseconds` — Milliseconds from 0 through 2147483647. Zero disables the timeout.

**Returns** — `Ok(())` after installation. A blocking SQLite call occupies the worker.

**Errors** — Code 25 for an out-of-range duration or the SQLite configuration error.

### `interrupt`

Request interruption of work on a connection.

`fn interrupt(db: &Connection) -> void`

**Args**
- `db` — Connection currently executing SQL.

**Effect** — Calls SQLite's interrupt operation and returns no status. An affected statement
can report an interruption. The handle remains task-local.

[Quick lookup](#quick-lookup)

## Connection state

### `last_insert_rowid`

Read the last successful rowid insertion on this connection.

`fn last_insert_rowid(db: &Connection) -> Result<i64, SqliteError>`

**Args**
- `db` — Connection whose local history to inspect.

**Returns** — `Ok(id)` containing the signed row identifier, initially zero. Inserts into
tables without a rowid do not supply a rowid.

### `changes`

Read the latest direct change count.

`fn changes(db: &Connection) -> Result<i64, SqliteError>`

**Args** — Same as [`last_insert_rowid`](#last_insert_rowid).

**Returns** — `Ok(n)` for rows changed directly by the most recent completed INSERT, UPDATE
or DELETE. Running a SELECT does not reset it.

### `total_changes`

Read the cumulative change counter.

`fn total_changes(db: &Connection) -> Result<i64, SqliteError>`

**Args** — Same as [`last_insert_rowid`](#last_insert_rowid).

**Returns** — `Ok(n)` for the SQLite total on this connection since it opened. This includes
changes by triggers. Other connections have separate counters.

### `in_transaction`

Inspect SQLite autocommit state.

`fn in_transaction(db: &Connection) -> bool`

**Args** — Same as [`last_insert_rowid`](#last_insert_rowid).

**Returns** — `true` when autocommit is off, including after `BEGIN`. Use this after an
error to check whether a rollback is still needed.

[Quick lookup](#quick-lookup)

## Prepared statements

### `Statement` struct

Own a prepared statement and keep its connection borrowed. Bind values before the first
step. Read result values only while a row is current. Scope cleanup finalizes the statement.

### `Step` enum

Describe a successful call to `step`.

**Variants**
- `Row` — A row is ready. Column access remains valid until the next step, reset or
  finalization.
- `Done` — Execution completed. Stop the loop. Reset explicitly before running the statement
  again.

### `prepare`

Compile the first SQL statement.

`fn prepare(db: &Connection, sql: &[u8]) -> Result<Statement, SqliteError>`

**Args**
- `db` — Connection supplying tables, functions and execution state.
- `sql` — SQL source bytes. Include placeholders for parameters.

**Returns** — `Ok(stmt)` for the first executable statement. This call ignores subsequent
statements. The statement borrows `db`. SQL bytes can be released.

**Errors** — Code 21 for empty input, no executable statement or embedded NUL. Other errors
come from preparation.

**Example** — For `"SELECT 1; SELECT 2"`, `prepare` accepts the first query.
`prepare_single` rejects the extra statement. `exec` runs both and discards their rows.

### `prepare_single`

Require exactly one executable SQL statement.

`fn prepare_single(db: &Connection, sql: &[u8]) -> Result<Statement, SqliteError>`

**Args** — Same as [`prepare`](#prepare).

**Returns** — `Ok(stmt)` as for `prepare`. Trailing whitespace and comments are allowed.

**Errors** — In addition to preparation errors, a second statement or an invalid SQL tail
gives code 21.

### `step`

Run until the next row or completion.

`fn step(s: &Statement) -> Result<Step, SqliteError>`

**Args**
- `s` — Prepared statement with its current bindings.

**Returns** — `Ok(Step::Row)` or `Ok(Step::Done)`. A successful statement with no result
columns ordinarily reaches `Done` immediately.

**Errors** — `Err(e)` for execution failure, including constraint violations or a busy database.

**Example — bind `?1` at index zero and read the first result column**

```some-lang
import /fmt as fmt;
import /sqlite as sqlite;
import /unwrap;

fn double(n: i64) -> Result<i64, sqlite::SqliteError> {
    let db = sqlite::open_memory()?;
    let stmt = sqlite::prepare(&db, "SELECT ?1 * 2")?;
    sqlite::bind_i64(&stmt, 0, n)?;
    match (sqlite::step(&stmt)?) {
        sqlite::Step::Row => sqlite::column_i64(&stmt, 0),
        sqlite::Step::Done => abort(),
    }
}

fn main() -> void {
    @(fmt::println) { double(21).unwrap() };
}
```

```output
42
```

The [notes example](../../examples/sqlite_notes.lang) shows how to reuse a statement and read several rows.

### `reset`

Rewind a statement for another execution.

`fn reset(s: &Statement) -> Result<void, SqliteError>`

**Args**
- `s` — Statement to reset. This ends access to the current row.

**Returns** — `Ok(())` on success. Bound values remain available. Rebind any values that
should change.

**Errors** — Can report an error from the preceding execution.

### `clear_bindings`

Replace all parameters with NULL.

`fn clear_bindings(s: &Statement) -> Result<void, SqliteError>`

**Args**
- `s` — Prepared statement whose parameters to clear.

**Returns** — `Ok(())` after clearing, or a SQLite error. Use `reset` separately to rewind
execution.

### `finalize`

Release the statement explicitly.

`fn finalize(@stmt: Statement) -> Result<void, SqliteError>`

**Args**
- `stmt` — Owned statement to consume. Finish all uses of its current row first.

**Returns** — `Ok(())` on success. The connection loan from this statement ends.

**Errors** — Can report the last evaluation error. The statement is consumed even on failure.

[Quick lookup](#quick-lookup)

## Parameter slots

### `bind_parameter_count`

Find the extent of the binding slots.

`fn bind_parameter_count(s: &Statement) -> Result<usize, SqliteError>`

**Args**
- `s` — Prepared statement to inspect.

**Returns** — `Ok(n)` where `n` is the largest SQL parameter number, or zero for none. With
`?3` alone the count is three, including the unused positions.

### `bind_parameter_index`

Resolve a parameter by its exact SQL spelling.

`fn bind_parameter_index(s: &Statement, name: &[u8]) -> Result<usize, SqliteError>`

**Args**
- `s` — Statement containing the parameter.
- `name` — Full name including its prefix, for example `":id"` or `"?1"`.

**Returns** — `Ok(i)` with the zero-based index. Repeated occurrences of one named parameter
share a slot.

**Errors** — An unknown name yields code 25. A name containing a zero byte yields code 21.

### `bind_parameter_name`

Resolve a slot back to its name.

`fn bind_parameter_name(s: &Statement, i: usize) -> Result<Option<Array<u8>>, SqliteError>`

**Args**
- `s` — Statement containing the parameter.
- `i` — Zero-based slot below `bind_parameter_count`.

**Returns** — `Ok(Some(bytes))` with the owned name and prefix. An anonymous `?` or an
unused position gives `Ok(None)`.

**Errors** — Out-of-range indices give code 25.

[Quick lookup](#quick-lookup)

## Bind values

Bind before the first `step` or after `reset`. All setters return `Ok(())` on success. Code
25 identifies an invalid slot. SQLite can reject a bind on an active statement. Resetting
preserves previous bindings.

### `bind`

Choose a binder from the value type.

`fn bind<T: sqlite_bind>(s: &Statement, i: usize, v: T) -> Result<void, SqliteError>`

**Args**
- `s` — Prepared statement to update.
- `i` — Zero-based slot. SQL `?1` uses `0`.
- `v` — An `i64`, `f64`, text `&[u8]`, owned blob `Array<u8>`, `Value` or another type
  implementing `sqlite_bind`.

**Returns** — The selected binder's result. A byte slice uses TEXT. Use `bind_blob` to send
the same borrowed bytes as BLOB.

### `sqlite_bind`

Implement binding for a host type.

`interface<T> fn sqlite_bind(v: T, s: &Statement, i: usize) -> Result<void, SqliteError>`

**Args**
- `v` — Host value to convert or consume. This interface takes the value first.
- `s` — Destination statement.
- `i` — Zero-based slot to update.

**Returns** — `Ok(())` after binding one parameter, or `Err(e)` from the binder.

### `bind_null`

Set a single parameter to SQL NULL.

`fn bind_null(s: &Statement, i: usize) -> Result<void, SqliteError>`

**Args**
- `s` — Prepared statement to update.
- `i` — Zero-based slot.

**Returns** — `Ok(())` after replacing the previous value with NULL, or a binding error.

### `bind_i64`

Set an integer parameter.

`fn bind_i64(s: &Statement, i: usize, v: i64) -> Result<void, SqliteError>`

**Args**
- `s` — Prepared statement to update.
- `i` — Zero-based slot.
- `v` — Signed 64-bit integer.

**Returns** — The result of binding the integer to the requested slot.

### `bind_f64`

Set a real parameter.

`fn bind_f64(s: &Statement, i: usize, v: f64) -> Result<void, SqliteError>`

**Args**
- `s` — Prepared statement to update.
- `i` — Zero-based slot.
- `v` — Double-precision value passed to SQLite.

**Returns** — The result of binding the floating-point value.

### `bind_text`

Bind text with an explicit byte length.

`fn bind_text(s: &Statement, i: usize, v: &[u8]) -> Result<void, SqliteError>`

**Args**
- `s` — Prepared statement to update.
- `i` — Zero-based slot.
- `v` — Borrowed bytes with an explicit length. Embedded zeros are permitted. Supply UTF-8
  for `bind_text` or arbitrary bytes for `bind_blob`.

**Returns** — The binding result. SQLite copies the bytes as UTF-8 text. Empty input binds
empty TEXT.

### `bind_blob`

Bind binary data.

`fn bind_blob(s: &Statement, i: usize, v: &[u8]) -> Result<void, SqliteError>`

**Args** — Same as [`bind_text`](#bind_text).

**Returns** — The binding result. SQLite copies `v` as arbitrary BLOB bytes. Empty input
binds an empty BLOB, distinct from NULL.

### `bind_value`

Bind a runtime storage class.

`fn bind_value(s: &Statement, i: usize, value: Value) -> Result<void, SqliteError>`

**Args**
- `s` — Prepared statement to update.
- `i` — Zero-based slot.
- `value` — Owned `Value` to dispatch by variant.

**Returns** — The corresponding typed binder's result. Any owned text or blob is consumed.

[Quick lookup](#quick-lookup)

## Columns and storage classes

The column readers use zero-based positions in the result. Code 25 means an invalid column.
Value readers require `Step::Row` and give code 21 without a current row. Read the storage
class before requesting conversions.

### `ColumnType` enum

Classify the current SQLite value independently of the declared SQL type.

**Variants**
- `ColumnInteger` — Signed INTEGER.
- `ColumnFloat` — REAL stored as a floating-point number.
- `ColumnText` — TEXT.
- `ColumnBlob` — Binary BLOB.
- `ColumnNull` — SQL NULL.

### `Value` enum

Own a single database value with its storage class intact.

**Variants**
- `Null` — SQL NULL without payload.
- `Integer(i64)` — Signed 64-bit integer.
- `Float(f64)` — Double-precision real.
- `Text(Array<u8>)` — Owned text bytes. The wrapper does not validate UTF-8.
- `Blob(Array<u8>)` — Owned binary data, possibly empty.

### `result_column_count`

Inspect result width.

`fn result_column_count(s: &Statement) -> Result<usize, SqliteError> = .column_count`

**Method** — `s.column_count()`.

**Args**
- `s` — Prepared statement, even before stepping.

**Returns** — `Ok(n)` for the number of result columns. Zero indicates a statement without
result columns. A query returning no rows can still have columns.

### `column_name`

Read the name or alias of one result column.

`fn column_name(s: &Statement, i: usize) -> Result<Array<u8>, SqliteError>`

**Args**
- `s` — Prepared statement. No current row is required.
- `i` — Zero-based result column.

**Returns** — `Ok(bytes)` containing an owned name without a terminating zero. Invalid
positions or allocation failures yield `Err(e)`.

### `column_name_len`

Measure a result column name.

`fn column_name_len(s: &Statement, i: usize) -> Result<usize, SqliteError>`

**Args** — Same as [`column_name`](#column_name).

**Returns** — `Ok(n)` with the byte length excluding the terminator.

### `column_name_copy_to`

Copy a column name into caller storage.

`fn column_name_copy_to(s: &Statement, i: usize, dst: &mut [u8]) -> Result<usize, SqliteError>`

**Args**
- `s` — Prepared statement. No current row is required.
- `i` — Zero-based result column.
- `dst` — Writable byte slice. A short destination receives a prefix.

**Returns** — `Ok(n)` with the number copied into `dst[..n]`, at most the capacity. No
terminator is appended. Check `column_name_len` for the full size.

### `column_type`

Inspect the storage class before conversion.

`fn column_type(s: &Statement, i: usize) -> Result<ColumnType, SqliteError>`

**Args**
- `s` — Statement positioned on `Step::Row`.
- `i` — Zero-based result column, below `result_column_count`.

**Returns** — `Ok(kind)` for this row and column, or a column access error. The same column
can have a different class in a later row.

**Example** — For `SELECT NULL, 0, 1.5`, `column_type(&stmt, 0)` gives `ColumnNull` after
the first step. Column 1 is `ColumnInteger`. Column 2 is `ColumnFloat`.

### `column_is_null`

Distinguish SQL NULL from a zero or empty value.

`fn column_is_null(s: &Statement, i: usize) -> Result<bool, SqliteError>`

**Args** — Same as [`column_type`](#column_type).

**Returns** — `Ok(true)` only for `ColumnNull`. Empty text, empty blobs and numeric zero
give `Ok(false)`.

### `column_value`

Copy a value in its current storage class.

`fn column_value(s: &Statement, i: usize) -> Result<Value, SqliteError>`

**Args** — Same as [`column_type`](#column_type).

**Returns** — `Ok(value)` with one of the five `Value` variants. Text and blob arrays
survive subsequent steps and finalization.

### `column_i64`

Read with SQLite integer conversion.

`fn column_i64(s: &Statement, i: usize) -> Result<i64, SqliteError>`

**Args** — Same as [`column_type`](#column_type).

**Returns** — `Ok(n)` after SQLite conversion. NULL converts to zero. Use `column_type`
first to require an actual INTEGER.

### `column_f64`

Read with SQLite floating-point conversion.

`fn column_f64(s: &Statement, i: usize) -> Result<f64, SqliteError>`

**Args** — Same as [`column_type`](#column_type).

**Returns** — `Ok(x)` after SQLite conversion. NULL converts to `0.0`. A typed `f64` row
decoder instead requires REAL.

[Quick lookup](#quick-lookup)

## Text and blob buffers

The row and index checks from [`column_type`](#column_type) apply here. SQLite can convert
values for these reads. Test for NULL first when an empty result must remain distinct. Owned
arrays outlive the statement.

### `column_text`

Read the current value as text bytes.

`fn column_text(s: &Statement, i: usize) -> Result<Array<u8>, SqliteError>`

**Args** — Same as [`column_type`](#column_type).

**Returns** — `Ok(bytes)` with a new `Array<u8>` and no trailing terminator added. Validate
before converting to an owned UTF-8 string.

### `column_blob`

Read the current value as binary bytes.

`fn column_blob(s: &Statement, i: usize) -> Result<Array<u8>, SqliteError>`

**Args** — Same as [`column_type`](#column_type).

**Returns** — `Ok(bytes)` with a new `Array<u8>` containing the entire BLOB representation.

### `column_text_len`

Measure the text representation.

`fn column_text_len(s: &Statement, i: usize) -> Result<usize, SqliteError>`

**Args** — Same as [`column_type`](#column_type).

**Returns** — `Ok(n)` with the number of bytes that `column_text` would return, excluding
the terminator.

### `column_blob_len`

Measure the binary representation.

`fn column_blob_len(s: &Statement, i: usize) -> Result<usize, SqliteError>`

**Args** — Same as [`column_type`](#column_type).

**Returns** — `Ok(n)` with the number of bytes that `column_blob` would return.

### `column_text_copy_to`

Copy the text representation into a fixed buffer.

`fn column_text_copy_to(s: &Statement, i: usize, dst: &mut [u8]) -> Result<usize, SqliteError>`

**Args**
- `s` — Statement on a row.
- `i` — Zero-based result column.
- `dst` — Writable buffer. Its length limits the number of bytes copied.

**Returns** — `Ok(n)` with the number copied into `dst[..n]`. A short buffer can split a
UTF-8 sequence. For example, four bytes of storage receive four of six source bytes.

### `column_blob_copy_to`

Copy the binary representation into a fixed buffer.

`fn column_blob_copy_to(s: &Statement, i: usize, dst: &mut [u8]) -> Result<usize, SqliteError>`

**Args** — Same as [`column_text_copy_to`](#column_text_copy_to).

**Returns** — `Ok(n)` with the copied BLOB prefix length. Compare with `column_blob_len` to
detect truncation.

### `column_text_slice`

Read through the compatibility alias of `column_text`.

`fn column_text_slice(s: &Statement, i: usize) -> Result<Array<u8>, SqliteError>`

**Args** — Same as [`column_type`](#column_type).

**Returns** — Same owned array and errors as [`column_text`](#column_text). The result owns
its bytes despite the suffix.

### `column_blob_slice`

Read through the compatibility alias of `column_blob`.

`fn column_blob_slice(s: &Statement, i: usize) -> Result<Array<u8>, SqliteError>`

**Args** — Same as [`column_type`](#column_type).

**Returns** — Same owned array and errors as [`column_blob`](#column_blob).

### `query_blob`

Run the single-blob convenience operation in a fresh in-memory database.

`fn query_blob(sql: &[u8], input: &[u8], dst: &mut [u8]) -> i32`

**Args**
- `sql` — SQL for `prepare`. The first statement must accept parameter zero and return a
  first column.
- `input` — Blob to bind at slot zero.
- `dst` — Buffer for the complete first column of the first row.

**Returns** — Byte count copied on success. Returns `-1` on a query error, no row or
insufficient capacity. A short destination remains unchanged. For prefix copying use
`column_blob_copy_to`.

[Quick lookup](#quick-lookup)

## Scoped callbacks

### `SqliteWithError` enum

Identify the failing stage of a scoped connection or statement operation.

`enum SqliteWithError<E>`

**Variants**
- `Open(SqliteError)` — Opening or preparation failed before the callback ran.
- `Body(E)` — Callback returned its error `E` and cleanup succeeded.
- `Cleanup(SqliteError)` — Callback succeeded but close or finalization failed.
- `BodyCleanup(E, SqliteError)` — Both failed. The callback error is first and the cleanup
  error second.

### `with_memory`

Use a new in-memory database for one callback.

`fn with_memory<R, E>(body: fn(&Connection) -> Result<R, E>) -> Result<R, SqliteWithError<E>>`

**Args**
- `body` — Callable receiving a borrowed connection once after a successful open. Return
  `Result<R, E>` independent of that connection.

**Returns** — `Ok(result)` after both callback and close succeed, otherwise
`Err(SqliteWithError<E>)` identifying all failures.

### `with_open`

Use a file or URI for one callback.

```text
fn with_open<R, E>(
    path: &[u8],
    body: fn(&Connection) -> Result<R, E>
) -> Result<R, SqliteWithError<E>>
```

**Args**
- `path` — Same path and creation policy as [`open`](#open).
- `body` — Same callback as [`with_memory`](#with_memory).

**Returns** — The callback value after successful close, or `SqliteWithError` for opening,
body or cleanup failures.

### `with_statement`

Prepare and finalize around one callback.

```text
fn with_statement<R, E>(
    db: &Connection,
    sql: &[u8],
    @body: fn(&Statement) -> Result<R, E>
) -> Result<R, SqliteWithError<E>>
```

**Args**
- `db` — Connection on which to prepare.
- `sql` — Input for `prepare`. Only the first statement is prepared.
- `body` — Callback receiving the borrowed statement once. Return an independent result or
  an error of type `E`.

**Returns** — `Ok(result)` after successful finalization, otherwise
`Err(SqliteWithError<E>)`. Preparation failure uses `Open`.

### `SqliteTransactionError` enum

Track the original failure and any rollback failure.

`enum SqliteTransactionError<E>`

**Variants**
- `Begin(SqliteError)` — BEGIN failed. The body did not run.
- `Body(E)` — Body failed. Rollback succeeded or the transaction had already ended.
- `Commit(SqliteError)` — COMMIT failed. Rollback succeeded or was unnecessary.
- `BodyRollback(E, SqliteError)` — Body error followed by rollback error.
- `CommitRollback(SqliteError, SqliteError)` — Commit error followed by rollback error.

### `with_transaction`

Run a callback between BEGIN and COMMIT.

```text
fn with_transaction<R, E>(
    db: &Connection,
    @body: fn(&Connection) -> Result<R, E>
) -> Result<R, SqliteTransactionError<E>>
```

**Args**
- `db` — Connection on which to start a transaction. A nested BEGIN can fail.
- `body` — Callback receiving this connection once after BEGIN succeeds. Return `Ok(value)`
  to commit or `Err(e)` to request rollback. Leave transaction boundaries to the helper.

**Returns** — `Ok(value)` after commit. A body or commit failure triggers rollback only if a
transaction is still active.

**Errors** — `Err(SqliteTransactionError<E>)` preserves the failed stage and both errors
when rollback also fails.

**Example — commit one visit and return its row ID**

```text
fn add_visit(db: &sqlite::Connection) -> Result<i64, sqlite::SqliteError> {
    sqlite::exec(db, "INSERT INTO visits DEFAULT VALUES")?;
    sqlite::last_insert_rowid(db)
}

// The caller creates the visits table before calling record_visit.
fn record_visit(db: &sqlite::Connection) -> Result<i64, sqlite::SqliteTransactionError<sqlite::SqliteError>> {
    sqlite::with_transaction(db, add_visit)
}
```

[Quick lookup](#quick-lookup)

## Typed SQLite commands

In these signatures `sql` denotes [`/sql`](../sql/README.md), `db` denotes this SQLite
module, `str` denotes `/string` and `m` denotes `/meta`. Import `/sql` for the execution
selectors.

### `SQLite` struct

Copyable SQL dialect marker constructed with `SQLite {}`. It selects numbered placeholders,
quoted identifiers, NULL-last sorting and SQLite pagination. Use a `Connection` for actual
execution.

### `table`

Get the SQLite table descriptor for a row type declared with [`@(table)`](../sql/README.md#table).

`fn table<R: sql::table_mapping<SQLite, S = _>>() -> sql::Table<SQLite, R, S>`

**Returns** — A copyable table descriptor for row type `R`. Constructing
the descriptor requires no connection. Build a query with `.query()` or a
[table command](../sql/README.md#table-commands) with `.create_if_not_exists`,
`.insert` or `.delete_where`.

**Errors** — The compiler rejects an unmapped row type. Schema creation
also requires a storage type for every field.

| Field type | SQLite declaration |
| --- | --- |
| `i64`, `bool` | `INTEGER NOT NULL` |
| `f64` | `REAL NOT NULL` |
| `str::String` | `TEXT NOT NULL` |
| `Array<u8>` | `BLOB NOT NULL` |
| `Option<T>` | The storage type of `T` without `NOT NULL` |

For a single `i64` primary key, omit the column from `insert` to let
SQLite assign a row ID. Read it with [`last_insert_rowid`](#last_insert_rowid)
on the same connection. For a nullable column, `Option::None` binds NULL.
Omitting a column lets the database choose its default.

**Example — store and retrieve a note** — See the [complete program](../sql/README.md#table-commands)
and the [HTTP handlers](../../examples/web_notes/app.lang).

### `Row` struct

Driver cursor holding a prepared statement and a column position. A successful advance
resets the index to zero. Typed reads consume columns in order. Finishing a row checks that
no columns remain.

**Errors** — Code 20 for a storage class mismatch, invalid UTF-8, invalid boolean or extra
columns. Code 25 for a missing column.

| SQLite class | Typed result | Bind and read directly |
| --- | --- | --- |
| NULL | `Option<T>` with `None` | [`bind_null`](#bind_null) · [`column_is_null`](#column_is_null) |
| INTEGER | `i64` or `bool` for 0 and 1 | [`bind_i64`](#bind_i64) · [`column_i64`](#column_i64) |
| REAL | `f64` | [`bind_f64`](#bind_f64) · [`column_f64`](#column_f64) |
| TEXT | UTF-8 `String` | [`bind_text`](#bind_text) · [`column_text`](#column_text) |
| BLOB | `Array<u8>` | [`bind_blob`](#bind_blob) · [`column_blob`](#column_blob) |
| Any | `Value` | [`bind_value`](#bind_value) · [`column_value`](#column_value) |

### `argument`

Build one owned SQLite parameter for a typed command.

`interface<T> fn argument(x: T) -> db::Value`

**Args**
- `x` — A `Value`, `i64`, `f64`, `bool`, text slice, owned or borrowed `String`, owned or
  borrowed byte array, or `Option` of a supported value.

**Returns** — A `Value`. Booleans become integers 0 or 1. Byte slices and strings become
text. Arrays become blobs. Borrowed bytes are copied. `None` becomes NULL and `Some(x)` uses
the mapping for `x`.

### `statement`

Build a command from runtime SQL without preparing it yet.

`fn statement<T>(text: &[u8], params: Array<db::Value>) -> sql::Command<SQLite, T>`

**Args**
- `text` — Trusted SQL source for a single statement, copied into the command.
- `params` — Owned `Value` array in zero-based slot order.

**Returns** — A command for expected row type `T`. Choose `void` for `execute`. At execution
the driver prepares one statement and checks the parameter count.

**Errors** — Parameter count mismatch gives code 25 at execution. Incompatible result shape
gives a driver error.

**Example** — `sqlite::statement::<i64>("SELECT ?1", [sqlite::argument(7)])`
builds a command with one bound integer. Calling `.fetch_optional(&conn)?`
returns `Some(7)`.

### `query`

Check a SQL fragment in a fresh empty database at compile time.

`fn query(f: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args**
- `f` — Exactly one SQL statement. Use `:name` for a local binding and a unique identifier
  or [typed alias](checked.md#read-results) for each result column.

**Returns** — `Ok(expansion)` building a typed command at run time. No result columns select
`void`. Execution still requires the application connection.

**Errors** — `Err(m::Error)` for invalid SQL, parameters or aliases. For application tables
use `query_with`.

### `query_with`

Check one SQL statement after installing a schema.

`fn query_with(f: &m::Fragment, schema: &[u8]) -> Result<m::Expansion, m::Error>`

**Args**
- `f` — Same statement as [`query`](#query).
- `schema` — Trusted SQL script to execute in the temporary database on the build host. An
  empty script gives the behavior of `query`.

**Returns** — The same command expansion as `query` with schema names resolved during
preparation. The program must separately install or open a matching runtime schema.

**Errors** — Script errors fail expansion before statement checks. See the
[schema example](checked.md#supply-the-schema).

[Quick lookup](#quick-lookup)

## SQLite pattern predicates

### `glob`

Build a case-sensitive SQLite GLOB condition.

`fn glob(x: sql::Column<SQLite, str::String>, pattern: &[u8]) -> sql::Predicate<SQLite> = .glob`

**Method** — `x.glob(pattern)`.

**Args**
- `x` — Text column in the SQLite dialect.
- `pattern` — Pattern bound as text. Use `*` for any sequence, `?` for one character and
  brackets for a character set.

**Returns** — A predicate for `x GLOB pattern`, for example `"A*"` matches names beginning
with uppercase A.

### `like`

Build a SQLite LIKE condition.

`fn like(x: sql::Column<SQLite, str::String>, pattern: &[u8]) -> sql::Predicate<SQLite> = .like`

**Method** — `x.like(pattern)`.

**Args**
- `x` — Same text column as [`glob`](#glob).
- `pattern` — Bound text using `%` for any sequence and `_` for one character.

**Returns** — A predicate for `x LIKE pattern`. The default SQLite comparison ignores ASCII
letter case.

### `nullable_glob`

Apply `.glob` to optional text.

```text
fn nullable_glob(
    x: sql::Column<SQLite, Option<str::String>>,
    pattern: &[u8]
) -> sql::Predicate<SQLite> = .glob
```

**Method** — `x.glob(pattern)`.

**Args**
- `x` — Nullable SQLite text column.
- `pattern` — Same pattern as [`glob`](#glob).

**Returns** — The same GLOB predicate. A NULL value produces SQL unknown and does not pass a
filter by itself.

### `nullable_like`

Apply `.like` to optional text.

```text
fn nullable_like(
    x: sql::Column<SQLite, Option<str::String>>,
    pattern: &[u8]
) -> sql::Predicate<SQLite> = .like
```

**Method** — `x.like(pattern)`.

**Args**
- `x` — Nullable SQLite text column.
- `pattern` — Same pattern as [`like`](#like).

**Returns** — The same LIKE predicate. To include missing text, combine it with `is_null`
using `or`.

[Quick lookup](#quick-lookup)

## Diagnostics

### `SqliteError` struct

Describe one failed SQLite operation.

**Fields**
- `code: i32` — Numeric result code. Common values include 20 for a type mismatch, 21 for
  invalid use and 25 for an index or parameter count error.

### `error_message`

Look up a result code without a live connection.

`fn error_message(error: &SqliteError) -> Array<u8>`

**Args**
- `error` — The error whose code to describe.

**Returns** — Owned message bytes for that code. The description is independent of a
specific SQL statement.

### `last_error_message`

Copy the connection-specific diagnostic.

`fn last_error_message(db: &Connection) -> Array<u8>`

**Args**
- `db` — Connection immediately after the failed SQLite call. Later calls can change its
  error state.

**Returns** — Owned bytes of SQLite's current message for this connection.

### `error_offset`

Locate the token associated with the last SQL error.

`fn error_offset(db: &Connection) -> Option<usize>`

**Args** — Same as [`last_error_message`](#last_error_message).

**Returns** — `Some(i)` with the zero-based UTF-8 byte offset in the SQL text, or `None` if
SQLite has no token location.

### `version`

Identify the SQLite library in use.

`fn version() -> Array<u8>`

**Returns** — Owned bytes of the linked engine's version string, without a terminating zero.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Networking and databases](../../skills/some-lang/references/14-services.md)
