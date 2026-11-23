# SQLite

The `sqlite` package builds SQLite 3.53.2 from the included C source. The build enables FTS5, R*Tree, and SQLite math functions. It requires CMake 3.20 or later and a C toolchain.

Add the library to the application's `some.toml`. Set the path relative to that manifest.

```toml
[dependencies.sqlite]
path = "../some-lang/packages/sqlite"
```

Import the package with `import sqlite as sqlite;`. Build the project with `some-lang build`. The [notes example](../../examples/sqlite_notes.lang) creates a table, reuses an insert statement, and reads the rows in order.

## Connections and statements

| Operation | API |
| --- | --- |
| Open a file or a SQLite URI | `open(path)` opens for reading and writing and creates a missing file. `open_with_mode(path, mode)` accepts `OpenMode::ReadOnly`, `ReadWrite`, or `ReadWriteCreate`. |
| Open an independent in-memory database | `open_memory()` |
| Execute SQL and discard result rows | `exec(&db, sql)` accepts one or more SQL statements. |
| Prepare a query | `prepare(&db, sql)` compiles the first statement. The returned `Statement` borrows the connection. |
| Execute a prepared statement | `step(&stmt)` returns `Step::Row` for each row and `Step::Done` at the end. |
| Reuse a statement | `reset(&stmt)` restarts execution and keeps the bound values. `clear_bindings(&stmt)` sets every parameter to NULL. |
| Release a handle explicitly | `finalize(move stmt)` and `close(move db)` return a `Result`. Scope exit also releases handles. |
| Read connection state | `last_insert_rowid`, `changes`, and `total_changes` return 64-bit integers. `in_transaction` returns a boolean. |
| Configure lock waits | `busy_timeout(&db, milliseconds)` accepts 0 through 2147483647. Zero disables the timeout. |
| Request interruption | `interrupt(&db)` calls SQLite's interrupt API. Handles are task-local, and a blocking SQLite call occupies its worker. |

## Bind parameters and read rows

Both parameter and column indexes start at **zero**. SQL placeholder `?1` uses binding index `0`. Pass the full name, including the prefix, to `bind_parameter_index(&stmt, ":name")`. Use `bind_parameter_count` to get the largest SQL parameter number.

| SQLite value | Bind | Read |
| --- | --- | --- |
| NULL | `bind_null` | `column_is_null` |
| Integer | `bind_i64` | `column_i64` |
| Real | `bind_f64` | `column_f64` |
| Text | `bind_text` | `column_text` |
| Blob | `bind_blob` | `column_blob` |
| Any storage class | `bind_value` | `column_value` |

`bind(&stmt, index, value)` also accepts an `i64`, an `f64`, a text slice (`&[u8]`), an owned blob (`Array<u8>`), or a `Value`. SQLite copies the bound bytes. Text and blobs can contain zero bytes. An empty text value and an empty blob each retain their storage class.

Use `result_column_count` and `column_name` to inspect a prepared statement. With the import above, `stmt.sqlite::column_count()` also returns the column count. Read values only after `step` returns `Row`. Use `column_type` to inspect the SQLite storage class before requesting a conversion. `column_value` preserves that class as `Value::Null`, `Integer`, `Float`, `Text`, or `Blob`.

`column_name`, `column_text`, and `column_blob` return owned byte arrays. The arrays remain valid after the next step and after finalization. Each has a `_len` variant and a `_copy_to` variant. The latter copies the prefix that fits in the destination and returns the number of bytes copied. `column_text_slice` and `column_blob_slice` also return owned arrays.

## Transactions and errors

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

`with_transaction` starts a transaction, calls the supplied function, and commits on success. If the function or commit fails, the helper rolls back any active transaction. Let the helper control the transaction boundaries. The error identifies the failed stage and preserves the callback's own error type. A rollback failure retains both errors.

`with_open`, `with_memory`, and `with_statement` pass a borrowed handle to a callback. They release the handle when the callback returns. `SqliteWithError<E>` distinguishes an open or prepare error, a callback error, and a cleanup error. `BodyCleanup` contains both errors if the callback and cleanup fail.

A `SqliteError` contains SQLite's numeric result `code`. Use `error_message(&error)` for its description. Call `last_error_message(&db)` immediately after a failed SQLite operation for connection-specific details. Both functions return owned bytes. `version()` returns the linked engine's version.

The original `query_blob(sql, input, dst)` helper still opens a temporary database, binds the input at index zero, and copies the first result blob. It returns the byte count on success or `-1` on failure. A short destination stays unchanged.
