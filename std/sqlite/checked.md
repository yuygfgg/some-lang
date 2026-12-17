# Checked SQLite statements

Use `@(db::query)` to prepare a single SQLite statement at compile time.
The compiler checks the SQL in a fresh in-memory database. The expansion
builds a [`/sql`](../sql/README.md) command. The application supplies the
connection and executes the command at run time.

## Bind a local variable

Use a colon followed by a local name. SQLite assigns one parameter slot to
all occurrences of the same name. The generated code binds the value once.

```some-lang
import /fmt as fmt;
import /sqlite as db;
import /sql;
import /unwrap;

fn main() -> void {
    let conn = db::open_memory().unwrap();
    let n = 21;
    let cmd = @(db::query) {
        SELECT :n + :n AS "total: i64"
    };
    let row = (move cmd).fetch_optional(&conn).unwrap().unwrap();
    @(fmt::println) { row.total };
}
```

```output
42
```

The command owns the parameter data. For text, bind a `&[u8]` or a
`&String`. For a blob, bind a `&Array<u8>`. To bind a reference, first
give the reference its own local name. Use `Option<T>` for a nullable
parameter. For positional parameters, use [`prepare`](README.md) instead.

## Supply the schema

Use `query_with` for a statement that refers to application tables.
Put the schema in an imported module so the transformation and the
application can use the same definitions.

```some-lang schema.lang
export fn ddl() -> &[u8] {
    "CREATE TABLE scores(id INTEGER PRIMARY KEY, points INTEGER)"
}
```

```some-lang
import /fmt as fmt;
import ./schema as schema;
import /sqlite as db;
import /sql;
import /unwrap;

fn main() -> void {
    let conn = db::open_memory().unwrap();
    db::exec(&conn, schema::ddl()).unwrap();
    db::exec(&conn, "INSERT INTO scores VALUES (1, 85)").unwrap();
    let wanted = 1;
    let cmd = @(|f| db::query_with(f, schema::ddl())) {
        SELECT points AS "score: Option<i64>" FROM scores WHERE id = :wanted
    };
    let row = (move cmd).fetch_optional(&conn).unwrap().unwrap();
    @(fmt::println) { row.score.unwrap_or(0) };
}
```

```output
85
```

The transformation executes the schema script on the build host.
Use trusted scripts only. The build does not check the schema of the
application connection. A schema change can cause a run-time error.

## Read results

Give each result column a unique some-lang identifier. A plain alias
such as `AS score` yields `db::Value`. Use a quoted alias with a type to
request a specific decoder. The decoder checks each value at run time.

| Column alias | Accepted SQLite values |
| --- | --- |
| `"id: i64"` | Integer |
| `"mean: f64"` | Real |
| `"enabled: bool"` | Integer 0 or 1 |
| `"title: String"` | UTF-8 text |
| `"data: Array<u8>"` | Blob |
| `"score: Option<i64>"` | NULL or integer. `Option` accepts any of the five types above. |

Use `fetch_optional` to read the first row, `fetch_all` to collect all rows,
or `fetch` to iterate over results. A statement with no result columns
supports `execute`. Each operation consumes the command.

## Inspect a prepared statement

The transformation uses three [SQLite](README.md) operations that are
also available at run time.

| Operation | Result |
| --- | --- |
| `db::prepare_single(&conn, sql)` | Prepares one statement. Empty input and extra statements return code 21. |
| `db::bind_parameter_name(&stmt, index)` | Returns the name with its prefix or `None` for an unnamed slot. Indices start at zero. |
| `db::error_offset(&conn)` | Returns the UTF-8 byte offset of the token that caused the last SQL error, if available. |

[SQLite](README.md) · [Source transformations](../../docs/meta.md)
