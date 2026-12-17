# Typed queries with `/sql`

Use `/sql` to compose a query and [`/sqlite`](../sqlite/README.md) to run
it. SQLite is the only database driver in the SDK. Import both modules
directly from the SDK. You need CMake 3.20 or later and a C/C++ toolchain
to run SQLite programs.

For a fixed SQL statement, see [checked SQLite statements](../sqlite/checked.md).
For a complete join, see the [player report](../../examples/sql_report.lang).

## Select the top scores

Save the example as `main.lang`. Run `some-lang run main.lang`.

```some-lang
import /fmt as fmt;
import /sql;
import /sqlite as db;
import /string as str;
import /unwrap;

@(table)
struct Player { id: i64; name: str::String; score: Option<i64>; }

fn run(minimum: i64) -> Result<void, db::SqliteError> {
    let conn = db::open_memory()?;
    db::exec(&conn, "CREATE TABLE players(id INTEGER, name TEXT, score INTEGER)")?;
    db::exec(&conn, "INSERT INTO players VALUES (1,'Kim',90),(2,'Jo',NULL),(3,'Sam',75)")?;
    let q = @(query) {
        players(db::SQLite {})
            .where(|p| p.score >= minimum)
            .order_by_desc(|p| p.score)
            .then_by(|p| p.id)
            .select(|p| (p.id, p.name))
            .take(2)
    };
    let rows: Array<(i64, str::String)> = (move q).fetch_all(&conn)?;
    db::close(move conn)?;
    for (row in move rows) {
        @(fmt::println) { "{} {}", row.0, row.1 };
    }
    Result::Ok(())
}

fn main() -> void { run(70).unwrap(); }
```

```output
1 Kim
3 Sam
```

The table function takes a dialect value. Building `q` saves the query and
its bound values. Only `fetch_all` needs the connection. The result owns its
strings, so the program can close the connection before it prints the rows.

The SQLite driver prepares this SQL and binds 70 at parameter `?1`.

```sql
SELECT t."id", t."name"
FROM "players" AS t
WHERE t."score" >= ?1
ORDER BY t."score" DESC NULLS LAST, t."id" ASC NULLS LAST
LIMIT 2
```

## Declare a table

`@(table)` keeps the struct and generates a column bundle, a query function,
a projection and a row decoder. For `Player` the generated type is
`PlayerColumns<D>`. The function `players(d)` returns
`Query<D, PlayerColumns<D>>`. An exported struct also exports the function
and column bundle. Private fields stay private.

| Declaration before `struct Player` | SQL table | Function |
| --- | --- | --- |
| `@(table)` | `players` | `players(d)` |
| `@(\|f\| table_as(f, "roster"))` | `roster` | `roster(d)` |
| `@(\|f\| table_named(f, "2026 roster", "roster"))` | `2026 roster` | `roster(d)` |

The default name uses snake case followed by the letter `s`. Specify the name
for irregular plurals. Each field name selects the column of the same name.
Use a nonempty struct without type parameters. The decoder reads columns in
projection order, independent of their physical order in the table.

The declaration describes the expected schema. It does not create a table or
inspect a database. The compiler checks field names and types against the
declaration. SQLite checks the actual identifiers when it prepares the query.
The decoder checks each value when it reads the row.

## Choose the query syntax

Three forms build the same query. Each example assumes the `Player` declaration
above and a local `minimum: i64`. The first uses ordinary function calls.

```text
players(db::SQLite {})
    .where(|p| p.score.ge(minimum))
    .order_by_desc(|p| p.score)
    .select(|p| p.name)
```

The transformation `@(query)` rewrites operators in the predicates of
`where`, `or_where` and `join`. Run `some-lang dump expanded main.lang` to
inspect the calls before type checking.

```text
@(query) {
    players(db::SQLite {})
        .where(|p| p.score >= minimum)
        .order_by_desc(|p| p.score)
        .select(|p| p.name)
}
```

The clause form introduces one range variable. It accepts an optional
`where`, an optional `orderby` and a final `select`. The default order is
ascending. Use the method form for joins and additional sort keys.

```text
@(query) {
    from p in players(db::SQLite {})
    where p.score >= minimum
    orderby p.score descending
    select p.name
}
```

Use `import /sql;` to bring the selectors into scope. With
`import /sql as sql;` use `@(sql::table)`, `@(sql::query)` and qualified
selectors such as `.sql::where(...)` and `.sql::fetch_all(&conn)`.
If you also need iterator adapters, use `import /iter as iter;` to keep
`.iter::take(n)` separate from SQL `.take(n)`.

### Predicates and parameters

Put a column on the left of each comparison. The right operand can be a
compatible column or a host value. For example, `p.score >= floor + 1`
computes `floor + 1` once when the query is built. Each builder closure runs
once on column descriptors. The database evaluates the resulting SQL for
the rows. A host function that expects a row value cannot consume a column.

| Predicate syntax | Calls after expansion |
| --- | --- |
| `p.id == n`, `p.id != n` | `p.id.eq(n)`, `p.id.ne(n)` |
| `p.id < n`, `p.id <= n` | `p.id.lt(n)`, `p.id.le(n)` |
| `p.id > n`, `p.id >= n` | `p.id.gt(n)`, `p.id.ge(n)` |
| `a && b`, `a \|\| b`, `!a` | `a.and(b)`, `a.or(b)`, `a.not()` |
| `p.score.is_null()`, `p.score.is_not_null()` | Test a nullable column directly |
| `p.name.db::glob("A*")`, `p.name.db::like("A%")` | Use the SQLite pattern operators |

SQL uses three-valued logic. A comparison with NULL gives an unknown result.
`WHERE` keeps only true results. Use `is_null` to include rows without a score.
Both sides of a logical operator build SQL. Do not rely on host short-circuit
evaluation for their argument expressions.

The SQLite adapter copies text and blob parameters into the query. Use a
byte slice or `&str::String` for text and `&Array<u8>` for a blob. For an
owned local, capture a borrow explicitly, for example
`.where(|p| with (name = &label) p.name.eq(name))`. Values go through
parameter binding. A value cannot change the table, column or SQL operator.

## Compose and execute

A named query transfers ownership with `move`. A fresh expression can go
directly into the next operation. A function can return a query and its
caller can add a filter or choose the projection.

```text
fn eligible(n: i64) -> Query<db::SQLite, PlayerColumns<db::SQLite>> {
    players(db::SQLite {}).where(|p| p.score.ge(n))
}

let @q = eligible(70);
if (exclude_first) { q = (move q).where(|p| p.id.ne(1)); }
let names = (move q).select(|p| p.name).fetch_all(&conn)?;
```

| Operation | Effect |
| --- | --- |
| `where`, `or_where` | Combine the existing filter with the new predicate using AND or OR. |
| `order_by`, `order_by_desc` | Start an ordering. The SQLite adapter puts NULL last in either direction. |
| `then_by`, `then_by_desc` | Append a sort key. Use a unique last key for reproducible pages. |
| `skip(n)`, `take(n)` | Skip or retain rows at this position in the chain. Both counts have type `usize`. |
| `select(\|p\| p.id)` | Select one column. A pair or triple selects several values. Tuples can nest. The default projection decodes the complete record. |
| `join(other, \|a, b\| a.id.eq(b.owner_id))` | Inner join two queries of the same dialect. Subsequent closures receive a pair. Order the join result explicitly. |
| `count()` | Count rows in the current query. The result type is `i64`. |
| `aggregate(\|p\| p.score.avg())` | Compute an average. SQLite returns `Option<f64>` for integer or real input. No non-NULL input gives `None`. |
| `group_by(\|p\| p.team_id)` | Group by one column on a model that has this field. Follow with `count` or `aggregate` to get one key and result per group. |
| `compile()` | Consume a query and return a typed `Command` with SQL bytes in `text` and bound values in `params`. This step performs no database I/O. |

Moving a filter past `take` can change the result. For example,
`order_by(...).take(10).where(...)` filters only the first ten rows. The
builder creates a derived table when this order requires one. Aggregation
also respects a preceding page. The [report example](../../examples/sql_report.lang)
joins a page to another table.

### Read rows

The following operations consume a query or command. They return `Result`
with the driver's error type. Use `?` in a function with that error type.

| Operation | Success value |
| --- | --- |
| `fetch_all(&conn)` | An `Array<T>`. An empty query returns an empty array. |
| `fetch_optional(&conn)` | The first row as `Option<T>`. Additional rows are discarded. |
| `fetch(&conn)` | A cursor that yields `Result<T, E>`. After an error or end of input, `next` returns `None`. |
| `execute(&conn)` | The affected row count for a SQLite command without result columns. |

A cursor holds the statement and borrows the connection. Drop the cursor
before closing the connection. To stop early, leave the loop and drop the
cursor. To run local transformations after fetching, pass the cursor to
[`/iter`](../iter/README.md) and handle each row's `Result`.

```text
let @rows = eligible(70).fetch(&conn)?;
for (item in &mut rows) {
    let player = (move item)?;
    @(fmt::println) { player.name };
}
drop rows;
```

SQLite decodes integers as `i64`, reals as `f64`, UTF-8 text as
`str::String` and blobs as `Array<u8>`. A `bool` requires the integer 0 or 1.
Use `Option<T>` for a nullable scalar. For example, `fetch_optional` on a
nullable integer distinguishes no row (`None`) from a row with NULL
(`Some(None)`). A storage class mismatch, invalid UTF-8 or an extra result
column returns SQLite code 20. A missing column or an incorrect parameter
count returns code 25.

## Implement a dialect

Import `/sql/core` for the builder interfaces without the transformations.
The [test dialect](../../tests/fixtures/sql/preview.lang) implements SQL
generation only. The [portability test](../../tests/fixtures/sql/portable.lang)
uses the same generic query for this dialect and SQLite.

1. Define a copyable dialect type `D`. Implement `placeholder` to associate
   the backend's parameter type with `D`. Positions start at one.
2. Implement `identifier`, `ordering` and `pagination`. Quote identifiers
   and put NULL last for portable sort keys.
3. Implement `parameter<D, T>` for each accepted input type. Return an
   owned parameter value. The builder creates `Part::Bind` for that value.
   Reserve `Part::Text` for trusted SQL syntax in driver code.
4. Add optional operations on `Column<D, T>`. For example, `avg<T, R>`
   determines its result type `R` from the dialect and the input column.
   The SQLite adapter also defines the `glob` and `like` selectors.
5. For execution, implement `open_rows` on the connection and `advance`,
   `read`, `take_null` and `finish_row` on the cursor. Implement `execute`
   for statements without result columns. See the
   [SQLite adapter](../sqlite/driver.lang).

A driver can also return a `Command<D, R>` from its own native SQL parser.
The shared query builder does not parse database-specific SQL.

[Standard library](../README.md) · [SQLite](../sqlite/README.md)
