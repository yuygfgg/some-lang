# Typed queries with `/sql`

Use `import /sql;` for typed tables, queries and write commands. A dialect determines how
to render SQL. A connection executes the command. The SDK supplies the
[SQLite driver](../sqlite/README.md).

Write [method chains](#build-a-query) directly. Use [`@(query)`](#query)
only for `from … select` clauses. Both forms support the same
[predicate operators](#predicate-operators) and produce a typed `Query`.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Table and query transformations](#table-and-query-transformations) | [`table`](#table) · [`table_as`](#table_as) · [`table_named`](#table_named) · [`query`](#query) |
| [Table commands](#table-commands) | [`Table`](#table-struct) · [`table_of`](#table_of) · [`table_query` (`.query`)](#table_query) · [`create_if_not_exists`](#create_if_not_exists) · [`insert`](#insert) · [`delete_where`](#delete_where) |
| [Table mappings](#table-mappings) | [`table_mapping`](#table_mapping) · [`StorageType`](#storagetype-struct) · [`storage_type`](#storage_type) · [`ColumnDef`](#columndef-struct) · [`column_defs`](#column_defs) · [`column_def`](#column_def) · [`bind_insert`](#bind_insert) · [`write_label`](#write_label) |
| [Build a query](#build-a-query) | [`Query`](#query-struct) · [`scan`](#scan) · [`where`](#where) · [`or_where`](#or_where) · [`select`](#select) · [`inner_join` (`.join`)](#inner_join) |
| [Ordering and pages](#ordering-and-pages) | [`order_by`](#order_by) · [`order_by_desc`](#order_by_desc) · [`then_by`](#then_by) · [`then_by_desc`](#then_by_desc) · [`take`](#take) · [`skip`](#skip) |
| [Predicates](#predicates) | [`Predicate`](#predicate-struct) · [Operators](#predicate-operators) · [`eq`](#eq) · [`ne`](#ne) · [`lt`](#lt) · [`le`](#le) · [`gt`](#gt) · [`ge`](#ge) · [`is_null`](#is_null) · [`is_not_null`](#is_not_null) · [`and`](#and) · [`or`](#or) · [`not`](#not) |
| [Aggregation](#aggregation) | [`Expr`](#expr-struct) · [`avg`](#avg) · [`count_rows`](#count_rows) · [`aggregate`](#aggregate) · [`count`](#count) · [`Grouped`](#grouped-struct) · [`group_by`](#group_by) · [`grouped_aggregate` (`.aggregate`)](#grouped_aggregate) · [`grouped_count` (`.count`)](#grouped_count) |
| [Commands and execution](#commands-and-execution) | [`Command`](#command-struct) · [`compile`](#compile) · [`execute`](#execute) · [`Rows`](#rows-struct) · [`fetch`](#fetch) · [`fetch_all`](#fetch_all) · [`fetch_optional`](#fetch_optional) |
| [Cursor implementations](#cursor-implementations) | [`Cursor`](#cursor-interface) · [`open_rows`](#open_rows) · [`advance`](#advance) · [`read`](#read) · [`take_null`](#take_null) · [`finish_row`](#finish_row) |
| [Columns and projections](#columns-and-projections) | [`Column`](#column-struct) · [`column`](#column) · [`field`](#field) · [`Projection`](#projection-interface) · [`project`](#project) · [`Relation`](#relation-enum) · [`alias`](#alias) · [`Field`](#field-struct) · [`named_field`](#named_field) · [`projected`](#projected) · [`write_field`](#write_field) |
| [Build SQL fragments](#build-sql-fragments) | [`Part`](#part-enum) · [`predicate`](#predicate) · [`parts`](#parts) · [`extend_sql`](#extend_sql) · [`parameter`](#parameter) · [`operand`](#operand) · [`compare`](#compare) |
| [Dialect implementations](#dialect-implementations) | [`Dialect`](#dialect-interface) · [`placeholder`](#placeholder) · [`identifier`](#identifier) · [`pagination`](#pagination) · [`ordering`](#ordering) · [`standard_order`](#standard_order) · [`append_sql`](#append_sql) · [`decimal`](#decimal) · [`quoted`](#quoted) |

[Top scores](#query) · [Join example](../../examples/sql_report.lang) · [HTTP notes service](../../examples/web_notes/README.md#storage) · [Checked SQL](../sqlite/checked.md) · [Standard library](../README.md) · [SQLite](../sqlite/README.md)

## Table and query transformations

These four entries require `/sql`. The remaining entries are also available from
`/sql/core`. The alias `m` in the signatures means [`/meta`](../meta/README.md).

### `table`

Map a row type to a table and generate a query entry point.

`fn table(input: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args**
- `input` — One nonempty struct declaration with no type parameters. Each field supplies its
  SQL name and expected decoder type.

**Returns** — `Ok(expansion)` keeping the struct and adding a column bundle, query function,
projection, decoder and [table mapping](#table_mapping). `HTTPEvent` generates
`HTTPEventColumns<D>` and `http_events(d)` for table `http_events`. Use
[`table_of`](#table_of) to create the table or write rows.

**Errors** — `Err(m::Error)` for invalid declarations or generated names. This
transformation neither connects to the database nor creates the table.

The default name uses snake case followed by `s`. Private fields stay private.
The decoder follows projection order, regardless of physical column order.

| Declaration before `struct Player` | SQL table | Function |
| --- | --- | --- |
| `@(table)` | `players` | `players(d)` |
| `@(\|f\| table_as(f, "roster"))` | `roster` | `roster(d)` |
| `@(\|f\| table_named(f, "2026 roster", "roster"))` | `2026 roster` | `roster(d)` |

### `table_as`

Override both default names with a single spelling.

`fn table_as(input: &m::Fragment, name: &[u8]) -> Result<m::Expansion, m::Error>`

**Args**
- `input` — Same declaration as [`table`](#table).
- `name` — A valid some-lang identifier to use as both SQL table name and generated function
  name.

**Returns** — The same expansion as `table` with the supplied name. For example, `"people"`
selects table `people` through `people(d)`.

**Errors** — The checks from `table` apply. Use `table_named` when the SQL name cannot be a
function name.

### `table_named`

Choose the database and some-lang names separately.

`fn table_named(input: &m::Fragment, name: &[u8], entry: &[u8]) -> Result<m::Expansion, m::Error>`

**Args**
- `input` — Same declaration as [`table`](#table).
- `name` — Nonempty UTF-8 table name without zero bytes. Spaces are permitted.
- `entry` — One valid some-lang binding name for the generated query function.

**Returns** — A table expansion using `entry(d)` to scan `name`. An exported row also
exports the function and column bundle.

**Errors** — Invalid names or a rejected row declaration give `Err(m::Error)`.

### `query`

Translate a `from … select` expression into typed builder calls.

`fn query(f: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args**
- `f` — A `from name in source` clause, an optional `where`, an optional
  `orderby` and a final `select`, in that order. Use one range variable.
  The sort key accepts `ascending` (the default) or `descending`.

**Returns** — `Ok(expansion)` containing the rewritten expression. At run time it constructs
the same typed query as the corresponding method calls.

**Errors** — The transformation rejects a method chain, a missing `select`,
or clauses in the wrong order. The compiler checks the generated operations
and operand types.

**See also** — [`sqlite::query`](../sqlite/README.md#query) checks SQLite statement text.

**Example — select the top two qualifying scores**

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
        from p in players(db::SQLite {})
        where p.score >= minimum
        orderby p.score descending
        select (p.id, p.name)
    }.then_by(|row| row.0).take(2);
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

The closing brace ends the clause syntax. The ordinary methods `then_by`
and `take` use the projected pair to break ties by ID and limit the page.
Only `fetch_all` needs the connection. The result owns its strings, so the
program can close the connection before it prints the rows.

The SQLite driver prepares this SQL and binds 70 at parameter `?1`.

```sql
SELECT t."id", t."name"
FROM "players" AS t
WHERE t."score" >= ?1
ORDER BY t."score" DESC NULLS LAST, t."id" ASC NULLS LAST
LIMIT 2
```

The transformation keeps each clause expression intact. For example,
`where p.score >= minimum` becomes a call to `.where(|p| p.score >= minimum)`.
The comparison of a column with a host value builds a [predicate](#predicate-operators).

[Quick lookup](#quick-lookup)

## Table commands

Use a [`Table`](#table-struct) for schema creation, insertion and deletion.
Use a [`Query`](#query-struct) for reading rows. A filtered query, a join
or a page cannot become a write target. Each write produces a
[`Command<D, void>`](#command-struct). Call [`execute`](#execute) on the
command to send it to a connection.

**Example — create, write, read and delete a note**

```some-lang
import /fmt as fmt;
import /sql;
import /sqlite as db;
import /string as str;
import /unwrap;

@(table)
struct Note { id: i64; title: str::String; }

fn run() -> Result<void, db::SqliteError> {
    let conn = db::open_memory()?;
    let target = db::table::<Note>();
    let _ = target.create_if_not_exists(|n| n.id).execute(&conn)?;
    let _ = target.insert(|n| n.title, "Mia's list").execute(&conn)?;
    let id = db::last_insert_rowid(&conn)?;

    let result = @(query) {
        from n in notes(db::SQLite {})
        where n.id == id
        select n
    }.fetch_optional(&conn)?;
    let note = (move result).unwrap();
    @(fmt::println) { note.title };

    let removed = target.delete_where(|n| n.id == id).execute(&conn)?;
    @(fmt::println) { removed };
    db::close(move conn)
}

fn main() -> void { run().unwrap(); }
```

```output
Mia's list
1
```

SQLite assigns the omitted integer primary key. The title goes into a bound
parameter. The apostrophe in the title is part of the value.

### `Table` struct

Identify one base table for row type `R` and dialect `D`.

`struct Table<D, R, S> { db: D; name: &[u8]; columns: S; }`

**Fields**
- `db` — Dialect value. It supplies identifier quoting and parameter syntax.
- `name` — Borrowed SQL table name. The dialect quotes the whole name as one identifier.
- `columns` — Column bundle of type `S`. For `Note` above this is `NoteColumns<D>`.

The mapping generated by [`table`](#table) contains no connection. You can
reuse this copyable descriptor across commands.

### `table_of`

Get a table descriptor for a mapped row type and a dialect.

`fn table_of<R: table_mapping<D, S = _>, D>(db: D) -> Table<D, R, S>`

**Args**
- `db` — Dialect value to store in the descriptor.

**Returns** — The descriptor supplied by [`table_mapping`](#table_mapping).
For SQLite, [`db::table::<Note>()`](../sqlite/README.md#table) is shorthand
for `table_of::<Note, db::SQLite>(db::SQLite {})`.

**Errors** — The compiler rejects a row type without a mapping for `D`.

### `table_query`

Start a query that selects every mapped field in declaration order.

```text
fn table_query<D: Dialect<V = _>, R, S: Projection<D, R>>(
    table: Table<D, R, S>
) -> Query<D, S> = .query
```

**Method** — `target.query()`.

**Args**
- `table` — Base table to scan.

**Returns** — An unfiltered [`Query`](#query-struct) that decodes each row as
`R`. For the example above, `target.query()` and `notes(db::SQLite {})`
start the same query.

### `create_if_not_exists`

Build a table creation command with an explicit primary key.

```text
fn create_if_not_exists<
    D: Dialect<V = _>, R, S: Copy + column_defs<D>, K: Projection<D, T = _>
>(table: Table<D, R, S>, @key: fn(S) -> K) -> Command<D, void> = .create_if_not_exists
```

**Args**
- `table` — Mapping that supplies all columns, including private fields.
- `key` — Callback that selects one column or a tuple of columns from the bundle.
  For a compound key, the tuple determines the key order.

**Returns** — A `CREATE TABLE IF NOT EXISTS` command with no parameters.
The dialect supplies a [storage type](#storage_type) for each field.
The builder adds `NOT NULL` to required fields. An `Option<T>` field permits
NULL. Choose non-nullable fields for the primary key.

**Errors** — A missing storage type or an unknown field fails compilation.
The driver reports database errors when you execute the command.
An existing table keeps its data and definition. This operation does not
compare schemas or migrate an existing table.

### `insert`

Build a single-row insert with typed values in the selected column order.

```text
fn insert<D: Dialect<V = _>, R, S, A, P: bind_insert<D, A>>(
    table: Table<D, R, S>, @pick: fn(S) -> P, values: A
) -> Command<D, void> = .insert
```

**Args**
- `table` — Base table that receives the row.
- `pick` — Callback that selects one column, a pair or a triple. Nest tuples
  for larger sets of columns. Select each destination once.
- `values` — One value or a tuple with the same shape as the selection.
  Each value must match the corresponding column and dialect. SQLite copies
  borrowed text and blobs into the command.

**Returns** — An `INSERT` command with one bound parameter per selected
column. The database supplies defaults for omitted columns.

**Errors** — The compiler checks column names, value types and tuple shape.
The database checks constraints at execution, including required columns
that have no default.

**Example — select the insertion order and bind a nullable value**

```some-lang
import /fmt as fmt;
import /sql;
import /sqlite as db;
import /unwrap;

@(table)
struct Score { team: i64; player: i64; points: Option<i64>; }

fn main() -> void {
    let conn = db::open_memory().unwrap();
    let scores = db::table::<Score>();
    let _ = scores.create_if_not_exists(|s| (s.team, s.player)).execute(&conn).unwrap();
    let missing: Option<i64> = Option::None;
    let add = scores.insert(|s| (s.player, s.team, s.points), (7, 2, missing));
    let _ = (move add).execute(&conn).unwrap();
    let row = scores.query().where(|s| s.points.is_null()).fetch_optional(&conn).unwrap().unwrap();
    @(fmt::println) { "{} {}", row.team, row.player };
    db::close(move conn).unwrap();
}
```

```output
2 7
```

### `delete_where`

Build a deletion command for rows that satisfy a predicate.

```text
fn delete_where<D: Dialect<V = _>, R, S>(
    table: Table<D, R, S>, @test: fn(S) -> Predicate<D>
) -> Command<D, void> = .delete_where
```

**Args**
- `table` — Base table from which to remove rows.
- `test` — Required callback that builds a [predicate](#predicates) from
  the columns. The callback runs once. The database evaluates the predicate
  for each row.

**Returns** — A `DELETE FROM … AS t WHERE …` command. With SQLite,
`execute` returns the number of deleted rows. Zero means no row matched.

**Errors** — A missing predicate or a callback that returns a plain `bool`
fails compilation. The driver reports execution errors.

Use `target.delete_where(|n| n.id == id)` to delete by ID. Combine conditions
with [`&&`](#and) or [`||`](#or).

[Quick lookup](#quick-lookup)

## Build a query

Each builder consumes the incoming query. A callback runs once during construction on column
descriptors. The database evaluates the resulting expressions when the command runs. `D`
denotes the dialect and `S` the current bundle of columns.

### `Query` struct

A composable selection with a dialect, a projection of shape `S`, and the clauses built so
far. It can hold borrowed identifiers and owned parameters. Use [`compile`](#compile) to
inspect the SQL or [`fetch`](#fetch) to run it.

`struct Query<D: Dialect<V = _>, S>`

### `scan`

Start a selection over a named table.

`fn scan<D: Dialect<V = _>, S: Projection<D, T = _>>(db: D, table: &[u8], shape: S) -> Query<D, S>`

**Args**
- `db` — Copyable dialect value, such as `db::SQLite {}`.
- `table` — Borrowed SQL table name. The dialect quotes it as one identifier.
- `shape` — Column or bundle describing the fields to read in decoder order.

**Returns** — A query with the supplied shape, no filter or ordering, zero offset and no
limit. The source uses alias `t`.

### `where`

Keep rows that satisfy an additional condition.

```text
fn where<D: Dialect<V = _>, S: Projection<D, T = _>>(
    q: Query<D, S>,
    test: fn(S) -> Predicate<D>
) -> Query<D, S> = .where
```

**Method** — `(move q).where(test)`.

**Args**
- `q` — Current query. A prior page becomes a subquery so filtering applies to that page.
- `test` — Callback receiving the column bundle and returning a `Predicate<D>`. For example,
  a score column can produce `p.score >= 70`.

**Returns** — A query of the same shape. The first condition starts a filter. Later
conditions combine with the current filter using `AND`. SQL keeps only true results.

**Example** — `.take(10).where(test)` filters just the first ten rows.
`.where(test).take(10)` can search the whole input for ten qualifying rows.
The [report example](../../examples/sql_report.lang) joins a page to a second table.

### `or_where`

Add an alternative condition.

```text
fn or_where<D: Dialect<V = _>, S: Projection<D, T = _>>(
    q: Query<D, S>,
    test: fn(S) -> Predicate<D>
) -> Query<D, S> = .or_where
```

**Method** — `(move q).or_where(test)`.

**Args** — Same as [`where`](#where).

**Returns** — A query using `OR` with the current filter. Without a current filter the new
predicate stands alone. A filter inside a prior page stays inside that page.

### `select`

Change the output projection.

```text
fn select<D: Dialect<V = _>, S, P: Projection<D, T = _>>(
    q: Query<D, S>,
    @pick: fn(S) -> P
) -> Query<D, P> = .select
```

**Method** — `(move q).select(pick)`.

**Args**
- `q` — Query whose clauses and dialect to retain.
- `pick` — Callback mapping the current shape to another projection, such as one column, a
  pair or a triple.

**Returns** — A `Query<D, P>`. Later callbacks see the new shape. Its projection determines
the decoded row type and field order.

### `inner_join`

Pair matching rows from two sources.

```text
fn inner_join<D: Dialect<V = _>, S: Projection<D, A = _>, U: Projection<D, B = _>>(
    left: Query<D, S>,
    right: Query<D, U>,
    @on: fn(S, U) -> Predicate<D>
) -> Query<D, (S, U)> = .join
```

**Method** — `(move left).join(move right, on)`.

**Args**
- `left` — First query, consumed with its filters and page.
- `right` — Second query for the same dialect, also consumed.
- `on` — Callback receiving the left then the right column bundles. Return a predicate for
  the SQL `ON` clause, such as `|p, team| p.team_id == team.id`.

**Returns** — A query of pairs `(S, U)`. Only matching pairs survive. Input ordering does
not define the final pair order. Apply a new ordering to the join.

[Quick lookup](#quick-lookup)

## Ordering and pages

### `order_by`

Start a new ascending sort.

```text
fn order_by<D: Dialect<V = _>, S: Projection<D, T = _>, K>(
    q: Query<D, S>,
    key: fn(S) -> Column<D, K>
) -> Query<D, S> = .order_by
```

**Method** — `(move q).order_by(key)`.

**Args**
- `q` — Query to consume. A prior page is preserved before the new sort.
- `key` — Callback from the current bundle to one column. For example, `p.id` can provide a
  unique order.

**Returns** — A query with the previous outer sort keys replaced. SQLite places NULL last.
Use `then_by` for a secondary key.

**Example** — To sort by descending score, then ascending ID for ties, use
`.order_by_desc(|p| p.score).then_by(|p| p.id)`. A second `order_by` would replace the score
ordering.

### `order_by_desc`

Start a new descending sort.

```text
fn order_by_desc<D: Dialect<V = _>, S: Projection<D, T = _>, K>(
    q: Query<D, S>,
    key: fn(S) -> Column<D, K>
) -> Query<D, S> = .order_by_desc
```

**Method** — `(move q).order_by_desc(key)`.

**Args** — Same as [`order_by`](#order_by).

**Returns** — A query with the previous outer sort keys replaced by this descending key.
SQLite places NULL last.

### `then_by`

Append an ascending tie breaker.

```text
fn then_by<D: Dialect<V = _>, S: Projection<D, T = _>, K>(
    q: Query<D, S>,
    key: fn(S) -> Column<D, K>
) -> Query<D, S> = .then_by
```

**Method** — `(move q).then_by(key)`.

**Args** — Same as [`order_by`](#order_by).

**Returns** — A query preserving earlier keys and using this column for ties. With no
existing key this becomes the first key.

### `then_by_desc`

Append a descending tie breaker.

```text
fn then_by_desc<D: Dialect<V = _>, S: Projection<D, T = _>, K>(
    q: Query<D, S>,
    key: fn(S) -> Column<D, K>
) -> Query<D, S> = .then_by_desc
```

**Method** — `(move q).then_by_desc(key)`.

**Args** — Same as [`order_by`](#order_by).

**Returns** — A query preserving earlier keys and comparing tied rows by this column in
descending order.

### `take`

Cap the number of rows in the current page.

`fn take<D: Dialect<V = _>, S>(@q: Query<D, S>, n: usize) -> Query<D, S> = .take`

**Method** — `(move q).take(n)`.

**Args**
- `q` — Query to limit. Use a deterministic order for repeatable results.
- `n` — Maximum rows to keep, including zero.

**Returns** — The same shape with the smaller of `n` and any current limit.
`take(5).take(2)` keeps at most two rows.

### `skip`

Discard rows from the front of the current result.

`fn skip<D: Dialect<V = _>, S: Projection<D, T = _>>(q: Query<D, S>, n: usize) -> Query<D, S> = .skip`

**Method** — `(move q).skip(n)`.

**Args**
- `q` — Query to page. A previous limit or nonzero offset applies first.
- `n` — Number of leading rows to discard. Zero preserves the existing query.

**Returns** — A query for the remainder. `take(5).skip(2)` yields at most three rows.
`skip(2).take(5)` can yield five.

[Quick lookup](#quick-lookup)

## Predicates

### `Predicate` struct

A condition for dialect `D`. It holds SQL parts and bound values. Pass it to a filter or
join callback. SQL comparisons with NULL give an unknown result.

`struct Predicate<D: Dialect<V = _>>`

### Predicate operators

Put a [column](#column-struct) on the left of a comparison. The result is a
`Predicate<D>`. Use it in `where`, `or_where`, `join` or `delete_where`.
The same operators work in a [`where` clause](#query).

| Expression | Equivalent method |
| --- | --- |
| `p.id == n`, `p.id != n` | `p.id.eq(n)`, `p.id.ne(n)` |
| `p.id < n`, `p.id <= n` | `p.id.lt(n)`, `p.id.le(n)` |
| `p.id > n`, `p.id >= n` | `p.id.gt(n)`, `p.id.ge(n)` |
| `move a && move b` | `(move a).and(move b)` |
| `move a \|\| move b` | `(move a).or(move b)` |
| `!(move a)` | `(move a).not()` |

Comparison operators borrow both operands. The right operand must support
[`Clone`](../prelude/README.md#clone-interface) and [`operand<D, T>`](#operand).
The operator clones that value for the method. To transfer an owned value
directly, call the method with `move`, as in `p.name.eq(move name)`.

The logical operators consume their predicates. Both sides of `&&` and `||`
run once, from left to right, when you build the query. Boolean expressions
in the same callback still short-circuit. Use [`is_null`](#is_null) and
[`is_not_null`](#is_not_null) to test nullable columns.

**Example — inspect a filter with two bound parameters**

The named infix call below applies [SQLite `like`](../sqlite/README.md#like)
to a text column. The driver binds both the score and the pattern.

```some-lang
import /fmt as fmt;
import /sql;
import /sqlite as db;
import /string as str;

@(table)
struct Player { id: i64; name: str::String; score: Option<i64>; }

fn main() -> void {
    let cmd = players(db::SQLite {})
        .where(|p| p.score >= 70 && p.name `db::like` "S%")
        .select(|p| p.id)
        .compile();
    @(fmt::println) { &cmd.text[..] };
}
```

```output
SELECT t."id" FROM "players" AS t WHERE (t."score" >= ?1) AND (t."name" LIKE ?2)
```

### `eq`

Test equality.

`fn eq<D: Dialect<V = _>, T, A: operand<D, T>>(x: Column<D, T>, y: A) -> Predicate<D> = .eq`

**Method** — `x.eq(y)`.

**Args**
- `x` — Column on the left. Its dialect and scalar type constrain the other operand.
- `y` — Compatible column or host value. Nullable columns accept compatible non-null
  scalars. Use `is_null` to test NULL.

**Returns** — A predicate for `x = y`. A host value becomes a bound parameter. Another
column becomes a field reference.

**Example** — With an integer score, `p.score.eq(70)` binds 70. `p.score.ge(70)` uses the
same parameter but includes higher scores. `p.score.eq(other.score)` compares two columns.

### `ne`

Test inequality.

`fn ne<D: Dialect<V = _>, T, A: operand<D, T>>(x: Column<D, T>, y: A) -> Predicate<D> = .ne`

**Method** — `x.ne(y)`.

**Args** — Same as [`eq`](#eq).

**Returns** — A predicate for `x <> y`.

### `lt`

Test strict less-than order.

`fn lt<D: Dialect<V = _>, T, A: operand<D, T>>(x: Column<D, T>, y: A) -> Predicate<D> = .lt`

**Method** — `x.lt(y)`.

**Args** — Same as [`eq`](#eq).

**Returns** — A predicate for `x < y`.

### `le`

Include the upper endpoint.

`fn le<D: Dialect<V = _>, T, A: operand<D, T>>(x: Column<D, T>, y: A) -> Predicate<D> = .le`

**Method** — `x.le(y)`.

**Args** — Same as [`eq`](#eq).

**Returns** — A predicate for `x <= y`.

### `gt`

Test strict greater-than order.

`fn gt<D: Dialect<V = _>, T, A: operand<D, T>>(x: Column<D, T>, y: A) -> Predicate<D> = .gt`

**Method** — `x.gt(y)`.

**Args** — Same as [`eq`](#eq).

**Returns** — A predicate for `x > y`.

### `ge`

Include the lower endpoint.

`fn ge<D: Dialect<V = _>, T, A: operand<D, T>>(x: Column<D, T>, y: A) -> Predicate<D> = .ge`

**Method** — `x.ge(y)`.

**Args** — Same as [`eq`](#eq).

**Returns** — A predicate for `x >= y`.

### `is_null`

Check for missing data.

`fn is_null<D: Dialect<V = _>, T>(x: Column<D, Option<T>>) -> Predicate<D> = .is_null`

**Method** — `x.is_null()`.

**Args**
- `x` — Column whose decoded type is `Option<T>`.

**Returns** — An `IS NULL` predicate. The test needs no bound parameter.

### `is_not_null`

Require a present value.

`fn is_not_null<D: Dialect<V = _>, T>(x: Column<D, Option<T>>) -> Predicate<D> = .is_not_null`

**Method** — `x.is_not_null()`.

**Args** — Same as [`is_null`](#is_null).

**Returns** — An `IS NOT NULL` predicate. The column retains its declared nullable type.

### `and`

Require both conditions.

`fn and<D: Dialect<V = _>>(a: Predicate<D>, b: Predicate<D>) -> Predicate<D> = .and`

**Method** — `(move a).and(move b)`.

**Args**
- `a` — First predicate to consume.
- `b` — Second predicate in the same dialect. Both operands are built before the call.

**Returns** — A predicate for `(a) AND (b)` preserving the grouping of each operand.

Both operand expressions build SQL. Do not rely on short-circuit evaluation when constructing the predicates.

### `or`

Accept either condition.

`fn or<D: Dialect<V = _>>(a: Predicate<D>, b: Predicate<D>) -> Predicate<D> = .or`

**Method** — `(move a).or(move b)`.

**Args** — Same as [`and`](#and).

**Returns** — A predicate for `(a) OR (b)` preserving the grouping of each operand.

### `not`

Negate a condition.

`fn not<D: Dialect<V = _>>(a: Predicate<D>) -> Predicate<D> = .not`

**Method** — `(move a).not()`.

**Args**
- `a` — Predicate to consume and enclose in parentheses.

**Returns** — A predicate for `NOT (a)`. An unknown SQL result remains unknown.

[Quick lookup](#quick-lookup)

## Aggregation

Aggregation produces a command. It consumes any prior page and discards outer ordering.
Apply filters, joins and pagination before this step.

### `Expr` struct

A SQL expression whose value decodes as `T` in dialect `D`.

`struct Expr<D: Dialect<V = _>, T>`

**Fields**
- `parts: Array<Part<V>>` — Ordered SQL fragments, column references and parameters used to
  render this expression.

### `avg`

Compute the mean of non-null column values.

`interface<D: Dialect<V = _>, T -> R> fn avg(x: Column<D, T>) -> Expr<D, Option<R>> = .avg`

**Method** — `x.avg()`.

**Args**
- `x` — Column supported by the dialect. SQLite accepts `i64`, `f64` and their nullable forms.

**Returns** — An expression for `Option<R>`, with `None` for no non-null inputs. SQLite uses
`f64` for `R`.

### `count_rows`

Build a row-count expression.

`fn count_rows<D: Dialect<V = _>>() -> Expr<D, i64>`

**Returns** — An `Expr<D, i64>` for `COUNT(*)`. Every input row counts, including rows
containing NULL.

### `aggregate`

Reduce the entire selection to one expression.

```text
fn aggregate<D: Dialect<V = _>, S: Projection<D, T = _>, R>(
    q: Query<D, S>,
    @pick: fn(S) -> Expr<D, R>
) -> Command<D, R> = .aggregate
```

**Method** — `(move q).aggregate(pick)`.

**Args**
- `q` — Input query including any page limit.
- `pick` — Callback mapping its column bundle to an aggregate expression with decoded type `R`.

**Returns** — A `Command<D, R>`. Executing it decodes the aggregate without a group key.

### `count`

Count rows in the current selection.

`fn count<D: Dialect<V = _>, S: Projection<D, T = _>>(q: Query<D, S>) -> Command<D, i64> = .count`

**Method** — `(move q).count()`.

**Args**
- `q` — Query to consume after any filtering and paging.

**Returns** — A `Command<D, i64>` for `COUNT(*)`. An empty selection yields a count of zero.

### `Grouped` struct

A query paired with a grouping key of type `K`. Finish with `.aggregate` or `.count` to
obtain a command.

`struct Grouped<D: Dialect<V = _>, S, K>`

### `group_by`

Partition the current selection by one column.

```text
fn group_by<D: Dialect<V = _>, S: Projection<D, T = _>, K>(
    q: Query<D, S>,
    @key: fn(S) -> Column<D, K>
) -> Grouped<D, S, K> = .group_by
```

**Method** — `(move q).group_by(key)`.

**Args**
- `q` — Query to group, including any page.
- `key` — Callback returning one key column of type `K`.

**Returns** — A `Grouped<D, S, K>` ready for reduction. The original shape `S` stays
available to the aggregate callback.

### `grouped_aggregate`

Reduce each group to a key and an aggregate.

```text
fn grouped_aggregate<D: Dialect<V = _>, S, K, R>(
    g: Grouped<D, S, K>,
    @pick: fn(S) -> Expr<D, R>
) -> Command<D, (K, R)> = .aggregate
```

**Method** — `(move g).aggregate(pick)`.

**Args**
- `g` — Grouping returned by `group_by`.
- `pick` — Callback taking the input shape and returning an `Expr<D, R>`.

**Returns** — A command producing `(key, result)` of type `(K, R)` for each group. No input
rows means no groups.

### `grouped_count`

Count rows per key.

`fn grouped_count<D: Dialect<V = _>, S, K>(g: Grouped<D, S, K>) -> Command<D, (K, i64)> = .count`

**Method** — `(move g).count()`.

**Args**
- `g` — Grouping to consume.

**Returns** — A command producing one `(K, i64)` per group. Each pair contains the key
followed by the row count.

[Quick lookup](#quick-lookup)

## Commands and execution

### `Command` struct

A rendered statement for dialect `D` with expected row type `R`. The driver can accept
`void` for a statement without result columns.

`struct Command<D: Dialect<Value = _>, R>`

**Fields**
- `text: Array<u8>` — Owned SQL bytes with placeholders in the dialect's syntax.
- `params: Array<Value>` — Owned parameter values in placeholder order. Index zero
  corresponds to the first parameter.

### `compile`

Render a query without a database connection.

`interface<Q -> D: Dialect<Value = _>, R> fn compile(q: Q) -> Command<D, R> = .compile`

**Method** — `(move q).compile()`.

**Args**
- `q` — A query or an already rendered command to consume.

**Returns** — A command with owned SQL and values in final SQL order. Compiling an existing
command transfers it unchanged.

### `execute`

Run a statement that produces no columns.

`interface<C, Q -> E> fn execute(q: Q, conn: &C) -> Result<i64, E> = q.execute`

**Method** — `(move q).execute(conn)`.

**Args**
- `q` — Driver-supported command to consume.
- `conn` — Live connection matching the command's dialect.

**Returns** — `Ok(n)` with the driver's affected row count. SQLite returns zero when the
statement causes no change.

**Errors** — `Err(e)` for driver failures such as binding errors or unexpected result columns.

### `Rows` struct

A stream over cursor `I` that decodes records of type `T` and reports errors of type `E`. It
holds the cursor's connection borrow until dropped.

`struct Rows<I, T, E>`

**Iteration** — `rows.next()` gives `Some(Ok(value))` per decoded row. A step, decode or
completion error gives `Some(Err(e))` once. Exhaustion or a previous error gives `None`.

### `fetch`

Open a result stream.

```text
fn fetch<Q, C: open_rows<Q, T = _, E = _, I = _: Cursor<T, E>>>(
    q: Q,
    conn: &C
) -> Result<Rows<I, T, E>, E> = .fetch
```

**Method** — `(move q).fetch(conn)`.

**Args**
- `q` — Query or row-producing command to consume.
- `conn` — Borrowed driver connection. Keep it live for the call and for the lifetime of any
  returned cursor.

**Returns** — `Ok(rows)` for incremental reading. Opening the cursor can fail before the
first row. Later failures arrive as iterator items.

**Errors** — `Err(e)` if the driver cannot open the cursor.

**Example** — For three rows, `fetch` lets the caller stop after any row. `fetch_all`
decodes all three. `fetch_optional` decodes only the first, so an error in the second row
can go unnoticed.

**Read rows incrementally** — In a function returning the driver's error
type, propagate each row error separately. End the cursor loan before
closing the connection.

```text
let @rows = players(db::SQLite {}).fetch(&conn)?;
for (item in &mut rows) {
    let player = (move item)?;
    @(fmt::println) { player.name };
}
drop rows;
```

### `fetch_all`

Collect every decoded result.

```text
fn fetch_all<Q, C: open_rows<Q, T = _, E = _, I = _: Cursor<T, E>>>(
    q: Q,
    conn: &C
) -> Result<Array<T>, E> = .fetch_all
```

**Method** — `(move q).fetch_all(conn)`.

**Args** — Same as [`fetch`](#fetch).

**Returns** — `Ok(items)` in cursor order, including an empty array for no rows. The cursor
closes before return.

**Errors** — The first open, step, decode or row completion error discards the partial array.

### `fetch_optional`

Read at most one row.

```text
fn fetch_optional<Q, C: open_rows<Q, T = _, E = _, I = _: Cursor<T, E>>>(
    q: Q,
    conn: &C
) -> Result<Option<T>, E> = .fetch_optional
```

**Method** — `(move q).fetch_optional(conn)`.

**Args** — Same as [`fetch`](#fetch).

**Returns** — `Ok(None)` for no row, or `Ok(Some(value))` for the first row. For a nullable
value, `Some(None)` means a row with NULL. Extra rows are never checked.

**Errors** — The first error opening the cursor or reading the first row.

[Quick lookup](#quick-lookup)

## Cursor implementations

### `Cursor` interface

A bound for a cursor that can `advance`, `read` a `T` and `finish_row` with error type `E`.
Implement `take_null` as well to support nullable reads.

`interface Cursor<T, E> = advance<E> + read<T, E> + finish_row<E>`

### `open_rows`

Implement opening a driver's result cursor.

`interface<C, Q -> T, E, I> fn open_rows(q: Q, conn: &C) -> Result<I, E>`

**Args** — Same as [`fetch`](#fetch).

**Returns** — `Ok(cursor)` before the first row or `Err(e)` on setup failure. The connection
and query determine `T`, `E` and cursor type `I`.

### `advance`

Step to the next result row.

`interface<I, E> fn advance(row: &mut I) -> Result<bool, E>`

**Args**
- `row` — Exclusive access to a driver cursor. Reset its column index for the new row.

**Returns** — `Ok(true)` when a row is available, `Ok(false)` at exhaustion, or `Err(e)` if
the step fails.

### `read`

Decode the next value in the current row.

`interface<I, T, E> fn read(row: &mut I) -> Result<T, E>`

**Args**
- `row` — Cursor positioned by `advance`. Each successful scalar read moves past one column.

**Returns** — `Ok(value)` of type `T` or a driver error. Tuple implementations read two or
three components in order. `Option<T>` checks `take_null` before reading `T`.

### `take_null`

Test the next column and consume it only for SQL NULL.

`interface<I, E> fn take_null(row: &mut I) -> Result<bool, E>`

**Args**
- `row` — Mutable cursor on an available row.

**Returns** — `Ok(true)` when a NULL column was consumed. `Ok(false)` keeps a present column
available for `read`. Invalid positions can give `Err(e)`.

### `finish_row`

Verify that the projection used the entire row.

`interface<I, E> fn finish_row(row: &I) -> Result<void, E>`

**Args**
- `row` — Read-only cursor just after decoding a result.

**Returns** — `Ok(())` for a complete row or `Err(e)` for a mismatch such as an extra result
column.

[Quick lookup](#quick-lookup)

## Columns and projections

### `Column` struct

A typed reference to a field in dialect `D`. `T` is the field's decoded value type. Builder
closures manipulate these descriptors before any row is available.

`struct Column<D, T>`

### `column`

Construct a typed column descriptor.

`fn column<D, T>(name: &[u8]) -> Column<D, T>`

**Args**
- `name` — Borrowed SQL name of an input field. Specify `D` and `T` through type inference
  or explicit parameters.

**Returns** — A column referencing the named field of the input relation. No database lookup
occurs.

### `field`

Extract an untyped field reference.

`fn field<D, T>(c: Column<D, T>) -> Field`

**Args**
- `c` — Column whose SQL location to use.

**Returns** — The underlying `Field` for rendering or driver-specific operations.

### `Projection` interface

A copyable shape that implements `project` for dialect `D` and decoded type `T`. A column, a
generated column bundle, a pair or a triple can supply a projection.

`interface Projection<D, T> = Copy + project<D, T>`

### `project`

Collect fields and rebind the shape to a new source.

`interface<S, D -> T> fn project(s: S, fields: &mut Array<Field>, source: Relation) -> S`

**Args**
- `s` — Current shape of type `S`.
- `fields` — Writable list of fields. Append in the same order as the decoder reads them.
- `source` — Relation that will expose the projected fields.

**Returns** — A shape of the same type whose columns reference the new relation's numbered
fields. Existing entries in `fields` count toward numbering.

### `Relation` enum

Identify the source of a projected field.

**Variants**
- `Input` — The ordinary source with alias `t`.
- `Left` — First join input with alias `l`.
- `Right` — Second join input with alias `r`.

### `alias`

Get the SQL spelling of a relation alias.

`fn alias(source: Relation) -> &[u8]`

**Args**
- `source` — One of the three relations.

**Returns** — The borrowed byte literal `"t"`, `"l"` or `"r"` without punctuation.

### `Field` struct

An SQL reference that carries a relation and either a borrowed column name or a generated
column position.

### `named_field`

Refer to an input column by name.

`fn named_field(name: &[u8]) -> Field`

**Args**
- `name` — Unquoted name bytes to borrow.

**Returns** — An input `Field`. The dialect quotes its name when rendering.

### `projected`

Add one field to a projection.

`fn projected(fields: &mut Array<Field>, source: Relation, f: Field) -> Field`

**Args**
- `fields` — Ordered list to extend.
- `source` — Relation from which later clauses will read the new field.
- `f` — Original reference to append.

**Returns** — A reference to the new slot. The old length is the zero-based position, so the
first slot is `c0`.

### `write_field`

Render a qualified column reference.

`fn write_field<D: identifier>(db: &D, out: &mut Array<u8>, f: Field) -> void`

**Args**
- `db` — Dialect supplying identifier quoting.
- `out` — SQL byte array to extend.
- `f` — Field carrying a relation and label.

**Effect** — Appends the alias, a dot and either a quoted name or a position such as `c0`.

[Quick lookup](#quick-lookup)

## Table mappings

[`@(table)`](#table) implements `table_mapping` and `column_defs`.
The query and write operations use the same names and types. A dialect
can support queries and writes without providing storage types for DDL.

### `table_mapping`

Map a row type and a dialect to one column bundle.

`interface<R, D -> S> fn table_mapping(db: D) -> Table<D, R, S>`

**Args**
- `db` — Dialect value to store with the mapping.

**Returns** — A [`Table`](#table-struct) for row type `R`. The generated
implementation uses the table name from the transformation and the field
names from the row declaration.

### `StorageType` struct

Describe one column's SQL type and whether it permits NULL.

`struct StorageType { name: &[u8]; nullable: bool; }`

**Fields**
- `name` — Trusted SQL type spelling supplied by the dialect. The builder
  inserts these bytes directly into the column definition.
- `nullable` — `true` to allow NULL. For `false` the builder adds `NOT NULL`.

### `storage_type`

Choose the storage type for a field of type `T` in dialect `D`.

`interface<D, T> fn storage_type(db: &D) -> StorageType`

**Args**
- `db` — Borrowed dialect that supplies the SQL type spelling.

**Returns** — A [`StorageType`](#storagetype-struct). The implementation
for `Option<T>` reuses the name for `T` and sets `nullable` to `true`.
See the [SQLite mapping](../sqlite/README.md#table).

### `ColumnDef` struct

Pair a mapped field with its storage type for table creation.

`struct ColumnDef { field: Field; storage: StorageType; }`

**Fields**
- `field` — A field with the column's SQL name.
- `storage` — SQL type spelling and nullability.

### `column_defs`

Collect the column definitions of a mapped row.

`interface<S, D> fn column_defs(shape: S, db: &D) -> Array<ColumnDef>`

**Args**
- `shape` — The table's column bundle.
- `db` — Borrowed dialect to use for every field.

**Returns** — One [`ColumnDef`](#columndef-struct) per field in declaration order.
The generated implementation calls [`column_def`](#column_def) for each column.

### `column_def`

Resolve a typed column to its name and storage type.

`fn column_def<D: storage_type<T>, T>(db: &D, col: Column<D, T>) -> ColumnDef`

**Args**
- `db` — Dialect that maps `T` to a storage type.
- `col` — Named column in the table.

**Returns** — A [`ColumnDef`](#columndef-struct) for `col`.

### `bind_insert`

Append the selected fields and their bound values in the same order.

```text
interface<P, D: Dialect<V = _>, A> fn bind_insert(
    columns: P, values: A, fields: &mut Array<Field>, params: &mut Array<V>
) -> void
```

**Args**
- `columns` — Selected column or tuple of columns.
- `values` — Values to consume in the same shape as `columns`.
- `fields` — Destination for the selected field names.
- `params` — Destination for the dialect's owned parameter values.

**Effect** — Each scalar binding appends one field and one parameter.
Pairs and triples visit their members from left to right. The scalar
implementations use [`parameter`](#parameter) to check the value type.
A nullable column accepts a value of its underlying type. SQLite also
accepts `Option` values for nullable columns.

### `write_label`

Render a column label without a relation alias.

`fn write_label<D: identifier>(db: &D, out: &mut Array<u8>, f: Field) -> void`

**Args**
- `db` — Dialect supplying identifier quoting.
- `out` — SQL byte array to extend.
- `f` — Field whose label to render.

**Effect** — Appends a quoted name or a projected label such as `c0`.
Use [`write_field`](#write_field) when a predicate needs the relation alias.

[Quick lookup](#quick-lookup)

## Build SQL fragments

### `Part` enum

One element of SQL before final rendering. `V` is the dialect's parameter representation.

`enum Part<V>`

**Variants**
- `Text(&[u8])` — Trusted literal SQL, copied verbatim.
- `Name(&[u8])` — Identifier to quote with the dialect.
- `Ref(Field)` — Qualified field to render.
- `Alias(usize)` — Zero-based index rendered as `AS cN`.
- `Bind(V)` — Parameter value to store separately and replace with a placeholder.
- `Order(Field, bool)` — Sort field and a descending flag.
- `Page(Option<usize>, usize)` — Optional row limit followed by the offset.

### `predicate`

Construct a condition from driver-supplied parts.

`fn predicate<D: Dialect<V = _>>(parts: Array<Part<V>>) -> Predicate<D>`

**Args**
- `parts` — Owned parts in SQL order. Use `Bind` for user values and reserve `Text` for
  trusted syntax.

**Returns** — A predicate owning the parts. This operation performs no SQL parsing.

### `parts`

Take a predicate apart.

`fn parts<D: Dialect<V = _>>(p: Predicate<D>) -> Array<Part<V>>`

**Args**
- `p` — Condition to consume.

**Returns** — The original ordered array of SQL parts, including its bound values.

### `extend_sql`

Move a sequence of SQL parts into another.

`fn extend_sql<V>(out: &mut Array<Part<V>>, items: Array<Part<V>>) -> void`

**Args**
- `out` — Destination array to extend.
- `items` — Owned parts to transfer, in order.

**Effect** — Appends each part and consumes the input array. Placeholder numbering happens
later.

### `parameter`

Convert a host value for a backend.

`interface<A, D: Dialect<V = _> -> T> fn parameter(a: A) -> V`

**Args**
- `a` — Input value of type `A` supported by dialect `D` for scalar `T`.

**Returns** — One parameter of the dialect's type `V`. The backend chooses the
representation and owns any required data.

SQLite copies borrowed text and blob data into the query. Capture a borrow of
a local string with `.where(|p| with (name = &label) p.name == name)`.

### `operand`

Build the right side of a comparison.

`interface<A, D: Dialect<V = _>, T> fn operand(a: A) -> Part<V>`

**Args**
- `a` — A compatible column or parameter value for dialect `D` and type `T`.

**Returns** — `Part::Ref` for a column or `Part::Bind` for a host value. Compatible nullable
columns can participate on either side.

### `compare`

Build a binary comparison with a driver-defined operator.

```text
fn compare<D: Dialect<V = _>, T, A: operand<D, T>>(
    x: Column<D, T>,
    op: &[u8],
    y: A
) -> Predicate<D>
```

**Args**
- `x` — Column on the left.
- `op` — Trusted operator bytes including any required spaces. These enter SQL verbatim.
- `y` — Compatible right operand, converted with `operand`.

**Returns** — A predicate consisting of the left reference, operator and right part. Use
`eq` and its relatives for standard comparisons.

[Quick lookup](#quick-lookup)

## Dialect implementations

### `Dialect` interface

A copyable backend descriptor with operations for placeholders, identifiers, ordering and
pagination. `V` is the parameter value type. A dialect can render SQL without a connection.

`interface Dialect<V> = Copy + placeholder<V> + identifier + ordering + pagination`

See the [test dialect](../../tests/fixtures/sql/preview.lang) for rendering
without execution. The [portability example](../../tests/fixtures/sql/portable.lang)
runs the same builder with two dialects.

### `placeholder`

Render the next parameter marker.

`interface<D -> V> fn placeholder(db: &D, out: &mut Array<u8>, position: usize) -> void`

**Args**
- `db` — Backend defining the marker and associated parameter type.
- `out` — Destination SQL bytes.
- `position` — One-based parameter number in final SQL order.

**Effect** — Appends the backend's marker. SQLite renders the first as `?1`, which maps to
bind index zero.

### `identifier`

Quote a single identifier.

`interface<D> fn identifier(db: &D, out: &mut Array<u8>, name: &[u8]) -> void`

**Args**
- `db` — Dialect defining identifier syntax.
- `out` — Destination SQL bytes.
- `name` — Raw identifier bytes without surrounding quotes.

**Effect** — Appends the quoted name with internal delimiters escaped according to the dialect.

### `pagination`

Render the final paging clause.

`interface<D> fn pagination(db: &D, out: &mut Array<u8>, limit: Option<usize>, offset: usize) -> void`

**Args**
- `db` — Dialect defining limit and offset syntax.
- `out` — SQL bytes to extend.
- `limit` — `Some(n)` for at most `n` rows or `None` for no limit.
- `offset` — Rows to discard before taking the page.

**Effect** — Appends the required clauses. SQLite uses `LIMIT -1` for a positive offset
without an explicit limit.

### `ordering`

Render one sort key.

`interface<D> fn ordering(db: &D, out: &mut Array<u8>, key: Field, desc: bool) -> void`

**Args**
- `db` — Dialect defining ordering syntax.
- `out` — SQL bytes to extend.
- `key` — Qualified field to sort by.
- `desc` — `true` for descending, `false` for ascending.

**Effect** — Appends a field with the direction and dialect-specific null placement. The
query supplies `ORDER BY` and commas.

### `standard_order`

Implement the default ordering rule.

`fn standard_order<D: identifier>(db: &D, out: &mut Array<u8>, key: Field, desc: bool) -> void`

**Args** — Same as [`ordering`](#ordering).

**Effect** — Writes the field followed by `DESC NULLS LAST` or `ASC NULLS LAST`.

### `append_sql`

Append verbatim SQL.

`fn append_sql(out: &mut Array<u8>, bytes: &[u8]) -> void`

**Args**
- `out` — Destination array.
- `bytes` — Trusted syntax bytes.

**Effect** — Copies each byte in order without quoting, spacing or parameter binding.

### `decimal`

Write a nonnegative SQL number.

`fn decimal(out: &mut Array<u8>, value: usize) -> void`

**Args**
- `out` — Destination array.
- `value` — Value such as a limit or placeholder position.

**Effect** — Appends base-ten digits with no padding.

### `quoted`

Surround an identifier with a delimiter and escape embedded delimiters.

`fn quoted(out: &mut Array<u8>, name: &[u8], delimiter: u8) -> void`

**Args**
- `out` — Destination array.
- `name` — Bytes to enclose.
- `delimiter` — Single byte to use on both sides, such as 34 for a double quote.

**Effect** — Writes the opening delimiter, duplicates each matching byte inside `name`, then
writes the closing delimiter.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [SQLite](../sqlite/README.md)
