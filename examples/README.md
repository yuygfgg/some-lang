# some-lang examples

[Build the compiler](../README.md#run-your-first-program) first.
Run the commands below from the repository root.

## Choose an example

Each entry name comes from [some.toml](some.toml).
Use the name with `--entry` to select a program.

| Entry | What to look for | Expected result |
| --- | --- | --- |
| [`println`](println.lang) | Implement `fmt::format` for a point and print it with `@(fmt::println)` | `count=3, point=(10, 20)` followed by `ready` |
| [`rule90`](rule90.lang) | Expand a seed at compile time and print one row while a generator computes the next | A 16-row triangle of `#` characters |
| [`shards`](shards.lang) | Check two program assertions and [prove the batch size](shards.lean) for every worker index | One job range per online CPU |
| [`destructors`](destructors/main.lang) | Compare explicit `drop` with scope exit for an imported [guard](destructors/guard.lang) | `1 2` |
| [`crc`](metaprogramming/main.lang) | Generate a [CRC-32 lookup table](metaprogramming/crc.lang) at compile time | `CRC32 OK` |
| [`row_pipeline`](row_pipeline.lang) | Partition matrix rows and update two groups in place | [Full output](row_pipeline.stdout) with checksum 798 |
| [`sql-report`](sql_report.lang) | Join a page of players to their teams with [`/sql`](../std/sql/README.md) | `Kim - West` followed by `Alex - East` |
| [`sqlite-demo`](sqlite_notes.lang) | Reuse a prepared statement with [`/sqlite`](../std/sqlite/README.md) | Two notes in insertion order |
| [`tcp-notes`](tcp_notes.lang) | Send a note over [TCP](../std/net/README.md) and save it in SQLite | `note 1: hello over TCP` |
| [`https-digest`](https_digest.lang) | Send two POST requests over one TLS connection and check the binary response bodies | `Verified two SHA-256 responses on one HTTPS connection.` |
| [`http-notes`](web_notes/README.md) | Serve JSON notes with generated routes, [typed SQL](web_notes/README.md#storage) and one task per connection | A loopback HTTP server on port 8080 |
| [`https-notes`](web_notes/README.md) | Serve the same application through TLS | A loopback HTTPS server on port 8443 |

The SQLite examples require CMake 3.20 or later and a C/C++ toolchain.
`sqlite-demo` and `tcp-notes` use in-memory databases.
`tcp-notes` opens a temporary listener on `127.0.0.1`.
The two [notes servers](web_notes/README.md) keep running until you stop them.
They store notes in `web-notes.sqlite3` in the working directory.

For `https-digest` and `https-notes`, [set up Botan](../docs/cli.md#botan-for-crypto-and-tls).
Run both examples from the repository root to load the [test credentials](../tests/fixtures/tls).
Anyone can read the test private key. Never deploy that key or add the test CA to a
system trust store.

The `https-digest` client trusts only the test CA and verifies the name `localhost`.
Both endpoints negotiate `http/1.1` with ALPN. One absolute deadline
limits socket waits across the handshake and both requests. The example
uses one connection, so it sets the session cache size to zero.
The server listens on a temporary loopback port.

```sh
target/release/some-lang run --manifest-path examples/some.toml --entry https-digest
```

## Run an entry

```sh
target/release/some-lang run --manifest-path examples/some.toml --entry rule90
```

Omit `--entry` to run the default [matrix pipeline](row_pipeline.md).
To run a single file directly, use `target/release/some-lang run examples/sqlite_notes.lang`.

## Inspect generated code

```sh
target/release/some-lang dump expanded --manifest-path examples/some.toml --entry crc
```

Look for the 256 entries in `table`. The compiler replaces
`@(crc::table) {}` with an array expression before it checks `crc32`.

## Run a native executable

With the [native backend](../README.md#build-a-native-executable), the
compiler writes the executable to `examples/build/<entry>`.

```sh
target/release/some-lang build --manifest-path examples/some.toml --entry tcp-notes
examples/build/tcp-notes
```
