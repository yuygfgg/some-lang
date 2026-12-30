# some-lang examples

[Build the compiler](../README.md#run-your-first-program) first.
Run the commands below from the repository root.

## Desktop applications

Each application has its own project manifest. Install the
[Qt backend dependencies](../packages/view/qt/README.md#dependencies)
before building a window. The [view library](../packages/view/README.md)
also provides a [scripted example](../packages/view/README.md#example--count-activations)
that runs without Qt.

| Project | What to try |
| --- | --- |
| [Control gallery](gui/README.md#explore-the-control-gallery) | Filter destinations, edit a date, sort records, mix colors or try masked input. |
| [Icon gallery](gui/README.md#try-the-icon-gallery) | Try 35 vector symbols and compare custom SVG artwork in both themes. |
| [Swatches, Counter, Scoreboard and Reading Room](gui/README.md) | Reorder colors, share a score between windows or adjust reading preferences with form controls. |
| [Fieldnotes and Frost](gui_carousel/README.md) | Swipe between landscape prints or compare custom filters and masks. |
| [Station archive](gui_lists/README.md) | Jump to a row in a table of 100,000 readings. |
| [Margins](gui_editor/README.md) | Open, edit, find and save UTF-8 text. Test a continuous document with 10,000 paragraphs. |
| [Local video player](gui_player/README.md) | Choose a local video and optional subtitles in the system file chooser. This project also needs Qt Multimedia. |

## Choose an example

Each entry name comes from [some.toml](some.toml).
Use the name with `--entry` to select a program.

| Entry | What to look for | Expected result |
| --- | --- | --- |
| [`println`](println.lang) | Implement `fmt::format` for a point and print it with `@(fmt::println)` | `count=3, point=(10, 20)` followed by `ready` |
| [`rule90`](rule90.lang) | Expand a seed at compile time and print one row while a generator computes the next | A 16-row triangle of `#` characters |
| [`ordering`](ordering.lang) | [Prove the ordering laws](ordering.lean) for a byte comparator and check a sort of two bytes | Exits successfully without output |
| [`earliest`](earliest.lang) | Use [`given`](#check-a-conditional-proof) to prove that `min_by` selects the earlier departure | Exits successfully without output |
| [`shards`](shards.lang) | Check two program assertions and [prove the batch size](shards.lean) for every worker index | One job range per online CPU |
| [`destructors`](destructors/main.lang) | Compare explicit `drop` with scope exit for an imported [guard](destructors/guard.lang) | `1 2` |
| [`linked-list`](linked_list/README.md) | Insert and remove a node with a cursor, then follow the links in both directions | `1 2 3 4` and `1 3 4`, each in both orders |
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

## Check the ordering example

Run `target/release/some-lang proof list --manifest-path examples/some.toml --entry ordering`
to see which properties the compiler checks. Run
`target/release/some-lang run --manifest-path examples/some.toml --entry ordering`
to check the proofs and execute the example. The program prints nothing.

[`ordering.lang`](ordering.lang) imports [`/algorithm/laws`](../std/algorithm/README.md#comparison-laws).
The [Lean companion](ordering.lean) proves that `asc` implements `<`
for every pair of bytes. Then `some_auto` reuses that theorem to prove
`StrictWeakOrder`. The separate proof for `check_pair` fixes the comparator
to `asc` and the slice to `[9, 2]`. It checks that the function reaches
`#ordered` and that the sort and the check finish with `true`.

## Check a conditional proof

Run the following commands from the repository root.

```sh
target/release/some-lang proof list --manifest-path examples/some.toml --entry earliest
target/release/some-lang run --manifest-path examples/some.toml --entry earliest
```

[`earliest.lang`](earliest.lang) calls [`min_by`](../std/algorithm/README.md#min_by)
on two departure hours, 14 and 9. The program exits without output.
The two proof blocks ask different questions about `#earliest`.

- `prove check_next` uses `given ByTime(less);` to check that the function
  reaches the assertion and selects 9 for every admissible comparator.
  [`Plain`](Proof/Compare.lean) requires an empty capture and a program
  without resources or custom destructors. `Refines` requires the same
  result and effects whenever the reference call to `earlier` returns.
- `prove { holds check_next#earliest; }` checks the call from `main`.
  It has no `given` premise. Replacing `earlier` in that call with
  `|a: &u8, b: &u8| *a > *b` makes this proof fail. The conditional
  theorem still applies to comparators that satisfy `ByTime`.

The [Lean proof](earliest.lean) also constructs a callback that satisfies
both premises. See [proof scopes and laws](../skills/some-lang/references/15-proofs.md#conditional-proofs-and-generic-functions).
