# Serve JSON notes over HTTP and HTTPS

The two servers share one [notes application](app.lang). It generates routes
at compile time, handles each connection in a separate task and stores notes
in SQLite. Both servers listen on the IPv4 loopback address. Use test data.
The application has no authentication.

## Run the server

[Build the native compiler](../../README.md#build-a-native-executable).
Run the following commands from the repository root. Use a second terminal
for client requests. Press Ctrl+C to stop the server.

### HTTP

```sh
target/release/some-lang build --manifest-path examples/some.toml --entry http-notes -O2
SOME_WORKERS=1 examples/build/http-notes
```

The server listens on `127.0.0.1:8080`. One worker can handle other clients
while a connection waits for data. Omit `SOME_WORKERS` to use the runtime default.

### HTTPS

[Set up Botan](../../docs/cli.md#botan-for-crypto-and-tls). The HTTPS entry
loads [public test credentials](../../tests/fixtures/tls/README.md) from
`tests/fixtures/tls`. Never deploy this key or install the test root in the
system trust store.

```sh
target/release/some-lang build --manifest-path examples/some.toml --entry https-notes -O2
examples/build/https-notes
```

Use the certificate name `localhost` and supply the test root to curl.
The expected response body is `ok`.

```sh
curl --ipv4 --http1.1 --cacert tests/fixtures/tls/ca.pem https://localhost:8443/health
```

## Try the HTTP server

A title must contain 1 to 256 UTF-8 bytes. With a new database, the first
request returns HTTP 201 and `{"id":1,"title":"hello"}`. If the database
already contains notes, use the returned ID in the following requests.

```sh
curl -i -H 'Content-Type: application/json' -d '{"title":"hello"}' http://127.0.0.1:8080/notes
curl -i http://127.0.0.1:8080/notes/1
curl -i http://127.0.0.1:8080/notes
curl -i -X DELETE http://127.0.0.1:8080/notes/1
```

The list contains up to 100 notes in descending ID order. Deletion returns
204. Reading or deleting a missing note returns 404.

## Storage

Both entries use `web-notes.sqlite3` in the working directory. The
[`Note` declaration](app.lang) defines the [table mapping](../../std/sql/README.md#table-commands)
and the [JSON encoder](../../std/json/README.md#derive_encode). SQLite assigns
the integer primary key. Startup creates the table if needed and preserves
existing rows. Changes to the struct require a separate schema migration.

## Explore the code

- [app.lang](app.lang) uses query clauses for lookup and method chains for
  ordering, limiting, inserting and deleting notes.
- [routes.lang](routes.lang) translates method and path annotations into
  a dispatcher. [reply.lang](reply.lang) handles JSON and HTTP responses.
- [server.lang](server.lang) manages connection lifetimes and keep-alive.
  [plain.lang](plain.lang) and [secure.lang](secure.lang) supply TCP and TLS.

Run the route, storage and loopback tests after setting up Botan.

```sh
cargo test --locked --release --test web_routes --test web_notes
```
