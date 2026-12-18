# Serve JSON notes over HTTP and HTTPS

This example generates a request dispatcher from annotated functions. Each accepted
connection runs in its own task. Both servers use the same [application](app.lang) and
[SQLite schema](schema.lang).

The [router](web.lang) and [server](server.lang) can serve other applications.
They import no database code. Use `import ./web as web;` and `import /http as http;`
in the application module. The generated dispatcher uses both names.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Run the server](#run-the-server) | [HTTP](#start-http) · [HTTPS](#start-https) · [Client requests](#create-and-read-a-note) |
| [Request dispatch](#request-dispatch) | [`routes`](#routes) · [`Routes`](#routes-struct) · [`handle`](#handle) · [`dispatch`](#dispatch) · [Route parameters](#route-parameters) |
| [Responses](#responses) | [`Reply`](#reply-struct) · [`text`](#text) · [`json`](#json) · [`empty`](#empty) · [`respond`](#respond) · [`error_reply`](#error_reply) |
| [Generated calls](#generated-calls) | [`path`](#path) · [`exact`](#exact) · [`suffix`](#suffix) · [`method`](#method) · [`method_not_allowed`](#method_not_allowed) · [`decode`](#decode) |
| [Storage](#storage) | [`ddl`](#ddl) · [`initialize`](#initialize) · [Database errors](#database-errors) |
| [Connection lifetime](#connection-lifetime) | [`Options`](#options-struct) · [`run`](#run) · [`fail`](#fail) · [`listen`](#listen) · [`serve`](#serve) · [`session`](#session) · [Limits](#limits) |
| [Transports](#transports) | [`connection`](#connection) · [`recv`](#recv) · [`send`](#send) · [`Plain`](#plain-struct) · [`plain::run`](#plainrun) · [`test_config`](#test_config) · [`secure::run`](#securerun) |
| [Tests](#tests) | [Route checks](../../tests/web_routes.rs) · [Loopback clients](../../tests/fixtures/web_notes.lang) |

[All examples](../README.md) · [Task scopes](../../std/task/README.md#scope) · [HTTP messages](../../std/http/README.md) · [Source transformations](../../std/meta/README.md)

## Run the server

[Build the native compiler](../../README.md#build-a-native-executable). Run the commands from the
repository root. Each server runs until you stop it with Ctrl+C. Use a second terminal for
the client. The servers listen only on the IPv4 loopback address. The application has no
authentication. Use test data.

### Start HTTP

Build the plain TCP entry. This entry does not require Botan.

```sh
target/release/some-lang build --manifest-path examples/some.toml --entry http-notes -O2
SOME_WORKERS=1 examples/build/http-notes
```

The server listens on `127.0.0.1:8080`. One worker can serve another connection while
a task waits for socket readiness. Omit `SOME_WORKERS` to use the runtime default.

### Start HTTPS

[Set up Botan](../../docs/cli.md#botan-for-crypto-and-tls) before building this entry.
The server loads [public test credentials](../../tests/fixtures/tls/README.md) from
`tests/fixtures/tls` relative to the working directory. Never deploy this key or add
the test root to the system trust store.

```sh
target/release/some-lang build --manifest-path examples/some.toml --entry https-notes -O2
examples/build/https-notes
```

Use the certificate name `localhost`. Give this request the test root with `--cacert`.

```sh
curl --ipv4 --http1.1 --cacert tests/fixtures/tls/ca.pem https://localhost:8443/health
```

The expected body is `ok`. The TLS configuration advertises `http/1.1` through ALPN
and disables session caching.

### Create and read a note

With the HTTP server running, send a JSON object. The title must contain 1 through 256
UTF-8 bytes. A new database gives the first note ID 1. Use the ID in the response for
later requests.

```sh
curl -i -H 'Content-Type: application/json' -d '{"title":"hello"}' http://127.0.0.1:8080/notes
curl -i http://127.0.0.1:8080/notes/1
curl -i http://127.0.0.1:8080/notes
curl -i -X DELETE http://127.0.0.1:8080/notes/1
```

| Request | Success | Response |
| --- | --- | --- |
| `GET /health` | 200 | Plain text `ok` |
| `POST /notes` | 201 | The stored note, for example `{"id":1,"title":"hello"}` |
| `GET /notes/<id>` | 200 | The matching note |
| `GET /notes` | 200 | An array of up to 100 notes, highest ID first |
| `DELETE /notes/<id>` | 204 | Empty body |

A missing note returns 404. A title outside the byte limit returns 422. Use `HEAD`
on any GET route to retrieve its headers without the response body.

[Quick lookup](#quick-lookup)

## Request dispatch

### `routes`

Generate a dispatcher for a group of annotated handlers at compile time.

`fn routes(f: &m::Fragment) -> Result<m::Expansion, m::Error>`

**Args**
- `f` — The source inside `@(web::routes) { ... }`. Give each function one method and
  path, for example `@(get("/notes/<id>"))`. Supported methods are `get`, `post`, `put`
  and `delete`.

**Returns** — An expansion with the original functions, an exported [`Routes`](#routes-struct)
type, its [`handle`](#handle) implementation and an exported [`dispatch`](#dispatch)
function. Use one route block per module. Reserve the names `Routes` and `dispatch`
for the expansion. The compiler checks the generated calls against each handler
signature. Nested transformations such as [checked SQLite statements](../../std/sqlite/checked.md)
still run.

**Errors** — The transformation reports a duplicate method and path, an invalid path,
an unsupported method, a generic handler, or an unbound parameter at its declaration.
Changing the name of a path parameter does not create a different pattern.
The generated identifiers use [`fresh`](../../std/meta/README.md#fresh) so a handler
can use names such as `request` or `path`.

**Example — call a generated route without opening a socket**

Save this program as `examples/web_notes/lookup.lang`. Run
`target/release/some-lang run examples/web_notes/lookup.lang`.

```some-lang
import ./web as web;
import /http as http;
import /unwrap;

@(web::routes) {
    @(get("/items/<number>"))
    fn lookup(number: i64) -> web::Reply {
        web::json(200, number)
    }
}

fn main() -> void {
    let wire = "GET /items/42?short=1 HTTP/1.1\r\nHost: localhost\r\n\r\n";
    let req = http::parse_request(wire).unwrap();
    let result = dispatch(&req);
    print(&result.body[..]);
    print("\n");
}
```

```output
42
```

### `Routes` struct

Identify one module's generated handlers when starting a server.

`struct Routes {}`

**Fields** — None. The generated code contains the path and method tests. Creating a
`Routes` value requires no registration step.

**Example — serve the lookup route over HTTP**

Add `import ./plain as plain;` to the program above. Replace `main` with this function.

```text
fn main() -> void {
    let routes = Routes {};
    plain::run(&routes, 8080);
}
```

Build the file from the repository root. Run the server until you stop it with Ctrl+C.

```sh
mkdir -p examples/build
target/release/some-lang build examples/web_notes/lookup.lang -O2 -o examples/build/lookup
examples/build/lookup
```

In another terminal, run `curl http://127.0.0.1:8080/items/42`. The body is `42`.
This application needs neither SQLite nor a TLS configuration.

### `handle`

Select a response for one request in the current connection task.

`interface<A> fn handle(app: &A, req: &http::Request) -> Reply`

**Args**
- `app` — A shared application value. The generated [`Routes`](#routes-struct) type
  implements this interface. A custom application can also implement it directly.
  To share the application between connection tasks, its type must satisfy `Sync`.
- `req` — The complete request borrowed for the duration of this call.

**Returns** — An owned response. The implementation for `Routes` calls
[`dispatch`](#dispatch) in the module that declares the routes.

### Route parameters

Use a quoted ASCII path that starts with `/`. Use a final `/<name>` segment to
capture one nonnegative decimal integer. The handler must take an `i64` parameter
with the same name. The path matcher uses the bytes before `?`. It leaves percent
escapes intact. A sign, an empty segment, a trailing slash or an integer overflow
prevents a numeric match.

Use a parameter named `json` for a request body. The parameter type must implement
[`decode`](../../std/json/README.md#decode). The dispatcher accepts one
`Content-Type: application/json` field. It ignores media type parameters and compares
the type without regard to ASCII case. For an example with an owned string, see
`NewNote` and `create` in [app.lang](app.lang).

### `dispatch`

Select a handler and translate its return value into an HTTP reply.

`fn dispatch(req: &http::Request) -> web::Reply`

**Args**
- `req` — Shared borrow of a parsed request. The dispatcher checks exact paths before
  numeric patterns. It selects a method only within the matching path.

**Returns** — An owned [`Reply`](#reply-struct). The dispatcher calls a GET handler for
HEAD. The connection code computes the length and omits the body when it encodes HEAD.

**Errors** — A missing path gives 404. An unsupported method on a known path gives 405
with an `Allow` header. A missing, repeated or unsupported JSON media type gives 415.
A malformed body or a value that fails to decode gives 400. These errors bypass the handler.

[Quick lookup](#quick-lookup)

## Responses

### `Reply` struct

An owned HTTP response before wire encoding.

`struct Reply { status: u16; headers: Array<http::Header>; body: Array<u8>; }`

**Fields**
- `status` — Final HTTP status, for example 200 or 404.
- `headers` — Application headers. Leave the connection policy and message framing to
  the server and the [HTTP encoder](../../std/http/README.md#encode_response).
- `body` — Response bytes. Use an empty array when the status forbids a body.

### `text`

Create a plain text response.

`fn text(message: &[u8]) -> Reply`

**Args**
- `message` — UTF-8 bytes to copy into the reply.

**Returns** — A 200 reply with media type `text/plain` and charset `utf-8`.

### `json`

Encode a value as JSON.

`fn json<T: codec::encode>(status: u16, value: T) -> Reply`

**Args**
- `status` — HTTP status that permits a body.
- `value` — Owned value that implements the JSON encoder interface.

**Returns** — A reply with the supplied status and media type `application/json`.

**Errors** — Encoding failure produces an empty 500 reply.

### `empty`

Create a response without an application body.

`fn empty(status: u16) -> Reply`

**Args**
- `status` — Final HTTP status, for example 204 or 404.

**Returns** — A reply with empty headers and an empty body.

### `respond`

Convert a handler result into the reply that the dispatcher returns.

`interface<T> fn respond(v: T) -> Reply`

**Args**
- `v` — Owned return value of the selected handler. The example supplies implementations
  for `Reply` and `Result<Reply, E>` where `E` implements [`error_reply`](#error_reply).

**Returns** — The original reply for a plain value or `Ok`. For `Err`, the dispatcher
returns the reply from `error_reply`.

### `error_reply`

Map an application error to a reply.

`interface<E> fn error_reply(error: E) -> Reply`

**Args**
- `error` — The error moved out of a handler's `Result<Reply, E>`.

**Returns** — The reply to send for that error. Keep application details such as SQL
diagnostics out of the response body.

**Example — validate a JSON argument after matching a numeric path**

Save this program next to `web.lang`. The handler only accepts a positive divisor.
The first call returns the quotient. The second call reaches the error mapper.

```some-lang
import ./web as web;
import /http as http;
import /unwrap;

enum InputError { InvalidDivisor }

impl web::error_reply(error: InputError) { web::empty(422) }

@(web::routes) {
    @(post("/divide/<number>"))
    fn divide(number: i64, json: i64) -> Result<web::Reply, InputError> {
        if (json <= 0) { return Result::Err(InputError::InvalidDivisor); }
        Result::Ok(web::json(200, number / json))
    }
}

fn request(body: &[u8]) -> web::Reply {
    let fields = [http::header("Content-Type", "application/json")];
    let wire = http::encode_request("POST", "/divide/84", "localhost", &fields[..], body).unwrap();
    let message = http::parse_request(&wire[..]).unwrap();
    dispatch(&message)
}

fn main() -> void {
    let ok = request("2");
    print(&ok.body[..]);
    print("\n");
    let invalid = request("0");
    print_i64(invalid.status as i64);
    print("\n");
}
```

```output
42
422
```

[Quick lookup](#quick-lookup)

## Generated calls

The dispatcher calls these functions in [reply.lang](reply.lang). Application handlers
can normally leave these steps to [`routes`](#routes).

### `path`

Borrow the path part of a request target.

`fn path(req: &http::Request) -> &[u8]`

**Args**
- `req` — Parsed request with an origin-form target such as `/notes/7?short=1`.

**Returns** — Bytes up to the first `?`, or the entire target if no query is present.
The slice borrows the request. Percent escapes and repeated slashes stay intact.

### `exact`

Compare a path with a literal route.

`fn exact(path: &[u8], pattern: &[u8]) -> bool`

**Args**
- `path` — Target bytes from [`path`](#path).
- `pattern` — Literal path from a route annotation.

**Returns** — `true` if both byte sequences match, including case and any trailing slash.

### `suffix`

Parse the integer at the end of a parameterized route.

`fn suffix(path: &[u8], prefix: &[u8]) -> Option<i64>`

**Args**
- `path` — Target bytes from [`path`](#path).
- `prefix` — The literal bytes before the capture, including the last slash.

**Returns** — `Some(n)` for a matching prefix followed by one or more decimal digits
that fit in an `i64`. All other inputs give `None`.

### `method`

Check the request method against one handler.

`fn method(req: &http::Request, verb: &[u8]) -> bool`

**Args**
- `req` — Parsed request.
- `verb` — Uppercase method from the annotation.

**Returns** — `true` for an exact method match or for HEAD with a GET handler.

### `method_not_allowed`

Report the methods available for a matching path.

`fn method_not_allowed(allowed: &[u8]) -> Reply`

**Args**
- `allowed` — Comma-separated method names in declaration order. The dispatcher
  inserts HEAD immediately after GET.

**Returns** — An empty 405 reply with an `Allow` header.

### `decode`

Read a typed JSON parameter from a parsed request.

`fn decode<T: codec::decode>(req: &http::Request) -> Result<T, Reply>`

**Args**
- `req` — Request that supplies the media type and complete body.

**Returns** — `Ok(value)` after the JSON codec decodes the body as the handler's type.

**Errors** — `Err` carries an empty 415 reply if the request lacks exactly one supported
media type field. Invalid JSON or a type mismatch gives an empty 400 reply.

[Quick lookup](#quick-lookup)

## Storage

### `ddl`

Supply the schema for the query checker and the running service.

`fn ddl() -> &[u8]`

**Returns** — The SQL statement that creates `notes` with an integer primary key
and a required text title. Edit [schema.lang](schema.lang) to change the definition.
The statement leaves an existing table unchanged.

### `initialize`

Create the notes table if it does not exist.

`fn initialize() -> bool`

**Returns** — `true` if SQLite opened `web-notes.sqlite3` and applied the schema.
Both entries call this function once before listening. Servers started in the same
working directory share the file. Restarting either server preserves the notes.

**Errors** — A file or schema error returns `false`. The entry reports the startup failure
on standard error.

### Database errors

Each database handler opens its own connection. The handler binds values as SQL
parameters and closes the connection on return. No task shares a live SQLite handle.
The database calls run synchronously and can occupy a worker. SQLite busy and locked
errors map to 503. Other database errors map to 500. The application does not retry
a write automatically.

[Quick lookup](#quick-lookup)

## Connection lifetime

### `Options` struct

Configure how many connections the listener accepts and how long a socket can wait.

`struct Options { limit: Option<usize>; timeout_ms: u32; }`

**Fields**
- `limit` — Total number of accepted connections in a finite run. `Some(0)` accepts
  none. Both server entries use `None` to continue accepting connections.
- `timeout_ms` — Relative time in milliseconds for each operation in [Limits](#limits).
  Both server entries use 5000. Zero starts with an expired deadline.

### `run`

Start a long-running loopback server for a configured transport and application.

`fn run<A: Sync + web::handle, C: Sync + connection<A>>(config: &C, app: &A, scheme: &[u8], port: u16) -> void`

**Args**
- `config` — Shared settings for the transport that implements [`connection`](#connection).
- `app` — Application shared by the connection tasks. Complete startup work such as
  [database initialization](#initialize) before calling this function.
- `scheme` — Name to print in the startup message. The entries pass `http` or `https`.
  The type of `config` selects the transport.
- `port` — Listening port to bind and print. The entries use 8080 and 8443.

**Effect** — Opens the listener and calls [`serve`](#serve) with no accept limit.

**Failure** — Calls [`fail`](#fail) on a listen or accept error.

### `fail`

Report a fatal server error.

`fn fail(message: &[u8]) -> never`

**Args**
- `message` — Diagnostic bytes, including any final newline.

**Effect** — Attempts to write the message to standard error and aborts the process.
The function also aborts if the write fails.

### `listen`

Open a TCP listener on `127.0.0.1`.

`fn listen(port: u16) -> Result<net::TcpListener, io::IoError>`

**Args**
- `port` — TCP port. Pass zero to ask the operating system for an available port.

**Returns** — The owned listener. Use `net::local_addr` to read the assigned address.

**Errors** — Returns the address or bind error, for example when the port is already in use.

### `serve`

Accept connections and assign each stream to a child of one task scope.

`fn serve<A: Sync + web::handle, C: Sync + connection<A>>(listener: &net::TcpListener, config: &C, app: &A, options: Options) -> Result<void, io::IoError>`

**Args**
- `listener` — Borrowed listener. Keep it alive until the scope returns.
- `config` — Shared transport settings. The [HTTP entry](http.lang) uses a plain stream.
  The [HTTPS entry](https.lang) supplies a TLS server configuration.
- `app` — Shared request handler, usually a generated [`Routes`](#routes-struct) value.
- `options` — [Accept count and I/O timeout](#options-struct) for this run.

**Returns** — `Ok(())` after a finite run and all accepted connections finish.

**Waiting** — Each [`spawn_in`](../../std/prelude/builtins/README.md#spawn_in) transfers
one TCP stream into one child. Finished children release their resources while the
listener continues to accept connections. The scheduler can run another ready task
even if many accepts complete immediately. The runtime worker count limits parallel
execution. The example sets no independent cap on simultaneous connections.

**Errors** — On an accept error the scope waits for its children and returns the error.
A failed TLS handshake, transport error or timeout ends only the affected connection.

### `session`

Process consecutive HTTP/1.1 requests on one connection.

`fn session<S: recv<E = _> + send<E>, A: web::handle>(s: &mut S, app: &A, timeout_ms: u32) -> void`

**Args**
- `s` — Exclusive borrow of a plain or TLS stream.
- `app` — The session calls [`handle`](#handle) once per complete request.
- `timeout_ms` — Per-operation timeout in milliseconds. Each request read uses the
  same absolute deadline across all reads needed to complete that request.

**Effect** — The task keeps one HTTP reader for all requests on the connection.
Buffered bytes from the next request survive the current response. The task sends
responses in request order. The stream owner closes the
connection on return.

**Errors** — A malformed request gives 400. An unsupported protocol feature gives 501.
Invalid response encoding gives 500. The server closes the connection after a framing
error. A failed write can prevent delivery of the error reply.

### Limits

| Resource | Per-connection policy |
| --- | --- |
| Requests | Close after the 100th response or earlier if the peer requests closure. |
| Request metadata | Accept up to 8192 bytes per request. Exceeding this limit gives 431. |
| Request body | Accept up to 65536 bytes per request. Exceeding this limit gives 413. |
| I/O | Set a separate 5000 ms deadline for the TLS handshake, a complete request read, a complete response write and TLS shutdown. |

These deadlines bound socket waits. They do not interrupt a handler or a synchronous
database operation.

[Quick lookup](#quick-lookup)

## Transports

[server.lang](server.lang) declares three interfaces. Both entries use the same
request loop. The transport selects the stream type and the associated I/O error type.

### `connection`

Take ownership of an accepted stream in the child task.

`interface<C, A> fn connection(config: &C, app: &A, tcp: net::TcpStream, timeout_ms: u32) -> void`

**Args**
- `config` — Shared settings that live until the last child finishes.
- `app` — Shared application to pass to [`session`](#session).
- `tcp` — Accepted stream, moved from the listener task.
- `timeout_ms` — Time in milliseconds for each operation in [Limits](#limits).

**Effect** — The plain transport calls [`session`](#session) directly. The TLS transport
first performs the handshake. After the session, the TLS transport attempts a clean
shutdown. Each child releases its stream before it reports completion to the group.

**Errors** — A failed handshake closes that connection. A failed shutdown ends the
child without another attempt.

### `recv`

Read part of the next HTTP message into the reader's buffer.

`interface<S -> E> fn recv(s: &mut S, buf: &mut [u8], end: io::Deadline) -> Result<usize, E>`

**Args**
- `s` — Exclusive borrow of the open stream. Its type determines `E`.
- `buf` — Writable storage supplied by the HTTP reader.
- `end` — Absolute deadline for the entire request. Repeated reads keep this deadline.

**Returns** — `Ok(n)` after writing `n` bytes to the start of `buf`. A zero count for a
nonempty buffer indicates the end of the stream.

**Errors** — The plain transport returns an `io::IoError`. TLS returns a `tls::TlsError`.
The session stops reading after a transport error or timeout.

### `send`

Write a complete encoded HTTP response.

`interface<S, E> fn send(s: &mut S, data: &[u8], end: io::Deadline) -> Result<void, E>`

**Args**
- `s` — Exclusive borrow of the same stream used for [`recv`](#recv).
- `data` — Encoded response bytes. The caller keeps the buffer until the call returns.
- `end` — Absolute deadline for all writes in this response.

**Returns** — `Ok(())` when the transport has accepted every byte.

**Errors** — A write error or timeout can leave a partial response on the wire.
The session stops without sending a second response.

### `Plain` struct

Select the unencrypted TCP transport in [plain.lang](plain.lang).

`struct Plain {}`

**Fields** — None. Pass `&config` for a local `let config = plain::Plain {};` to
[`serve`](#serve) when you supply a listener.

### `plain::run`

Serve HTTP on the loopback address.

`fn run<A: Sync + web::handle>(app: &A, port: u16) -> void`

**Args**
- `app` — Shared application. See the [lookup server](#routes-struct).
- `port` — Listening port. The HTTP example uses 8080.

**Effect** — Calls [`server::run`](#run) with [`Plain`](#plain-struct) and the scheme `http`.

### `test_config`

Load the local TLS server credentials.

`fn test_config() -> Result<tls::Server, tls::TlsError>`

**Returns** — An owned server configuration for HTTP/1.1. The example disables
session caching. See [Start HTTPS](#start-https) for the required files.

**Errors** — Reading a fixture can return `tls::TlsError::Io`. Invalid credentials
can cause [`tls::server`](../../std/tls/README.md#server) to reject the configuration.

### `secure::run`

Serve HTTPS on the loopback address with [secure.lang](secure.lang).

`fn run<A: Sync + web::handle>(config: &tls::Server, app: &A, port: u16) -> void`

**Args**
- `config` — Shared server settings. The example uses [`test_config`](#test_config).
- `app` — Shared application, for example the same `Routes` value used by the HTTP entry.
- `port` — Listening port. The HTTPS example uses 8443.

**Effect** — Calls [`server::run`](#run) with the TLS server and the scheme `https`.

## Tests

Run the documentation examples without opening a socket.

```sh
python3 tools/test-tutorial.py examples/web_notes/README.md
python3 tools/test-tutorial.py --native examples/web_notes/README.md
```

Run the route and transport checks after setting up Botan.

```sh
cargo test --locked --release --test web_routes --test web_notes
```

The [HTTP test](../../tests/fixtures/web_notes.lang) leaves one connection idle while
another commits a note. It sends HEAD and GET on the first connection to read the note.
The [HTTPS test](../../tests/fixtures/web_notes_tls.lang) checks certificate verification,
ALPN, the health response and a clean TLS shutdown. The tests use one worker,
temporary ports and a separate working directory for each backend.

[Quick lookup](#quick-lookup)
