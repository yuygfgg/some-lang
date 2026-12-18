# HTTP/1.1 messages with `/http`

Use `import /http as http;` to read and encode requests and responses.
Use a byte slice for one complete message. Use a [`Reader`](#reader-struct)
for successive messages on a [TCP](../net/README.md#tcp-streams) or
[TLS](../tls/README.md) connection.

The SDK includes [llhttp](vendor/README.vendor.md). Both backends build
the parser with CMake and a C compiler.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Message fields](#message-fields) | [`Request`](#request-struct) · [`Response`](#response-struct) · [`Header`](#header-struct) · [`header`](#header) · [`find`](#find) · [`equal_ascii`](#equal_ascii) |
| [Parse one message](#parse-one-message) | [`parse_request`](#parse_request) · [`parse_response`](#parse_response) |
| [Read from a connection](#read-from-a-connection) | [`Reader`](#reader-struct) · [`Limits`](#limits-struct) · [`reader`](#reader) · [`reader_with_limits`](#reader_with_limits) · [`read_request`](#read_request) · [`read_response`](#read_response) |
| [Encode a complete message](#encode-a-complete-message) | [`encode_request`](#encode_request) · [`encode_response`](#encode_response) · [`encode_head_response`](#encode_head_response) |
| [Send data in chunks](#send-data-in-chunks) | [`encode_chunked_request`](#encode_chunked_request) · [`encode_chunked_response`](#encode_chunked_response) · [`encode_chunk`](#encode_chunk) · [`end_chunks`](#end_chunks) |
| [Errors](#errors) | [`Error`](#error-enum) · [`ReadError`](#readerror-enum) |

[Protocol scope](#protocol-scope) · [HTTPS example](../../examples/https_digest.lang) · [Standard library](../README.md) · [Networking and databases](../../skills/some-lang/references/13-services.md)

## Message fields

### `Request` struct

Own one complete HTTP request. You can release the input bytes or read
the next request while you keep this value.

**Fields**
- `method: Array<u8>` — Case-sensitive method token, such as `"POST"`.
- `target: Array<u8>` — Path and optional query string, or `"*"` for
  `OPTIONS`. The parser preserves percent escapes.
- `headers: Array<Header>` — Fields before the body, in arrival order.
  Repeated fields occupy separate entries.
- `body: Array<u8>` — All body bytes after the parser removes chunk framing.
  A request without a length or transfer coding has an empty body.
- `trailers: Array<Header>` — Fields after the last chunk. The array is
  empty for a request without trailers.
- `keep_alive: bool` — Whether the request permits another exchange on
  this connection. If false, send the response and close the connection.

### `Response` struct

Own one informational or final HTTP response. The value remains valid
after the reader advances or the connection closes.

**Fields**
- `status: u16` — Status code from 100 through 599. The parser rejects 101.
  Use this number to select the response handling logic.
- `reason: Array<u8>` — Reason phrase from the status line, possibly empty.
- `headers: Array<Header>` — Fields before the body. Repeated fields such
  as `Set-Cookie` retain their individual values and order.
- `body: Array<u8>` — All body bytes after the parser removes chunk framing.
  Responses to `HEAD` and statuses `1xx`, `204`, `205` and `304` have empty
  bodies.
- `trailers: Array<Header>` — Fields after the last chunk. The parser keeps
  them separate from the initial headers.
- `keep_alive: bool` — Whether the response permits another exchange.
  A response that ends at EOF sets this field to false. A [`Reader`](#reader-struct)
  also carries a close directive from an informational response to the
  final response.

### `Header` struct

Own one header or trailer field. Each field stores its name and value
separately.

**Fields**
- `name: Array<u8>` — Field name without the colon. The parser preserves
  the original spelling.
- `value: Array<u8>` — Field value without the line ending. The parser
  trims leading and trailing spaces and tabs. An empty value is valid.

### `header`

Copy a name and value into an outgoing field.

`fn header(name: &[u8], value: &[u8]) -> Header`

**Args**
- `name` — Field name, for example `"Content-Type"`.
- `value` — Field contents, for example `"application/json"`.

**Returns** — A `Header` that owns exact copies of both slices. The
[encoder](#encode-a-complete-message) validates the field when you use it.

### `find`

Borrow the first value with a matching field name.

`fn find(headers: &[Header], name: &[u8]) -> Option<&[u8]>`

**Args**
- `headers` — Fields to search, for example `&req.headers[..]` or
  `&req.trailers[..]`.
- `name` — Name to match without a colon. The comparison ignores ASCII
  letter case.

**Returns** — `Some(value)` borrows the first matching value, even if
the value is empty. `None` means the name did not occur. Keep the
field storage alive until you release the borrow.

### `equal_ascii`

Compare two byte slices while ignoring ASCII letter case.

`fn equal_ascii(a: &[u8], b: &[u8]) -> bool`

**Args**
- `a` — First sequence, such as a field name from a response.
- `b` — Second sequence, such as `"Set-Cookie"`.

**Returns** — `true` if the lengths match and each pair of bytes matches
after folding ASCII uppercase letters to lowercase. All other bytes
must match exactly.

**Example** — To inspect every cookie, iterate over `&reply.headers[..]`.
For each field `h`, test `http::equal_ascii(&(*h).name[..], "Set-Cookie")`.

[Quick lookup](#quick-lookup)

## Parse one message

Both functions use the [default limits](#limits-struct) and treat the
end of the slice as EOF. For a sequence of messages, use
[`read_request`](#read_request) or [`read_response`](#read_response).

### `parse_request`

Parse exactly one complete request from memory.

`fn parse_request(data: &[u8]) -> Result<Request, Error>`

**Args**
- `data` — Request line, headers, blank line and any body and trailers.
  Include all line endings.

**Returns** — `Ok(request)` with an owned [`Request`](#request-struct).

**Errors** — `UnexpectedEof` for empty or truncated input. `InvalidMessage`
for invalid syntax, an invalid `Host`, conflicting framing or bytes after
the request. See [`Error`](#error-enum) for unsupported features, limits
and allocation failure. The caller retains the input on every path.

**Example — read a request and return its body**

```some-lang
import /fmt as fmt;
import /http as http;
import /unwrap;

fn main() -> void {
    let data = "POST /notes HTTP/1.1\r\nHost: localhost\r\nContent-Length: 3\r\n\r\none";
    let req = http::parse_request(data).unwrap();
    let host = http::find(&req.headers[..], "host").unwrap();
    @(fmt::println) { "{} on {}", &req.target[..], host };
    let wire = http::encode_response(200, "OK",
        &[http::header("Content-Type", "text/plain")], &req.body[..]).unwrap();
    let reply = http::parse_response("POST", &wire[..]).unwrap();
    @(fmt::println) { &reply.body[..] };
}
```

```output
/notes on localhost
one
```

### `parse_response`

Parse one response using the method of the original request.

`fn parse_response(method: &[u8], data: &[u8]) -> Result<Response, Error>`

**Args**
- `method` — Original case-sensitive method. Pass `"HEAD"` to end the
  response at the blank line even when `Content-Length` is nonzero.
- `data` — A single response including its status line and headers. For
  a response that ends at EOF, all remaining bytes belong to the body.

**Returns** — `Ok(response)` with an owned [`Response`](#response-struct).
An informational response counts as one response.

**Errors** — `UnexpectedEof` for empty or truncated input. `InvalidMessage`
for a malformed method or message, or bytes after the response boundary.
`Unsupported` for `CONNECT` or a protocol switch. The parser can also return
a [limit or allocation error](#error-enum). It leaves the input unchanged.

[Quick lookup](#quick-lookup)

## Read from a connection

### `Reader` struct

Track one incoming byte stream. Create the reader before the first
message. Pass it to every subsequent read on that stream.

**Lifetime** — The reader owns a private buffer, the limits and the
state of the exchange. It saves bytes beyond the current message for
the next call. Dropping the reader discards those bytes. The caller
owns the transport and must close it separately.

**State** — An error, EOF between messages or a completed exchange that
forbids reuse stops the reader. Later reads return `Ok(Option::None)`
without calling the callback. Reuse the connection only if both peers
permit another exchange.

### `Limits` struct

Set separate byte limits for the metadata and body of each incoming
message. The counts start at zero for each message.

**Fields**
- `metadata: usize` — Maximum bytes for the start line, headers, whitespace,
  line endings, chunk framing, extensions and trailers. The default is
  32768 bytes. The parser checks this limit after each input block.
- `body: usize` — Maximum total body bytes after removing chunk framing.
  The default is 8388608 bytes. The parser checks each declared body or
  chunk length before waiting for the corresponding bytes. For a body
  that ends at EOF, it checks the bytes as they arrive.

A zero limit permits zero bytes in that category. The reader stores the
entire body before returning. The limits apply to message bytes. The
parsed fields can require additional storage.

### `reader`

Create a reader with the default per-message limits.

`fn reader() -> Reader`

**Returns** — A new [`Reader`](#reader-struct) with an empty input buffer,
a 32 KiB metadata limit and an 8 MiB body limit. This call performs no I/O.

### `reader_with_limits`

Create a reader with explicit per-message limits.

`fn reader_with_limits(limits: Limits) -> Reader`

**Args**
- `limits` — Byte budgets to use for every message, for example
  `http::Limits { metadata: 8192, body: 65536 }`.

**Returns** — A new [`Reader`](#reader-struct) that stores the supplied
limits. It allocates a read buffer independently of the body limit.

### `read_request`

Read one request from an incoming stream. Use this function on the server.

```text
fn read_request<E>(
    r: &mut Reader,
    read: fn(&mut [u8]) -> Result<usize, E>
) -> Result<Option<Request>, ReadError<E>>
```

**Args**
- `r` — Exclusive borrow of the reader for this connection.
- `read` — Callback that fills the supplied buffer from the same stream.
  Return `Ok(n)` for `n` bytes in `dst[..n]`, `Ok(0)` only at EOF or `Err(e)`
  for a transport error of type `E`. A short read is valid.

**Callback** — The function takes the callback by value. It calls the
callback zero or more times, after consuming any buffered bytes. The
callback can park the task. The writable slice expires when the callback
returns. The reader never retains the callback between calls.

**Returns** — `Ok(Option::Some(request))` with a complete request.
`Ok(Option::None)` means EOF before the next request or a stopped reader.
After a request with `keep_alive == false`, send the reply and close the
connection.

**Errors** — `ReadError::Transport(e)` preserves the callback error.
`ReadError::Http(error)` reports a [parser or reader error](#error-enum),
including `InvalidRead` for an excessive count and `UnexpectedEof` for an
incomplete request. Calling this function while a final response is pending
gives `InvalidMessage`. Any error stops the reader. Close the connection.

**Example — give one TCP request a five-second read deadline**

```text
let deadline = io::deadline_after_ms(5000);
let fd = io::with_deadline(net::descriptor(&stream), deadline);
let next = http::read_request(&mut reader, |dst: &mut [u8]| io::read(fd, dst));
```

**Example — give one TLS request a five-second read deadline**

```text
tls::set_deadline(&mut stream, io::deadline_after_ms(5000));
let next = http::read_request(&mut reader,
    |dst: &mut [u8]| with (s = &mut stream) { tls::read(&mut *s, dst) });
```

Set the deadline once before the read. All callback invocations share
the remaining time. An expired socket wait reports
`ReadError::Transport(io::IoError::TimedOut)` with TCP or
`ReadError::Transport(tls::TlsError::Io(io::IoError::TimedOut))` with TLS.
On success, replace or clear the [TLS deadline](../tls/README.md#set_deadline)
before the next transfer if the time budget changes.

### `read_response`

Read one response from an incoming stream. Use this function on the client.

```text
fn read_response<E>(
    r: &mut Reader,
    method: &[u8],
    read: fn(&mut [u8]) -> Result<usize, E>
) -> Result<Option<Response>, ReadError<E>>
```

**Args**
- `r` — Exclusive borrow of the reader for this connection.
- `method` — Original request method. Use the same case-sensitive token
  for every response to this request. `"HEAD"` suppresses body reads.
- `read` — Callback that fills `dst[..n]` and returns `Ok(n)`, `Ok(0)` at
  EOF or `Err(e)` with the transport error of type `E`. The
  [callback contract](#read_request) permits short reads and suspension.

**Returns** — `Ok(Option::Some(response))` for one informational or final
response. EOF completes a response that uses closure as its boundary.
`Ok(Option::None)` means EOF before a new exchange or a stopped reader.

**Informational responses** — After a `1xx` response, call this function
again for the same request. A `Connection: close` directive still permits
the final response. The reader sets `keep_alive` to false on that response
and then stops.

**Errors** — `ReadError::Transport(e)` preserves the callback error.
`ReadError::Http(error)` reports a [parser or reader error](#error-enum).
An excessive count gives `InvalidRead`. EOF within a framed message or
while waiting for the final response gives `UnexpectedEof`. Any error
stops the reader. Close the connection.

**Example — read two responses from one buffer**

The first callback supplies both responses. The second callback aborts
if the reader asks for more input.

```some-lang
import /fmt as fmt;
import /http as http;
import /unwrap;

fn main() -> void {
    let data = "HTTP/1.1 200 OK\r\nContent-Length: 17\r\n\r\nHTTP/1.1 204 No Content\r\n\r\n";
    let @r = http::reader();
    let first = http::read_response::<i32>(&mut r, "HEAD", |dst| {
        for (i in 0..len(data)) { dst[i] = data[i]; }
        Result::Ok(len(data))
    }).unwrap().unwrap();
    let next = http::read_response::<i32>(&mut r, "GET", |dst| abort()).unwrap().unwrap();
    @(fmt::println) { &first.reason[..] };
    @(fmt::println) { &next.reason[..] };
}
```

```output
OK
No Content
```

[Quick lookup](#quick-lookup)

## Encode a complete message

The encoders borrow their inputs. They return owned bytes without writing
to a connection. Pass the result to [`io::write_all`](../io/README.md#write_all)
or [`tls::write_all`](../tls/README.md#write_all). On failure, an encoder
returns no partial output.

**Header rules** — Pass `&[]` for no extra fields. Each name must be a
nonempty HTTP token. Values and reason phrases permit horizontal tabs.
The encoders reject other control bytes, including CR, LF and DEL.
They preserve the order of accepted fields.

| Extra field | Encoder error | What to do |
| --- | --- | --- |
| `Host` | `InvalidMessage` | Pass `host` to the request encoder. |
| `Content-Length`, `Transfer-Encoding` | `InvalidMessage` | Choose a complete or chunked encoder to set the framing. |
| `Expect`, `Trailer`, `Upgrade` | `Unsupported` | Omit these fields. |

### `encode_request`

Encode a request line, headers and body as one byte sequence.

```text
fn encode_request(
    method: &[u8], target: &[u8], host: &[u8], headers: &[Header], body: &[u8]
) -> Result<Array<u8>, Error>
```

**Args**
- `method` — Nonempty HTTP token, such as `"POST"`.
- `target` — Path and optional query, for example `"/notes?limit=5"`.
  Use `"*"` only with `OPTIONS`. Omit the scheme, authority and fragment.
- `host` — Host name or IP address with an optional decimal port.
  Enclose IPv6 literals in brackets, for example `"[::1]:8080"`.
- `headers` — Additional fields that follow the [header rules](#encode-a-complete-message).
- `body` — Complete payload. Pass an empty slice for `TRACE`.

**Returns** — `Ok(bytes)` with the complete request, including `Host`.
The encoder adds `Content-Length` for a nonempty body. It also sends
`Content-Length: 0` for empty `POST`, `PUT` and `PATCH` requests.

**Errors** — `InvalidMessage` for an invalid method, target, host, field
or nonempty `TRACE` body. `Unsupported` for `CONNECT` or an unsupported
field.

### `encode_response`

Encode a status line, headers and body as one byte sequence.

```text
fn encode_response(
    status: u16, reason: &[u8], headers: &[Header], body: &[u8]
) -> Result<Array<u8>, Error>
```

**Args**
- `status` — Code from 100 through 599 except 101.
- `reason` — Reason phrase, for example `"OK"`. An empty slice is valid.
- `headers` — Additional fields that follow the [header rules](#encode-a-complete-message).
- `body` — Complete payload. Pass an empty slice for `1xx`, `204`, `205`
  and `304`. Use [`encode_head_response`](#encode_head_response) for `HEAD`.

**Returns** — `Ok(bytes)` with the complete response. The encoder computes
`Content-Length` from the byte count. It omits the field for `1xx`, `204`
and `304` and sends `Content-Length: 0` for `205`.

**Errors** — `InvalidMessage` for an out-of-range status, invalid reason
or field, or a body that the status forbids. `Unsupported` for a protocol
switch or an unsupported field.

### `encode_head_response`

Reply to a `HEAD` request without sending representation bytes.

```text
fn encode_head_response(
    status: u16, reason: &[u8], headers: &[Header], length: usize
) -> Result<Array<u8>, Error>
```

**Args**
- `status` — Code from 100 through 599 except 101.
- `reason` — Reason phrase without line endings.
- `headers` — Additional fields that follow the [header rules](#encode-a-complete-message).
- `length` — Body length in bytes for the corresponding `GET` response.
  Pass zero for `1xx`, `204`, `205` and `304`.

**Returns** — `Ok(bytes)` with the status line, fields and terminating
blank line. The encoder uses `length` for `Content-Length` and omits the
field for `1xx`, `204` and `304`. Do not append a body.

**Errors** — `InvalidMessage` for an invalid status, reason, field or
forbidden nonzero length. `Unsupported` for a protocol switch or an
unsupported field.

[Quick lookup](#quick-lookup)

## Send data in chunks

1. Write the header block from `encode_chunked_request` or `encode_chunked_response`.
2. Write the result of `encode_chunk` for each nonempty segment.
3. Write `end_chunks()` once to finish the message.

The encoders do not track writes. If a transfer fails after you start the
message, close the connection.

### `encode_chunked_request`

Start a request before the total body length is known.

```text
fn encode_chunked_request(
    method: &[u8], target: &[u8], host: &[u8], headers: &[Header]
) -> Result<Array<u8>, Error>
```

**Args**
- `method` — HTTP token for a method that accepts a body, such as `"POST"`.
- `target` — Path and optional query, or `"*"` for `OPTIONS`.
- `host` — Host name, IPv4 address or bracketed IPv6 address with an
  optional decimal port.
- `headers` — Additional fields that follow the [header rules](#encode-a-complete-message).

**Returns** — `Ok(bytes)` with the request line, `Host`, extra fields,
`Transfer-Encoding: chunked` and a blank line. Append the chunks separately.

**Errors** — `InvalidMessage` for a malformed method, target, host or field,
or for `TRACE`. `Unsupported` for `CONNECT` or an unsupported field.

### `encode_chunked_response`

Start a response before the total body length is known.

```text
fn encode_chunked_response(
    status: u16, reason: &[u8], headers: &[Header]
) -> Result<Array<u8>, Error>
```

**Args**
- `status` — Code from 200 through 599 except `204`, `205` and `304`.
- `reason` — Reason phrase without line endings.
- `headers` — Additional fields that follow the [header rules](#encode-a-complete-message).

**Returns** — `Ok(bytes)` with the status line, extra fields,
`Transfer-Encoding: chunked` and a blank line. For a `HEAD` request,
use [`encode_head_response`](#encode_head_response).

**Errors** — `InvalidMessage` for a status outside the permitted set or
an invalid reason or field. `Unsupported` for an unsupported field.

### `encode_chunk`

Frame one nonempty body segment.

`fn encode_chunk(data: &[u8]) -> Result<Array<u8>, Error>`

**Args**
- `data` — Raw payload bytes for one chunk. Exclude the size and delimiters.

**Returns** — `Ok(bytes)` with the hexadecimal length, CRLF, a copy of
`data` and a final CRLF.

**Errors** — `InvalidMessage` for an empty slice. Use [`end_chunks`](#end_chunks)
to terminate the message.

### `end_chunks`

Finish a chunked message without trailers.

`fn end_chunks() -> &[u8]`

**Returns** — The constant slice `"0\r\n\r\n"`. Write it even if the
message has no data chunks.

**Example — assemble and parse a chunked response**

```some-lang
import /fmt as fmt;
import /fmt/decimal as decimal;
import /http as http;
import /unwrap;

fn main() -> void {
    let @wire = http::encode_chunked_response(200, "OK", &[]).unwrap();
    for (part in &["first ", "second"]) {
        let chunk = http::encode_chunk(*part).unwrap();
        decimal::bytes(&mut wire, &chunk[..]);
    }
    decimal::bytes(&mut wire, http::end_chunks());
    let reply = http::parse_response("GET", &wire[..]).unwrap();
    @(fmt::println) { &reply.body[..] };
}
```

```output
first second
```

[Quick lookup](#quick-lookup)

## Errors

### `Error` enum

Identify an HTTP parsing, reading or encoding failure.

**Variants**
- `InvalidMessage` — Invalid syntax, ambiguous framing, bytes after a
  complete message in a single-message parser or invalid encoder arguments.
- `Unsupported` — The module recognized a feature outside the
  [supported subset](#protocol-scope).
- `MetadataTooLarge` — The message exceeded the metadata limit.
- `BodyTooLarge` — The declared body size, a chunk size or the bytes
  received exceeded the remaining body limit.
- `UnexpectedEof` — EOF interrupted a message or arrived before the
  required final response. A single-message parser also returns this
  error for empty input.
- `InvalidRead` — The callback reported more bytes than its buffer holds.
- `AllocationFailed` — The native parser could not allocate its state.

### `ReadError` enum

Distinguish HTTP failures from errors returned by the source callback.

`enum ReadError<E>`

**Type parameter** — `E` is the callback's error type, for example
[`io::IoError`](../io/README.md#ioerror-enum) or `tls::TlsError`.

**Variants**
- `Http(Error)` — The reader or parser detected an [HTTP error](#error-enum).
- `Transport(E)` — The callback failed. The payload retains the original
  error, including any data it owns.

**Effect** — Both variants stop the reader and discard any partial
message. A subsequent read returns `Ok(Option::None)`. The caller still
owns the connection.

## Protocol scope

- The parser accepts HTTP/1.1 and methods that llhttp recognizes. Use
  a target beginning with `/`, or `*` for `OPTIONS`. Supply a visible
  ASCII target without spaces or `#`. Encode other bytes before use.
- A request must have exactly one nonempty `Host`. The module accepts
  ASCII letters, digits, hyphens, underscores and dots in unbracketed
  names. It also accepts bracketed IPv6 addresses. An optional port must
  be a decimal number from 0 through 65535.
- The parser accepts a single `Content-Length` or `Transfer-Encoding: chunked`.
  It rejects duplicate lengths, conflicting framing and other transfer
  codings. A response can use EOF as its boundary. See
  [RFC 9112, section 6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3)
  and [RFC 9110, section 8.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.6).
- The module rejects `CONNECT`, protocol switches and requests with
  `Expect`. The parser rejects `Host`, `Content-Length`, `Transfer-Encoding`,
  `Connection`, `Trailer` and `Upgrade` in trailers.
- The module leaves content encodings such as gzip intact. It performs
  no UTF-8 validation. The transport callback controls waiting and
  timeouts.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [HTTPS example](../../examples/https_digest.lang)
