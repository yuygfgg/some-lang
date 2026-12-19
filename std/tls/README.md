# TLS 1.3 over TCP with `/tls`

Use `import /tls as tls;` to secure a connected [TCP stream](../net/README.md#tcp-streams).
The client verifies the server's certificate and DNS name on a full
handshake. The server does not request a client certificate. Choose
application protocols and session caching when you create each configuration.
Set [deadlines](#deadlines) separately for the handshake and transfers.

Follow the [Botan setup instructions](../../docs/cli.md#botan-for-crypto-and-tls)
before using `run` or `build`. The C++20 binding requires Botan 3.13 or later in
the 3.x series with `tls13`, `x509`, `certstor_system`, `pem` and `system_rng`.
[`/crypto`](../crypto/README.md) uses the same installation.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [Handshake settings](#handshake-settings) | [`Options`](#options-struct) · [Session resumption](#session-resumption) |
| [Client trust](#client-trust) | [`Trust`](#trust-enum) · [`Client`](#client-struct) · [`client`](#client) |
| [Server identity](#server-identity) | [`Server`](#server-struct) · [`server`](#server) |
| [TLS connections](#tls-connections) | [`Stream`](#stream-struct) · [`connect`](#connect) · [`accept`](#accept) · [`alpn` (`.alpn`)](#alpn) · [`resumed` (`.resumed`)](#resumed) |
| [Deadlines](#deadlines) | [`connect_until`](#connect_until) · [`accept_until`](#accept_until) · [`set_deadline`](#set_deadline) |
| [Transfer a slice](#transfer-a-slice) | [`read`](#read) · [`read_exact`](#read_exact) · [`write_all`](#write_all) |
| [Stream cleanup](#stream-cleanup) | [`shutdown_write`](#shutdown_write) · [`close`](#close) |
| [Diagnostics](#diagnostics) | [`TlsError`](#tlserror-enum) |

[HTTPS example](#https-example) · [Standard library](../README.md) · [Networking and databases](../../skills/some-lang/references/14-services.md)

## Handshake settings

### `Options` struct

Set the application protocols and the session cache capacity for a
[`Client`](#client-struct) or [`Server`](#server-struct). Pass
`tls::Options { alpn: &[], session_cache: 0 }` to disable both features.

**Fields**
- `alpn: &[&[u8]]` — Protocol identifiers in preference order for
  [Application-Layer Protocol Negotiation](https://www.rfc-editor.org/rfc/rfc7301.html).
  Each identifier contains 1 to 255 bytes. The identifiers and their
  one-byte length prefixes must fit in 65,533 bytes. Allow room for other
  extensions in the handshake. An empty list disables ALPN.
- `session_cache: usize` — Maximum number of TLS 1.3 tickets to retain in
  memory for this configuration. Zero disables storage and resumption.
  A server with a positive capacity issues one ticket per successful
  handshake. A full cache evicts the oldest entry first.

**Lifetime** — The options borrow the list and its byte slices. Both
constructors copy the protocol names. Reusing the options creates
independent configurations with separate caches.

**Example** — Use `tls::Options { alpn: &["http/1.1"], session_cache: 64 }`
to offer HTTP/1.1 and retain at most 64 tickets. Advertise only protocols
that the application can process.

### Session resumption

Reuse a configuration across TCP connections to allow a
[resumed handshake](https://www.rfc-editor.org/rfc/rfc8446.html#section-4.6.1).
The client must receive a `NewSessionTicket` message. The server can send
this message after [`connect`](#connect) returns. A normal [`read`](#read)
or [`read_exact`](#read_exact) processes incoming tickets while waiting for
data. Closing immediately after the handshake can leave the cache empty.

The client looks up a ticket by DNS name and peer port. The server checks
the requested name, local port and selected application protocol. A
missing, expired or evicted ticket permits a full handshake. A lookup
consumes the matching ticket. If a server resumes a session with a different
application protocol, the client rejects the connection. The module sends
no 0-RTT application data.

A resumed handshake uses the earlier authentication result. It does not
repeat certificate validation. Create a new configuration when you change
the trust anchors, certificate, private key or protocol list. Existing streams
keep the old configuration alive. The module never saves tickets to disk.

[Quick lookup](#quick-lookup)

## Client trust

Choose the trust source when you create a client. During a full handshake,
[Botan](https://botan.randombit.net/handbook/api_ref/tls.html) checks the server's
certificate chain, validity period, intended use and DNS name. The verifier
checks available revocation information. The policy permits a certificate
without that information. The module does not fetch OCSP responses.

### `Trust` enum

Select the trust anchors for server certificate verification.

**Variants**
- `System` — Open Botan's system certificate store. The operating system and
  the Botan build determine which trust anchors are available.
- `Roots(&[u8])` — Trust only the supplied PEM certificates. Supply one
  `CERTIFICATE` block per trust anchor from a trusted source. The constructor
  borrows the bundle while parsing it. The system store remains unchanged.

### `Client` struct

Own a reusable trust store, protocol list and optional session cache.
Use [`client`](#client) to initialize the private fields.

**Implementations** — `unsafe impl Send for Client` permits a move to another
worker. `unsafe impl Sync for Client` permits concurrent handshakes through
shared `&Client` borrows. The binding synchronizes access to the trust store.

**Lifetime** — Dropping the configuration releases its reference to the trust
store. Existing streams retain their own references and remain usable.

### `client`

Create the configuration for outbound connections.

`fn client(trust: Trust, options: Options) -> Result<Client, TlsError>`

**Args**
- `trust` — [`Trust::System`](#trust-enum) or `Trust::Roots(ca)` for a private bundle.
- `options` — [`Options`](#options-struct) with the protocols to offer and
  the maximum number of tickets to retain.

**Returns** — `Ok(config)` with a [`Client`](#client-struct) ready for
[`connect`](#connect). The call opens no socket and retains no input borrow.

**Errors** — `InvalidConfig` for an empty or malformed root bundle, invalid
protocol list or configuration failure, including an unavailable system store.
The call returns no client on failure.

**Example — reject a malformed trust bundle**

```some-lang
import /fmt as fmt;
import /tls as tls;

fn main() -> void {
    let options = tls::Options { alpn: &["http/1.1"], session_cache: 64 };
    let trust = tls::Trust::Roots("missing CA certificate");
    match (tls::client(trust, options)) {
        Result::Err(tls::TlsError::InvalidConfig) => { @(fmt::println) { "Invalid CA bundle" }; },
        _ => abort(),
    }
}
```

```output
Invalid CA bundle
```

[Quick lookup](#quick-lookup)

## Server identity

### `Server` struct

Own one parsed certificate chain and its private key. Pass a shared borrow to
[`accept`](#accept) for each incoming TCP connection. The fields are private.

**Implementations** — `unsafe impl Send for Server` permits a move to another
worker. `unsafe impl Sync for Server` lets tasks share `&Server`. The binding
serializes handshake steps that use the shared credentials. It releases the
lock before waiting for socket I/O.

**Lifetime** — Dropping the configuration releases its reference to the
credentials. Each existing stream keeps its reference until cleanup.

### `server`

Parse a server identity and check that the private key matches the first certificate.

`fn server(chain: &[u8], key: &[u8], options: Options) -> Result<Server, TlsError>`

**Args**
- `chain` — PEM certificate bytes. Supply the server certificate first.
  Append any intermediate certificates in issuer order. The client must
  already trust the corresponding root.
- `key` — Unencrypted PKCS #8 private key for the first certificate. Keep
  these bytes private. The runtime can copy byte slices and does not
  guarantee that it erases key bytes from memory.
- `options` — [`Options`](#options-struct) with the server's protocol
  preference order and the maximum number of tickets to retain.

**Returns** — `Ok(config)` with a [`Server`](#server-struct) that owns the
parsed credentials. You can release both input buffers after the call.
The client checks certificate validity and trust during a full handshake.

**Errors** — `InvalidConfig` for an empty or malformed chain, an unreadable
key, a key mismatch, an invalid protocol list or a configuration failure.
The call returns no server on failure.

[Quick lookup](#quick-lookup)

## TLS connections

All handshake functions take ownership of a connected TCP stream. In a
loopback test, run the endpoints in separate tasks so that each can answer
the other's handshake messages. Socket operations can park the current
task. Cryptography and certificate checks run on the current worker.
By default a connection has no deadline. Use [deadlines](#deadlines)
to bound socket waits during the handshake or application transfers.

### `Stream` struct

Own the TCP socket, the TLS channel and the pending bytes for one connection.
Obtain a stream from [`connect`](#connect) or [`accept`](#accept). The fields
are private. Use the TLS transfer functions for all application data.

**Implementations** — `Stream` implements [`Send`](../prelude/builtins/README.md#send-interface)
through its fields. The private channel permits ownership transfer. You can
move the stream to another task. It does not implement [`Sync`](../prelude/builtins/README.md#sync-interface).
Reads, writes and shutdown each require an exclusive borrow.

**Lifetime** — The stream retains the credentials it needs after the
configuration borrow ends. Dropping the stream releases the channel and
closes TCP without sending a TLS close alert or reporting cleanup errors.
Use [`close`](#close) for an orderly shutdown.

### `connect`

Complete a client handshake and verify the server identity.

`fn connect(config: &Client, tcp: net::TcpStream, name: &[u8]) -> Result<Stream, TlsError>`

**Args**
- `config` — Borrow the [`Client`](#client-struct) whose trust store applies
  to this connection. You can reuse the configuration after the call.
- `tcp` — Connected socket to consume, for example the result of
  [`net::connect`](../net/README.md#connect). Pass a named socket with `move tcp`.
- `name` — Expected DNS name as ASCII bytes, for example `"localhost"`.
  The client uses the name for Server Name Indication (SNI) and certificate
  verification. Omit the URL scheme, port, trailing dot and terminating zero.
  The call performs no DNS lookup.

**Returns** — `Ok(stream)` after the TLS handshake and server authentication
succeed. The stream no longer borrows `config` or `name`. Use
[`resumed`](#resumed) to check whether the handshake used a cached ticket.

**Errors** — `InvalidConfig` for an empty name, IP literal, wildcard, malformed
DNS name or channel initialization failure. `Certificate` reports a failed
certificate check, including a name mismatch. A failed protocol negotiation
returns `Protocol`. Other handshake failures return `Protocol`, `Truncated`
or `Io(error)`. A failed call closes `tcp`.

**Example — send a request and read a one-byte reply**

```text
fn exchange(config: &tls::Client, tcp: net::TcpStream) -> Result<u8, tls::TlsError> {
    let @stream = tls::connect(config, move tcp, "localhost")?;
    tls::write_all(&mut stream, "ping")?;
    let @reply: [u8; 1] = [0];
    tls::read_exact(&mut stream, &mut reply[..])?;
    tls::close(move stream)?;
    Result::Ok(reply[0])
}
```

### `accept`

Complete a server handshake on an incoming connection.

`fn accept(config: &Server, tcp: net::TcpStream) -> Result<Stream, TlsError>`

**Args**
- `config` — Borrow the [`Server`](#server-struct) that supplies the
  certificate chain and signing key. The configuration remains reusable.
- `tcp` — Connected socket to consume, usually the result of
  [`net::accept`](../net/README.md#accept). The caller keeps the listener.

**Returns** — `Ok(stream)` after the server verifies the client's TLS
`Finished` message. This confirms handshake completion. The application
must authenticate individual users separately.

**Errors** — `InvalidConfig` if the channel cannot start. `Protocol` if
negotiation fails or the peer sends a fatal alert. A premature TCP EOF
returns `Truncated`. Socket failures return `Io(error)`. A failed call closes
`tcp` and leaves the listener available for another connection.

### `alpn`

Read the application protocol that the peers selected during the handshake.

`fn alpn(stream: &Stream) -> Option<Array<u8>> = .alpn`

**Method** — `stream.alpn()` with a direct `import /tls;`.

**Args**
- `stream` — Shared borrow of an established TLS connection.

**Returns** — `Some(bytes)` with an owned copy of the protocol identifier.
The server selects the first identifier on its list that the client offers.
If either peer omits ALPN, the result is `None`. Check this result before
using a protocol that requires explicit negotiation.

**Errors** — This query performs no I/O and cannot return an error. If both
peers offer nonempty lists with no match, the handshake fails with
`Protocol` before the application receives a stream.

### `resumed`

Check whether the handshake reused a previously authenticated session.

`fn resumed(stream: &Stream) -> bool = .resumed`

**Method** — `stream.resumed()` with a direct `import /tls;`.

**Args**
- `stream` — Shared borrow of the connection to inspect.

**Returns** — `true` for a resumed handshake. A full handshake returns
`false` even if it supplies a ticket for a future connection. Repeated
queries on the same stream return the same value.

**Errors** — This query reads the handshake result without performing I/O.
It cannot fail. See [session resumption](#session-resumption) for cache
lifetime and isolation.

[Quick lookup](#quick-lookup)

## Deadlines

Use [`io::deadline_after_ms`](../io/README.md#deadline_after_ms) to set
an absolute deadline on the monotonic clock. Pass the same value to
[`net::connect_until`](../net/README.md#connect_until) and `connect_until`
to share a time budget across TCP and TLS. A short read or write does
not restart the clock. A deadline cannot interrupt a certificate check
or another synchronous operation in Botan. The handshake checks the
clock again before returning a stream.

### `connect_until`

Complete a client handshake within the remaining time.

`fn connect_until(config: &Client, tcp: net::TcpStream, name: &[u8], deadline: io::Deadline) -> Result<Stream, TlsError>`

**Args**
- `config` — Borrow the client configuration and its trust store.
- `tcp` — Connected TCP stream to consume, even on failure.
- `name` — Expected DNS name for SNI and certificate verification.
  Use the same format as [`connect`](#connect).
- `deadline` — Latest time to complete the handshake. Pass
  `io::no_deadline()` for the behavior of `connect`.

**Returns** — `Ok(stream)` with an authenticated connection. The
handshake deadline ends here. The stream starts without a deadline.

**Errors** — `Io(io::IoError::TimedOut)` if the deadline expires.
Other failures match [`connect`](#connect). Every failure closes `tcp`.

### `accept_until`

Complete a server handshake within the remaining time.

`fn accept_until(config: &Server, tcp: net::TcpStream, deadline: io::Deadline) -> Result<Stream, TlsError>`

**Args**
- `config` — Borrow the server identity for this connection.
- `tcp` — Connected TCP stream to consume. The listener stays open.
- `deadline` — Latest time to complete the handshake. To include the
  wait for a client, pass this value to
  [`net::accept_until`](../net/README.md#accept_until) first.

**Returns** — `Ok(stream)` after the server verifies the client's
`Finished` message. The stream starts without a deadline.

**Errors** — `Io(io::IoError::TimedOut)` if the deadline expires.
Other failures match [`accept`](#accept). Every failure closes `tcp`.

### `set_deadline`

Set or clear the deadline for socket I/O on an established TLS stream.

`fn set_deadline(stream: &mut Stream, deadline: io::Deadline) -> void`

**Args**
- `stream` — Exclusive borrow of the connection to update.
- `deadline` — Absolute deadline for all subsequent socket reads and
  writes, including writes during shutdown. Use `io::no_deadline()`
  to clear it.

**Returns** — `()`. The call performs no I/O. The deadline stays in
effect until you replace it. A read can still return plaintext that
Botan has already buffered.

**Errors** — A later socket operation that times out returns
`Io(io::IoError::TimedOut)`. Discard the stream because part of a TLS
record may already have crossed the socket. Changing the deadline
cannot restore a failed stream.

**Example — apply one deadline to the entire response**

```text
tls::set_deadline(&mut stream, io::deadline_after_ms(5000));
let response = http::read_response(&mut reader, "GET",
    |dst: &mut [u8]| with (s = &mut stream) { tls::read(&mut *s, dst) });
```

[Quick lookup](#quick-lookup)

## Transfer a slice

Each transfer counts application bytes. A read can split a write or combine
several writes. Define message boundaries with a length, a delimiter or a
protocol such as [HTTP](../http/README.md).

### `read`

Read pending plaintext or wait for application data or a close alert.

`fn read(stream: &mut Stream, dst: &mut [u8]) -> Result<usize, TlsError>`

**Args**
- `stream` — Exclusive borrow of the connection to read. You can continue
  reading after [`shutdown_write`](#shutdown_write).
- `dst` — Nonempty writable byte slice. Its length limits the transfer.

**Returns** — `Ok(n)` with the received bytes in `dst[..n]`. The remaining
bytes stay unchanged. A short read is valid. `Ok(0)` means the peer sent
`close_notify` and you have read all pending bytes. You can still send a reply
if the local write direction remains open.

**Errors** — `Io(io::IoError::EmptyBuffer)` leaves the stream usable.
`Truncated`, `Protocol` and transport errors make the stream unusable.
A later read returns `Closed`. Discard incomplete messages.

### `read_exact`

Repeat reads until the destination is full.

`fn read_exact(stream: &mut Stream, dst: &mut [u8]) -> Result<void, TlsError>`

**Args**
- `stream` — Exclusive borrow of the connection to read.
- `dst` — Writable slice whose length specifies the required byte count.

**Returns** — `Ok(())` after filling `dst`. An empty slice succeeds
immediately without reading the stream.

**Errors** — `Io(io::IoError::UnexpectedEof)` if the peer sent `close_notify`
before the requested bytes arrived. The write direction can remain open.
Other failures propagate from [`read`](#read), including `Truncated` for a
TCP EOF without the alert. On failure, the buffer can contain a partial
message. The error carries no byte count.

### `write_all`

Encrypt the entire input and write the resulting records to TCP.

`fn write_all(stream: &mut Stream, src: &[u8]) -> Result<void, TlsError>`

**Args**
- `stream` — Exclusive borrow of a stream with its write direction open.
- `src` — Application bytes to send in order. An empty slice sends no record.

**Returns** — `Ok(())` after the local socket accepts all records. The
return value gives no confirmation that the peer processed the bytes.

**Errors** — `Closed` after a previous failure or local write shutdown,
even for empty input. After a successful shutdown, reads remain available.
`Protocol` or `Io(error)` makes the stream unusable. The peer can receive
a prefix of the input before a failure. The error carries no byte count.

[Quick lookup](#quick-lookup)

## Stream cleanup

TLS 1.3 lets each endpoint finish sending independently. See
[RFC 8446, section 6.1](https://www.rfc-editor.org/rfc/rfc8446.html#section-6.1).

### `shutdown_write`

Send the TLS `close_notify` alert and keep the receive direction available.

`fn shutdown_write(stream: &mut Stream) -> Result<void, TlsError>`

**Args**
- `stream` — Exclusive borrow of the connection whose outgoing application
  data is complete.

**Returns** — `Ok(())` after sending the alert. Repeating the call succeeds
without a second alert. You retain the stream and can read a reply. Later
[`write_all`](#write_all) calls return `Closed`.

**Errors** — `Closed` if a previous operation made the stream unusable.
`Protocol` or `Io(error)` if the alert fails. Discard the stream after
either failure.

### `close`

Finish sending and release the connection without waiting for a peer alert.

`fn close(@stream: Stream) -> Result<void, TlsError>`

**Args**
- `stream` — Owned connection to consume with `move stream`. End all borrows
  first. If EOF delimits the response, call [`read`](#read) until `Ok(0)`
  before closing to verify that the peer sent a close alert.

**Returns** — `Ok(())` after sending `close_notify` if necessary and closing
TCP. The call discards unread data.

**Errors** — A shutdown failure propagates from [`shutdown_write`](#shutdown_write).
A socket close failure returns `Io(error)`. The call consumes the stream and
releases its resources even on failure.

[Quick lookup](#quick-lookup)

## Diagnostics

### `TlsError` enum

Identify the reason for a failed configuration, handshake or transfer.
The error implements `Copy`, `Send` and `Sync`. It owns no stream or credential.

| Variant | Meaning | Caller action |
| --- | --- | --- |
| `Io(io::IoError)` | An [I/O operation](../io/README.md#ioerror-enum) failed, a deadline expired, the read buffer was empty or an exact read ended early. | Retry `EmptyBuffer` with space. Treat `UnexpectedEof` as an incomplete message. Discard a stream after `TimedOut` or a transport failure. |
| `InvalidConfig` | The trust store, server credentials, protocol list, DNS name or channel initialization failed. | Check the configuration and name before opening another connection. |
| `Certificate` | The client rejected the server certificate during verification. | Check trust anchors, intermediate certificates, dates and the expected name. |
| `Protocol` | The handshake or record operation failed, or the peer sent a fatal alert. | Discard the connection. |
| `Truncated` | TCP reached EOF without a TLS close alert. | Discard the stream and any incomplete message. |
| `Closed` | The stream failed earlier, or a write followed local shutdown. | Only the successful write shutdown permits further reads. |

## HTTPS example

Run the [HTTPS example](../../examples/https_digest.lang) from the repository
root. Its client and server exchange two messages over one TLS connection.

```sh
some-lang run --manifest-path examples/some.toml --entry https-digest
```

The example uses a public test key and a test CA. Never install this CA in a
system trust store or use the key for another service.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Networking and databases](../../skills/some-lang/references/14-services.md)
