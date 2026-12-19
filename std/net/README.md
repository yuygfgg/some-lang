# Networking with `/net`

Use `import /net as net;` for IPv4 and IPv6 on macOS and x86-64 Linux.
A native build compiles the socket shim with CMake. Pending operations
can park the current task. Socket failures use [`io::IoError`](../io/README.md#ioerror-enum).

Use [`/tls`](../tls/README.md) to secure a connected TCP stream.
Use [`/http`](../http/README.md) to exchange HTTP/1.1 messages over
TCP or TLS. The [HTTPS example](../../examples/https_digest.lang)
shows both endpoints on a single loopback connection.

## Quick lookup

| Topic | Reference |
| --- | --- |
| [IP addresses](#ip-addresses) | [`SocketAddr`](#socketaddr-struct) · [`address`](#address) · [`port`](#port) · [`write_ip`](#write_ip) · [`local_addr`](#local_addr) · [`peer_addr`](#peer_addr) |
| [Resolve a host name](#resolve-a-host-name) | [`resolve`](#resolve) · [`ResolveError`](#resolveerror-enum) · [`connect_host`](#connect_host) · [`ConnectError`](#connecterror-enum) |
| [TCP streams](#tcp-streams) | [`TcpListener`](#tcplistener-struct) · [`TcpStream`](#tcpstream-struct) · [`listen`](#listen) · [`connect`](#connect) · [`connect_until`](#connect_until) · [`accept`](#accept) · [`accept_until`](#accept_until) · [`descriptor`](#descriptor) · [`shutdown_write`](#shutdown_write) |
| [UDP datagrams](#udp-datagrams) | [`UdpSocket`](#udpsocket-struct) · [`Datagram`](#datagram-struct) · [`udp_bind`](#udp_bind) · [`send_to`](#send_to) · [`recv_from`](#recv_from) |
| [Socket cleanup](#socket-cleanup) | [`close`](#close) |

[Format an address](#write_ip) · [TCP example](../../examples/tcp_notes.lang) · [Standard library](../README.md) · [Networking and databases](../../skills/some-lang/references/14-services.md)

## IP addresses

| Call | Address returned | When to use it |
| --- | --- | --- |
| [`address`](#address) | The IP and port supplied by the caller | Before binding or connecting |
| [`resolve`](#resolve) | All addresses for a host name and port | Before trying candidates individually |
| [`local_addr`](#local_addr) | The address the OS assigned locally | After binding with port zero |
| [`peer_addr`](#peer_addr) | The remote TCP endpoint | After `accept` or `connect` |
| [`recv_from`](#recv_from) | The UDP sender in `packet.peer` | When replying to a packet |

### `SocketAddr` struct

An IPv4 or IPv6 address with a port. Obtain one from `address`, `resolve`, a socket query or
`Datagram.peer`. The value is independent of the socket.

### `address`

Parse an IP literal and attach a port without DNS lookup.

`fn address(ip: &[u8], port: u16) -> Result<SocketAddr, io::IoError>`

**Args**
- `ip` — Nonempty numeric IPv4 or IPv6 text. Omit brackets, port and terminating zero.
- `port` — Port in host order. Pass zero to a bind operation for a system-assigned port.

**Returns** — `Ok(addr)` containing the address family, numeric IP and port.

**Errors** — `Os(EINVAL)` for malformed text, embedded zeros or a host name. Other system
failures carry their positive error number.

### `port`

Read the port from an address.

`fn port(addr: &SocketAddr) -> u16`

**Args**
- `addr` — Local, peer or manually constructed address.

**Returns** — A `u16` in host order. For an ephemeral port, first obtain the bound address
with `local_addr`.

### `write_ip`

Format only the numeric IP into caller storage.

`fn write_ip(addr: &SocketAddr, dst: &mut [u8]) -> Result<usize, io::IoError>`

**Args**
- `addr` — Address whose IP to format. An IPv6 scope ID can add a `%` suffix.
- `dst` — Writable byte buffer. Allow 56 bytes for an IPv6 literal with a numeric scope.

**Returns** — `Ok(n)` with the text in `dst[..n]`. The output has no terminating zero or port.

**Errors** — `Os(ENOSPC)` if the entire text does not fit. No partial address is copied.

**Example — print an address without opening a connection**

```some-lang
import /fmt as fmt;
import /net as net;
import /io as io;
import /unwrap;

fn show() -> Result<void, io::IoError> {
    let addr = net::address("127.0.0.1", 8080)?;
    let @buf: [u8; 16] = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];
    let n = net::write_ip(&addr, &mut buf[..])?;
    @(fmt::println) { "{}:{}", &buf[..n], net::port(&addr) };
    Result::Ok(())
}

fn main() -> void {
    show().unwrap();
}
```

```output
127.0.0.1:8080
```

### `local_addr`

Read the address assigned to a socket.

`interface<T> fn local_addr(socket: &T) -> Result<SocketAddr, io::IoError>`

**Args**
- `socket` — Borrow a `TcpListener`, `TcpStream` or `UdpSocket`.

**Returns** — `Ok(addr)` with the current local IP and bound port, including a port selected
by the OS.

**Errors** — `Os(code)` if the system cannot query the socket.

### `peer_addr`

Read the other endpoint of a TCP connection.

`fn peer_addr(stream: &TcpStream) -> Result<SocketAddr, io::IoError>`

**Args**
- `stream` — The connected stream to inspect.

**Returns** — `Ok(addr)` with the remote IP and port. A UDP sender appears in
`Datagram.peer` instead.

**Errors** — `Os(code)` if the peer query fails.

## Resolve a host name

### `ResolveError` enum

Classify a failed system name lookup.

`enum ResolveError { InvalidName, NotFound, Temporary, Failed, Os(i32) }`

**Variants**
- `InvalidName` — The input is empty, contains a zero byte or does not
  fit in the resolver's `NI_MAXHOST` buffer.
- `NotFound` — The resolver found no usable IPv4 or IPv6 address.
- `Temporary` — The system reported a temporary lookup failure.
- `Failed` — Another resolver failure occurred.
- `Os(i32)` — A system error with a positive errno.

### `resolve`

Resolve a host name or numeric IP to an ordered list of socket addresses.

`fn resolve(host: &[u8], port: u16) -> Result<Array<SocketAddr>, ResolveError>`

**Args**
- `host` — A host name or numeric IPv4 or IPv6 address. Omit brackets,
  port, scheme and terminating zero.
- `port` — Port in host order to attach to each address.

**Returns** — A nonempty owned array of IPv4 and IPv6 addresses in the
order returned by the system resolver. The resolver uses the machine's
name service configuration, which can include local host files and DNS.

**Errors** — [`ResolveError`](#resolveerror-enum) for invalid input, a
missing name or a system failure. Lookup blocks the calling worker.
An I/O deadline or a cancellation request cannot interrupt the lookup.
Use [`address`](#address) to accept only numeric input.

**Example — check the port on all local addresses**

```some-lang
import /fmt as fmt;
import /net as net;
import /unwrap;

fn main() -> void {
    let results = net::resolve("localhost", 8080).unwrap();
    for (addr in &results[..]) {
        if (net::port(addr) != 8080) { abort(); }
    }
    @(fmt::println) { "resolved" };
}
```

```output
resolved
```

### `ConnectError` enum

Identify the phase that failed when connecting by name.

`enum ConnectError { Resolve(ResolveError), Connect(io::IoError) }`

**Variants**
- `Resolve(ResolveError)` — Address lookup failed before any connection attempt.
- `Connect(io::IoError)` — All addresses failed. The payload is the last connection error.

### `connect_host`

Resolve a host and connect to the first address that accepts a TCP connection.

`fn connect_host(host: &[u8], port: u16) -> Result<TcpStream, ConnectError>`

**Args**
- `host` — The host name or numeric IP accepted by [`resolve`](#resolve).
- `port` — Remote TCP port in host order.

**Returns** — One owned TCP stream. The call tries candidates in order
and closes each failed socket before the next attempt. The lookup blocks
the worker. A pending TCP connection can park the task. To limit the
connection attempts, call [`connect_until`](#connect_until) on the
results of `resolve` with a shared deadline.

**Errors** — [`ConnectError`](#connecterror-enum) if lookup fails or no
candidate accepts the connection.

**Example — connect by name to a local listener**

```some-lang
import /fmt as fmt;
import /io as io;
import /net as net;
import /unwrap;

fn main() -> void {
    let addr = net::address("127.0.0.1", 0).unwrap();
    let listener = net::listen(&addr).unwrap();
    let local = net::local_addr(&listener).unwrap();
    let client = net::connect_host("localhost", net::port(&local)).unwrap();
    let server = net::accept(&listener).unwrap();
    io::write_all(net::descriptor(&client), "ok").unwrap();
    let @buf: [u8; 2] = [0, 0];
    io::read_exact(net::descriptor(&server), &mut buf[..]).unwrap();
    @(fmt::println) { &buf[..] };
}
```

```output
ok
```

[Quick lookup](#quick-lookup)

## TCP streams

A server calls [`listen`](#listen) once and [`accept`](#accept) per client.
A client calls [`connect`](#connect). Both sides can pass [`descriptor`](#descriptor)
to [`/io`](../io/README.md#transfer-a-slice).

By default, these operations wait without a local time limit.
Pass an [`io::Deadline`](../io/README.md#deadline-struct) to
[`connect_until`](#connect_until) or [`accept_until`](#accept_until)
to limit connection setup. Use [`io::with_deadline`](../io/README.md#with_deadline)
to apply the same deadline or a new one to transfers.

### `TcpListener` struct

Own a listening socket. Each successful `accept` creates a separate stream. Dropping the
listener stops new accepts and leaves existing streams usable.

### `TcpStream` struct

Own one connected, bidirectional stream of bytes. Reads can split or combine application
messages. Define message boundaries in the application.

### `listen`

Bind a local TCP address and start listening.

`fn listen(addr: &SocketAddr) -> Result<TcpListener, io::IoError>`

**Args**
- `addr` — The requested local endpoint. Use port zero for automatic assignment.

**Returns** — `Ok(listener)` ready for repeated `accept` calls.

**Errors** — `Os(code)` on socket setup, bind or listen failure, for example when the port
is in use.

### `connect`

Establish an outbound TCP connection.

`fn connect(addr: &SocketAddr) -> Result<TcpStream, io::IoError>`

**Args**
- `addr` — Remote numeric endpoint of the listening service.

**Returns** — `Ok(stream)` after connection establishment. A pending connection waits for
writability and checks the completion status.

**Errors** — `Os(code)` for creation, readiness or connection failure, including refusal.

### `connect_until`

Open a TCP connection with a time limit on the wait for completion.

`fn connect_until(addr: &SocketAddr, deadline: io::Deadline) -> Result<TcpStream, io::IoError>`

**Args**
- `addr` — Remote numeric endpoint.
- `deadline` — Time limit from [`io::deadline_after_ms`](../io/README.md#deadline_after_ms).
  Pass `io::no_deadline()` for the behavior of [`connect`](#connect).

**Returns** — `Ok(stream)` after connection establishment. The stream has
no deadline for subsequent reads and writes.

**Errors** — `TimedOut` for an expired deadline or a wait that reaches the
deadline. `Os(code)` for a socket, wait or connection error. The call
releases the local socket on failure.

### `accept`

Wait for one incoming TCP connection.

`fn accept(listener: &TcpListener) -> Result<TcpStream, io::IoError>`

**Args**
- `listener` — The listener to keep open for subsequent clients.

**Returns** — `Ok(stream)` for one client. Use `peer_addr` to identify the client. The call
retries after temporary unavailability.

**Errors** — `Os(code)` for a failed wait or accept.

### `accept_until`

Wait for one client up to a specified deadline.

`fn accept_until(listener: &TcpListener, deadline: io::Deadline) -> Result<TcpStream, io::IoError>`

**Args**
- `listener` — The open listener. The caller retains ownership.
- `deadline` — Time limit shared by all retries. Pass
  [`io::no_deadline()`](../io/README.md#no_deadline) for the behavior
  of [`accept`](#accept).

**Returns** — `Ok(stream)` for one incoming connection. The accepted
stream has no deadline for subsequent transfers.

**Errors** — `TimedOut` if the deadline has passed or expires while
waiting. An expired call leaves queued connections available.
`Os(code)` reports a failed wait or accept. The listener stays open.

**Example — share one deadline across connection setup and transfers**

This program opens a temporary listener on the local loopback interface.
The client sends two bytes. Both endpoints use the same five-second limit.

```some-lang
import /fmt as fmt;
import /io as io;
import /net as net;
import /unwrap;

fn exchange() -> Result<void, io::IoError> {
    let local = net::address("127.0.0.1", 0)?;
    let listener = net::listen(&local)?;
    let addr = net::local_addr(&listener)?;
    let deadline = io::deadline_after_ms(5000);
    let client = net::connect_until(&addr, deadline)?;
    let server = net::accept_until(&listener, deadline)?;
    let writer = io::with_deadline(net::descriptor(&client), deadline);
    let reader = io::with_deadline(net::descriptor(&server), deadline);
    io::write_all(writer, "OK")?;
    let @buf: [u8; 2] = [0, 0];
    io::read_exact(reader, &mut buf[..])?;
    @(fmt::println) { &buf[..] };
    Result::Ok(())
}

fn main() -> void {
    exchange().unwrap();
}
```

```output
OK
```

### `descriptor`

Borrow a stream for [`/io`](../io/README.md) transfers.

`fn descriptor(stream: &TcpStream) -> io::Fd`

**Args**
- `stream` — The connected stream to read or write.

**Returns** — A copyable `io::Fd` without a deadline. Every copy keeps
the stream borrowed. Use [`io::with_deadline`](../io/README.md#with_deadline)
to limit transfers. Use `io::read_exact` only when the required byte count
is known.

### `shutdown_write`

Finish sending while continuing to receive.

`fn shutdown_write(stream: &TcpStream) -> Result<void, io::IoError>`

**Args**
- `stream` — The stream whose outgoing direction to close.

**Returns** — `Ok(())` after shutdown. The peer can read queued data before observing EOF.
The caller retains the stream.

**Errors** — `Os(code)` if shutdown fails.

## UDP datagrams

### `UdpSocket` struct

Own a bound datagram socket. Each send chooses a peer. Each receive identifies the sender.
Delivery, order and uniqueness are not guaranteed.

### `Datagram` struct

Describe the packet just received. The caller owns the actual bytes in the destination buffer.

**Fields**
- `size: usize` — Number of copied bytes, possibly zero. A full buffer can indicate truncation.
- `peer: SocketAddr` — The sender address and port to use for a reply.

### `udp_bind`

Bind a socket for datagram traffic.

`fn udp_bind(addr: &SocketAddr) -> Result<UdpSocket, io::IoError>`

**Args**
- `addr` — Requested local IP and port. Zero requests an available port.

**Returns** — `Ok(socket)` for sending and receiving datagrams.

**Errors** — `Os(code)` on socket creation, configuration or bind failure.

### `send_to`

Submit one UDP datagram, retrying after temporary unavailability.

`fn send_to(socket: &UdpSocket, src: &[u8], peer: &SocketAddr) -> Result<usize, io::IoError>`

**Args**
- `socket` — The bound sending socket.
- `src` — Complete payload of one packet. An empty slice sends an empty datagram.
- `peer` — Destination IP and port.

**Returns** — `Ok(n)` with the byte count accepted by the local system. This gives no
delivery confirmation.

**Errors** — `Os(code)` if the wait or send fails, for example when the payload is too large.

### `recv_from`

Wait for and consume one UDP datagram.

`fn recv_from(socket: &UdpSocket, dst: &mut [u8]) -> Result<Datagram, io::IoError>`

**Args**
- `socket` — The bound receiving socket.
- `dst` — Writable space for this packet. An undersized buffer discards the excess bytes.

**Returns** — `Ok(packet)`. Read `dst[..packet.size]` and reply to `packet.peer`. A size of
zero is valid, including with an empty buffer.

**Errors** — `Os(code)` if the readiness wait or receive fails.

## Socket cleanup

### `close`

Consume a socket and check the operating system close result.

`interface<T> fn close(socket: T) -> Result<void, io::IoError>`

**Args**
- `socket` — An owned listener, stream or datagram socket. Release any borrowed descriptors
  first.

**Returns** — `Ok(())` on successful close. Implicit scope cleanup performs the close
without reporting a result.

**Errors** — `Err(io::IoError::Os(code))` on failure. The owner has been consumed even on
this path.

[Quick lookup](#quick-lookup) · [Standard library](../README.md) · [Networking and databases](../../skills/some-lang/references/14-services.md)
