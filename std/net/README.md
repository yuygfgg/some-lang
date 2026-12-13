# Networking with `/net`

The standard library provides TCP streams and UDP datagrams through `/net` on macOS and x86-64 Linux. Both protocols support IPv4 and IPv6. A native build compiles the socket shim with CMake when the program imports `/net`.

## Addresses

This example parses a numeric address and writes its IP text and port.
It runs without opening a connection.

```some-lang
import /net as net;
import /io as io;

fn show() -> Result<void, io::IoError> {
    let addr = net::address("127.0.0.1", 8080)?;
    let @buf: [u8; 16] = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];
    let n = net::write_ip(&addr, &mut buf[..])?;
    print(&buf[..n]);
    print(":");
    print_i64(net::port(&addr) as i64);
    print("\n");
    Result::Ok(())
}

fn main() -> void {
    match (show()) {
        Result::Ok(()) => {},
        Result::Err(_) => abort(),
    }
}
```

```output
127.0.0.1:8080
```

Socket operations return `Result` with [`io::IoError`](../io/README.md#errors). An OS error contains the platform's positive `errno` value.

`net::address(ip, port)` accepts a numeric IP literal and a `u16` port. For example, use `"127.0.0.1"` or `"::1"` for loopback. Use port zero when binding to let the OS select a port.

`net::local_addr(&socket)` returns the bound address. `net::peer_addr(&stream)` returns the remote TCP address. `net::port(&addr)` reads the port. `net::write_ip(&addr, dst)` writes the IP text and returns its byte count. A short buffer gives `ENOSPC`.

## TCP

1. Call `net::listen(&addr)` to create a listener.
2. Call `net::connect(&addr)` from the client.
3. Call `net::accept(&listener)` to receive a connected stream.
4. Use `net::descriptor(&stream)` with `io::read`, `io::read_exact`, or `io::write_all`.

A TCP read can return part of a message. `net::shutdown_write(&stream)` ends the outgoing byte stream and keeps the incoming stream open. A read into a nonempty buffer returns zero at EOF.

## UDP

`net::udp_bind(&addr)` creates a socket. `net::send_to(&socket, data, &peer)` sends one datagram. `net::recv_from(&socket, dst)` consumes one datagram and returns its sender in `peer` and its copied byte count in `size`. An empty datagram returns zero. If the datagram exceeds the buffer, the kernel discards the remaining bytes.

A pending network operation suspends the current task. Other tasks can use the same worker. Each socket closes at scope exit. Call `net::close(move socket)` to check the close result. A borrowed TCP descriptor keeps its stream alive.

The [TCP notes example](../../examples/tcp_notes.lang) stores one client message with the [SQLite package](../../packages/sqlite/README.md).

[Standard library](../README.md) · [Networking and databases](../../skills/some-lang/references/13-services.md)
