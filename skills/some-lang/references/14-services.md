# 14 Networking and Databases

When the sensor is on another computer, the server must receive readings over the network. Suppose the client sends reading 42; the server should store it in a database and, after a successful write, return a confirmation to the client.

This chapter divides the process into two independently verifiable parts. The first transmits readings over TCP, with the client and server running in two tasks of the same program. The second writes readings to a SQLite database. The final combined exercise integrates the two examples into a complete service.

This chapter requires CMake 3.20 or later, Clang, and a C/C++ toolchain. The first example uses only the local loopback address. The standard library includes both `/net` and `/sqlite`.

## 14.1 TCP Byte Streams and Message Boundaries

When the sender writes `"42"`, the receiver's first read may obtain only `"4"`. Because `"4"` is itself a valid integer, the receiver cannot determine whether the reading is complete from whether parsing succeeds.

TCP transmits bytes in order. A single write may be read back in multiple reads, and multiple writes may be returned in a single read. The two communicating sides must therefore agree on message boundaries. Chapter 8 separated readings with newlines; this example uses a fixed-length protocol in which each request occupies two bytes and each response occupies one byte. Under this convention, `"42"` and `"-3"` can be transmitted, but `"100"` cannot.

```text
client                                      server
connect to listening address  ───────────→  accept connection
write two bytes 42            ───────────→  read both bytes, try to parse
read one byte                 ←───────────  valid: Y, invalid: N
```

### Establishing Connections and Assigning Tasks

`run` first creates a listener with port 0, letting the operating system choose an available port. It then obtains the actual listening address through `local_addr` for the client in the same program to connect to. After `connect` and `accept` complete, `client` and `stream` represent the two endpoints of the same connection.

The first I/O operation in `serve` waits for the client to send two bytes. If `serve` were called first in the current task, the program could not proceed to `exchange`, which is responsible for sending the request. After placing `serve` in a child task, the parent can still perform the client's send operations while the server waits for data.

Save the program as `main.lang` and run `some-lang run main.lang`.

```some-lang
import /io as io;
import /net as net;
import /unwrap;

fn serve(stream: net::TcpStream) -> Result<void, io::IoError> {
    let fd = net::descriptor(&stream);
    let @request: [u8; 2] = [0, 0];
    io::read_exact(fd, &mut request[..])?;
    match (parse_i64(&request[..])) {
        Result::Ok(_) => io::write_all(fd, "Y"),
        Result::Err(_) => io::write_all(fd, "N"),
    }
}

fn exchange(stream: net::TcpStream) -> Result<u8, io::IoError> {
    let fd = net::descriptor(&stream);
    io::write_all(fd, "42")?;
    let @answer: [u8; 1] = [0];
    io::read_exact(fd, &mut answer[..])?;
    Result::Ok(answer[0])
}

fn run() -> Result<void, io::IoError> {
    let addr = net::address("127.0.0.1", 0)?;
    let listener = net::listen(&addr)?;
    let bound = net::local_addr(&listener)?;
    let client = net::connect(&bound)?;
    let stream = net::accept(&listener)?;
    let server = spawn(|| with (s = move stream) serve(move s));
    let answer = exchange(move client);
    join(move server)?;
    let byte = answer?;
    io::write_all(io::stdout(), &[byte, 10])
}

fn main() -> void {
    run().unwrap();
}
```

```output
Y
```

Change the client's data to `"x!"`; the server can still read both bytes, then parsing fails and it returns `N`. If only `"4"` is sent, the server keeps waiting for the second byte while the client waits for a response. Neither side sends more data, and the program may block indefinitely.

If the client shuts down the write direction of the connection after sending `"4"`, the server can determine that no more data will arrive. `read_exact` then encounters end-of-stream before reading two bytes and returns `UnexpectedEof`. The former error occurs while parsing a complete message, whereas the latter occurs while reading the message, before the parsing function runs.

### Message Length, Connection Close, and Error Propagation

When designing request and response protocols, consider message length, connection ownership, and task exit order together.

1. Fixed-length messages can be received with `read_exact` and sent with `write_all`. Variable-length messages can send the length first and then the contents. The receiver should check a length limit before allocating memory. If EOF marks the end of a request, the sender can call `net::shutdown_write(&stream)?;` after writing and can still read the response afterward.
2. `serve` and `exchange` each own one end of the connection. If either function returns early because of an error, the file descriptor it holds is released when its scope ends. If an outer scope still retains the stream, the peer may continue waiting. `Fd` borrows the stream, so a function cannot return a descriptor obtained from a local stream.
3. The parent saves the client's returned `Result` first and propagates the error only after the server task ends. Each connection in the example handles only one message. For several connections, move each accepted stream into a child. Collect the handles with `task::join_all` or use [`task::scope`](../../../std/task/README.md#scope) to wait for the group.

`net::address(ip, port)` accepts numeric IPv4 or IPv6 addresses and a `u16` port number. For a host name, use [`net::resolve`](../../../std/net/README.md#resolve) to obtain candidate addresses or [`net::connect_host`](../../../std/net/README.md#connect_host) to try them in order. Name lookup occupies the calling worker. Endpoint information can be inspected through `net::port(&bound)`, `net::peer_addr(&stream)?`, or `net::write_ip(&addr, dst)?`. To handle errors during close, call `net::close(move socket)` explicitly.

### UDP Datagram Boundaries

If the sender sends `"4"` and `"2"` as two separate UDP datagrams, the receiver receives them separately once both arrive. UDP preserves datagram boundaries, and each successful receive handles exactly one datagram. Applications must still account for lost, duplicated, and reordered datagrams.

Call `net::udp_bind(&addr)?` to create a socket and `net::send_to(&socket, bytes, &peer)?` to send one datagram. After executing `let packet = net::recv_from(&socket, &mut buf[..])?;`, only `&buf[..packet.size]` contains the received data, and the reply address is `&packet.peer`. Zero-length datagrams are also valid. If the receive buffer is too small, the excess portion is discarded.

## 14.2 Storing Readings with SQLite

After parsing a request, the server obtains an integer. To verify storage independently, the following program passes the station name `north` and reading 42 directly to `save`, temporarily omitting network communication.

Each call to `save` opens an in-memory database, creates an empty table, inserts one row, and returns the formatted text `north=42`. After the connection closes, the data in the in-memory database disappears. If a history of multiple requests must be retained, move the database opening and table creation outside the request loop. If records must survive a program restart, use a disk file instead.

Save this example as `main.lang`. Run `some-lang run main.lang`. The compiler builds the SQLite engine and C shim from the SDK.

### Connections, Prepared Statements, and Query Results

The function contains three objects with different lifetimes. `conn` represents the database connection, `stmt` represents a SQL statement prepared on that connection, and `text` stores the text extracted from the result row.

SQL `?1` and `?2` are parameter placeholders corresponding to the station name and reading, respectively. `prepare` first determines the structure of the SQL statement, and the binding functions then supply data. Therefore, even if the station name contains quotes, they are treated only as part of the station name. The `RETURNING` clause makes the insert statement return one result row at the same time.

`step` plays a role similar to `next` on the iterators in Chapter 5. The first call returns `Row`, at which point the result row can be read. The second call returns `Done`, indicating that the statement has finished executing. Both calls may fail, so both use `?` to return database errors to the caller.

```some-lang
import /fmt as fmt;
import /sqlite as db;

fn save(sensor: &[u8], n: i64) -> Result<Array<u8>, db::SqliteError> {
    let conn = db::open_memory()?;
    db::exec(&conn, "CREATE TABLE samples(name TEXT, reading INTEGER)")?;
    let stmt = db::prepare(&conn,
        "INSERT INTO samples VALUES (?1, ?2) RETURNING printf('%s=%d', name, reading)")?;
    db::bind_text(&stmt, 0, sensor)?;
    db::bind_i64(&stmt, 1, n)?;
    match (db::step(&stmt)?) {
        db::Step::Row => {},
        db::Step::Done => abort(),
    }
    let text = db::column_text(&stmt, 0)?;
    match (db::step(&stmt)?) {
        db::Step::Done => {},
        db::Step::Row => abort(),
    }
    db::finalize(move stmt)?;
    db::close(move conn)?;
    Result::Ok(move text)
}

fn main() -> void {
    let message = match (save("north", 42)) {
        Result::Ok(text) => move text,
        Result::Err(e) => db::error_message(&e),
    };
    @(fmt::println) { &message[..] };
}
```

```output
north=42
```

This library numbers both parameter indices and result column indices from 0, so `?1` corresponds to binding index 0. Columns can be read only in the `Step::Row` branch. This example inserts one record and expects exactly one returned row; any other row count means the program's assumption is wrong. For queries with an uncertain number of rows, match `Row` and `Done` in a loop.

`Statement` borrows `Connection`, so `finalize` must be called to release the statement before `close` closes the connection. The `Array<u8>` returned by `column_text` owns its storage and remains valid after the statement and connection are released. This lets the program send the result to the client after closing the database.

### Common Database Interfaces

| Need | Interface and convention |
| --- | --- |
| Open a persistent file | `db::open(path)?` or `db::open_with_mode(path, db::OpenMode::ReadOnly)?`. ReadWrite and ReadWriteCreate are also available |
| Execute and reuse | `exec` is suitable for fixed SQL; external data is supplied through `prepare` plus bind. `reset` restarts a statement while retaining existing bindings; `clear_bindings` sets parameters to NULL |
| Bind and read | `bind_i64`, `bind_f64`, `bind_text`, `bind_blob`, `bind_null`. Read with `column_i64`, `column_f64`, `column_text`, `column_blob`, `column_is_null`. Use `column_value` for dynamic columns to obtain a Value enum |
| Transactions | `db::with_transaction(&conn, body)` calls a function that receives a connection borrow and returns a Result. It commits on success and attempts to roll back on business or commit failure. The outer error is `SqliteTransactionError<E>` and must be handled explicitly |
| Errors and cleanup | `SqliteError.code` is numeric. Querying `last_error_message(&conn)` immediately after a failure provides connection context. `with_memory`, `with_open`, and `with_statement` distinguish operation errors from cleanup errors |

Database handles should remain in the task that created them. Ordinary blocking SQLite calls occupy a worker thread. When combining networking and database operations, let the service task establish its own database connection and pass only owned data between tasks.

### Query the most recent valid readings

Use `/sql` to build a typed query. A table declaration describes the columns
that the program expects. The macro keeps the record and adds a table
function. Here `Sample` provides the function `samples`. The expression
`s.reading >= 0` builds a SQL predicate because the left operand is a column. Use [`@(query)`](../../../std/sql/README.md#query)
only for `from … select` clauses.

```some-lang
import /fmt as fmt;
import /sql;
import /sqlite as db;
import /unwrap;

@(table)
struct Sample { id: i64; reading: i64; }

fn recent(conn: &db::Connection) -> Result<Option<f64>, db::SqliteError> {
    let last_two = samples(db::SQLite {})
        .where(|s| s.reading >= 0)
        .order_by_desc(|s| s.id)
        .take(2);
    let average = (move last_two).aggregate(|s| s.reading.avg());
    let row = (move average).fetch_optional(conn)?;
    Result::Ok(row.unwrap_or(Option::None))
}

fn run() -> Result<void, db::SqliteError> {
    let conn = db::open_memory()?;
    db::exec(&conn, "CREATE TABLE samples(id INTEGER PRIMARY KEY, reading INTEGER)")?;
    db::exec(&conn, "INSERT INTO samples VALUES (1,12),(2,-2),(3,7),(4,0)")?;
    match (recent(&conn)?) {
        Option::Some(n) => { @(fmt::println) { n }; },
        Option::None => { @(fmt::println) { "no valid readings" }; },
    }
    Result::Ok(())
}

fn main() -> void { run().unwrap(); }
```

```output
3.5
```

SQLite filters the readings before it selects two rows. The last two valid
readings are 0 and 7. Their average is 3.5. If the filter removes every row,
SQLite returns NULL for the average. The decoder maps NULL to `Option::None`.

Use `fetch_all` to collect rows in an array. Use `fetch` to read one row
at a time. The resulting cursor borrows the connection. Drop the cursor
before closing the connection. See the [query guide](../../../std/sql/README.md)
and [checked SQL](../../../std/sqlite/checked.md) for more examples.

## 14.3 Combined Exercise: Return a Confirmation After a Successful Write

Keep `main` and `run` from Section 14.1, and add the database import and `save` function from Section 14.2 to the same file. Modify the client and server so that the program satisfies the conventions in the table below.

| Client request | Server operation | Expected response |
| --- | --- | --- |
| `42` | Write reading 42 for north | `north=42` |
| `-3` | Write reading -3 for north | `north=-3` |
| `x!` | Reject the input without calling save | `invalid` |

### Step 1: Determine Response Boundaries

The response is now variable-length text. Each connection still handles only one request, so EOF can mark the end of the response. After sending, the server exits `serve` and releases the stream it owns. The client changes the `read_exact` for reading the response to `io::read_to_end` and supplies a non-empty writable buffer. `exchange`'s return type changes accordingly to `Result<Array<u8>, io::IoError>`.

In `run`, keep the order of waiting for the server first and propagating the client's error afterward. Change `let byte = answer?;` to `let receipt = answer?;`, output `&receipt[..]`, and then write a newline.

### Step 2: Distinguish Database Errors from I/O Errors

`save`'s error type is `db::SqliteError`, while `serve`'s error type is `io::IoError`, so `serve` cannot propagate `save`'s error directly with `?`. In the branch where parsing succeeds, convert database errors into response text, while still returning I/O errors from sending the response to the caller.

```text
match (save("north", n)) {
    Result::Ok(receipt) => io::write_all(fd, &receipt[..]),
    Result::Err(_) => io::write_all(fd, "storage error"),
}
```

### Step 3: Verify Behavior with an Incomplete Request

In addition to the three inputs in the table, verify the case where the request is too short. Have the client send only one byte and then explicitly shut down the write direction, and check whether the server can terminate. Even if reading the request fails, the parent must still call `join`. This test checks message-boundary conventions, connection close timing, and error-propagation order at the same time.

### Extended Exercise: Compute an Average Across Requests

Change the requirement to display the average of the two most recent valid measurements for each station. `mean` from Chapter 8 can read multiple lines in one run and return after obtaining two valid readings. Here each request contains only one number, so after the first request ends, the program must retain that reading for the corresponding station.

The service task can hold a database connection that stays open across requests. After each successful insert, query the station's two most recent valid records in measurement order. If only one record exists, use `Option::None` to indicate that no average is available yet.

Test the same station with the five readings from Chapter 1 in sequence. To satisfy the two-byte-per-request convention, send `"12"`, `"-2"`, `"07"`, `"00"`, and `"09"` in order. Negative numbers can still be stored in the database, but only non-negative readings are selected when computing the average. On receiving 7, the two most recent valid readings are 12 and 7, with an average of 9.5. After receiving 0, the two most recent valid readings become 7 and 0, with an average of 3.5.

## 14.4 Reuse a connection with HTTP

Closing the connection after each response forces the next request to
open a new connection. HTTP/1.1 can mark a message boundary with a byte
count. The next request can then use the same stream. The
[`/http` module](../../../std/http/README.md) computes this count from
the body when it encodes a POST request.

```some-lang
import /fmt as fmt;
import /http as http;
import /unwrap;

fn main() -> void {
    let wire = http::encode_request("POST", "/readings", "localhost", &[], "42").unwrap();
    let request = http::parse_request(&wire[..]).unwrap();
    @(fmt::println) { "{} received {}", &request.target[..], &request.body[..] };
}
```

```output
/readings received 42
```

For a live connection, create one `http::reader()` per incoming stream.
Keep the reader across calls. It retains bytes from the next message if a
read crosses a message boundary. The callback supplies bytes and can wait
for the socket. Set one [deadline](../../../std/io/README.md#io-deadlines)
before reading each request. Every short read uses the same time budget.

```text
let fd = io::with_deadline(net::descriptor(&stream), io::deadline_after_ms(5000));
let next = http::read_request(&mut reader, |dst: &mut [u8]| io::read(fd, dst));
```

With TLS, pass the connected TCP stream to `tls::accept` on the server
or `tls::connect` on the client. The client supplies the expected DNS
name even when it connected to a numeric address. Read and write through
the TLS stream from then on. Set a new deadline before the next transfer
or pass `io::no_deadline()` to clear the limit.

```text
tls::set_deadline(&mut stream, io::deadline_after_ms(5000));
let next = http::read_request(&mut reader,
    |dst: &mut [u8]| with (s = &mut stream) { tls::read(&mut *s, dst) });
```

The result separates HTTP errors from transport errors. `Ok(Some(request))`
contains a complete request. Check `request.keep_alive` before reading
another one. `Ok(None)` ends the loop. After a read error, discard the
reader and the connection.

The [HTTPS example](../../../examples/https_digest.lang) uses both ends
of a loopback connection. The server calculates a SHA-256 digest with
[`/crypto`](../../../std/crypto/README.md) and sends the 32 bytes in
the response. The client checks the negotiated protocol before it sends
the first request. It checks two responses on the same connection.
Session resumption can reduce the cost of opening another connection.
The example needs only one handshake, so it disables session caching.
[Set up Botan](../../../docs/cli.md#botan-for-crypto-and-tls) before
running the example.

### One Task per Connection

The [notes servers](../../../examples/web_notes/README.md) accept a stream
and move it into a child with [`spawn_in`](../../../std/prelude/builtins/README.md#spawn_in).
The child keeps one HTTP reader for the life of the connection. A client
can leave the connection open between requests. While the child waits for
the next request, the worker can accept a new client or resume another child.
The [accept loop](../../../examples/web_notes/server.lang) can also encounter
a backlog of clients. The scheduler checks for other ready tasks at calls
that can park, even when those calls find a connection immediately.

The parent keeps the listener and TLS configuration alive through
[`task::scope`](../../../std/task/README.md#scope). Each child releases
its stream after its last response. If the accept loop returns an error,
the scope waits for the remaining connections. Read and write deadlines
bound each socket wait.

[Previous chapter](13-projects.md) · [Next chapter · Program Proofs with Lean](15-proofs.md) · [Contents](../SKILL.md)
