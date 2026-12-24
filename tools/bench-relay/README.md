# TCP relay benchmark

Measure application throughput through a bidirectional TCP relay on
`127.0.0.1`. The Go [load generator](load/main.go) runs both endpoints.
The endpoints establish TLS 1.3 through the relay and verify the server
certificate with an in-memory trust store. The relay forwards ciphertext.
This exercises some-lang tasks, [`/net`](../../std/net/README.md) and
[`/io`](../../std/io/README.md). The endpoints handle all TLS operations.
See the [Apple M2 Pro measurements](RESULTS.md) for one complete run.

## Run the benchmark

Install the [native compiler toolchain](../../docs/cli.md#toolchain),
Go 1.25 or later and Python 3.11 or later. Run the following command from
the repository root on macOS or Linux.

```sh
python3 tools/bench-relay/run.py > relay.csv
```

The runner builds the selected programs under `target/`. Each sample
starts fresh processes. The runner shuffles the order in each round
with a fixed seed. It prints medians to standard error and writes one
CSV row per sample to standard output.

| Case | Work per connection | Primary metric |
| --- | --- | --- |
| `stream` | Send 16 KiB blocks over TLS. Allow up to 16 outstanding blocks. | Gbit/s at the server |
| `echo` | Send 1 KiB over TLS. Wait for the full echo before the next request. | Completed round trips per second |
| `tiny` | Repeat the echo test with 64-byte messages. | Completed round trips per second |
| `tcp` | Repeat the stream test over plain TCP. | Gbit/s at the server |

The default run tests `stream` and `echo` at 1, 16 and 128 connections.
Each case uses three rounds. The one-second warm-up starts after setup
and all TLS handshakes. Each sample then counts completions for three
seconds. The receiver checks every byte and the sequence number. Both
endpoints finish outstanding transfers before the runner checks the
final counts and exit codes.

The `blocks_s` column gives the aggregate completion rate. The `gbps`
column counts each completed payload once, including for an echo.
It excludes headers and the return copy. The `active` column counts
connections with at least one completion in the timed interval.
The `direct` control connects the same endpoints without a relay.
All processes share the host CPU and loopback interface.

## Compare configurations

Compare small TLS messages across worker counts. Python runs once per
round with one event loop. Each other relay runs once per worker count.

```sh
python3 tools/bench-relay/run.py --relays some-lang go rust python \
  --cases tiny echo --connections 128 --workers 1 2 4 8 > small.csv
```

To compare two revisions, save the first relay before rebuilding. Run
the next command after the first benchmark.

```sh
cp target/bench-relay/some-relay target/relay-baseline
```

Run the comparison from the second revision. The runner interleaves
the baseline and the current relay.

```sh
python3 tools/bench-relay/run.py --relays some-lang --baseline target/relay-baseline > compare.csv
```

Run the plain TCP control at 128 connections.

```sh
python3 tools/bench-relay/run.py --cases tcp --connections 128 > tcp.csv
```

Test 1,024 concurrent TLS clients. Each endpoint pair uses two socket
descriptors in the load generator. Each relay needs two more per pair.
Check the per-process file limit with `ulimit -n` before this run.

```sh
python3 tools/bench-relay/run.py --cases echo --connections 1024 > many.csv
```

Compare some-lang worker counts and print scheduler counters for each
process. The counters include setup, warm-up and shutdown.

```sh
SOME_SCHEDULER_STATS=1 python3 tools/bench-relay/run.py \
  --relays some-lang --workers 1 2 4 --connections 128 > workers.csv
```

Each relay reuses a 32 KiB buffer per direction. The default worker
setting is 2. It controls the task pool or Go parallelism. The operating
system and runtimes can use additional threads. Python uses one event
loop. The separate load generator uses `GOMAXPROCS=6`.

| Relay | Implementation | Worker setting |
| --- | --- | --- |
| [some-lang](relay.lang) | Native `-O2`, scoped tasks and `io::copy` | `SOME_WORKERS` |
| [Go](relay.go) | Goroutines and `io.CopyBuffer` with user-space copies | `GOMAXPROCS` |
| [Rust](relay.rs) | Release build with Tokio and `copy_bidirectional_with_sizes` | `TOKIO_WORKER_THREADS` |
| [Python](relay.py) | `asyncio` with nonblocking sockets and `sock_recv_into` | Fixed at 1 |

## Measure task handoffs without sockets

Build the [event handoff program](handoff.lang) after the relay benchmark.

```sh
target/release/some-lang build tools/bench-relay/handoff.lang -O2 -o target/handoff
```

Run 128 task pairs with 4,096 event signals per pair.

```sh
SOME_WORKERS=2 SOME_SCHEDULER_STATS=1 target/handoff 128 4096
```

The program prints the number of signals and elapsed nanoseconds.
The interval includes task creation, waiting, signaling and joining.
The program allocates the events before the interval. Divide the
`event_parks` counter by the elapsed seconds to estimate actual
suspensions per second. Some waits can complete immediately.
