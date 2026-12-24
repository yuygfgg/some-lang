# Loopback relay measurements on Apple M2 Pro

## Small messages and worker counts

This comparison tests batched I/O completions and socket retries on task workers. The
previous binary already used nonblocking socket transfers, per-worker
queues and the kqueue reactor. Both binaries used the same relay source
and native `-O2` builds. The older measurements further down this page
used an earlier baseline.

On 2026-12-24 the runner shuffled all configurations in each of three
rounds. Each sample used 128 established TLS 1.3 connections, a 0.4-second
warm-up and a 1.5-second timed interval. The load generator verified all
replies. The message tables give median completed round trips per second.
Scheduler statistics were off. The worker setting controls task workers,
Tokio workers or Go parallelism. The OS can schedule extra threads for
I/O. The load generator shared the Mac with the relay.

At 1 KiB, increasing the worker count from two to eight reduced the
previous relay rate by 45.9%. The current relay completed 80,595 and
80,587 round trips per second at those settings. Go and Rust lost 8.9%
and 5.5% respectively. At 64 bytes, the current relay lost 1.5% and the
previous relay lost 44.2%. These short loopback tests measure the whole
path. They do not establish a ranking for other machines or workloads.

### 1 KiB messages

| Workers | Previous | Current | Change | Go | Rust |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 74,767 | 74,649 | -0.2% | 59,880 | 65,113 |
| 2 | 76,513 | 80,595 | +5.3% | 87,589 | 89,229 |
| 4 | 50,281 | 84,082 | +67.2% | 84,721 | 84,387 |
| 8 | 41,409 | 80,587 | +94.6% | 79,820 | 84,325 |

Python completed 33,037 round trips per second on one event loop.

### 64-byte messages

| Workers | Previous | Current | Change | Go | Rust |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 75,917 | 75,395 | -0.7% | 63,200 | 67,786 |
| 2 | 78,733 | 81,787 | +3.9% | 90,169 | 91,275 |
| 4 | 51,459 | 85,038 | +65.3% | 85,311 | 87,646 |
| 8 | 43,895 | 80,551 | +83.5% | 81,709 | 85,877 |

Python completed 31,307 round trips per second on one event loop.

### Other loads

These separate runs compared the two some-lang binaries under the same
timing settings. The echo tests used two workers. The stream test used
128 connections and 16 KiB blocks.

| Workload | Workers | Previous | Current |
| --- | ---: | ---: | ---: |
| 1 connection, 1 KiB round trips/s | 2 | 18,662 | 21,255 |
| 1,024 connections, 1 KiB round trips/s | 2 | 72,654 | 78,790 |
| Stream (Gbit/s) | 1 | 24.12 | 24.06 |
| Stream (Gbit/s) | 2 | 22.20 | 22.46 |
| Stream (Gbit/s) | 4 | 22.43 | 21.61 |
| Stream (Gbit/s) | 8 | 22.90 | 22.29 |

## Earlier runtime comparison

On 2026-12-24, the updated relay delivered 22.16 Gbit/s at 128 TLS
connections. The original relay delivered 12.95 Gbit/s in the same
comparison. The updated relay also completed 2.70 times as many
1 KiB TLS round trips per second.

The [runner](README.md) interleaved binaries from `e36a95f` and the
updated runtime on the same Mac. Both used the same relay source,
native `-O2` builds, two workers and `SOME_SCHEDULER_STATS=1`.
Each cell shows the median of three two-second samples after a
0.5-second warm-up. The original four-language run below used longer
intervals. The comparisons in this table use only the interleaved runs.

| Workload | Connections | Original | Updated | Increase |
| --- | ---: | ---: | ---: | ---: |
| TLS stream (Gbit/s) | 1 | 8.25 | 14.88 | 80% |
| TLS stream (Gbit/s) | 16 | 14.47 | 24.36 | 68% |
| TLS stream (Gbit/s) | 128 | 12.95 | 22.16 | 71% |
| Plain TCP (Gbit/s) | 128 | 13.20 | 22.36 | 69% |
| TLS round trips/s | 1 | 14,266 | 19,206 | 35% |
| TLS round trips/s | 16 | 28,584 | 67,014 | 134% |
| TLS round trips/s | 128 | 28,506 | 76,945 | 170% |
| TLS round trips/s | 1,024 | 27,482 | 73,390 | 167% |

### Four-language comparison at 128 TLS connections

The following run interleaved all four relays and the original binary.
It used the same timing and worker settings as the runtime comparison.
Python used one event loop. The stream rates of Rust and the updated
some-lang relay were close on this host.

| Relay | Stream (Gbit/s) | Round trips/s |
| --- | ---: | ---: |
| some-lang at `e36a95f` | 12.99 | 29,079 |
| some-lang updated | 22.39 | 76,244 |
| Go | 20.13 | 89,021 |
| Rust with Tokio | 21.77 | 89,442 |
| Python with asyncio | 19.63 | 34,992 |

### Task handoffs

The [handoff test](handoff.lang) ran 128 task pairs with 4,096
transitions per pair. Rates below show millions of event suspensions
per second. The test divides the runtime's `event_parks` counter by
the measured interval. Each cell gives the median of five samples.

| Workers | Original | Updated |
| ---: | ---: | ---: |
| 1 | 8.44 | 8.92 |
| 2 | 4.32 | 10.70 |
| 4 | 2.19 | 14.19 |
| 8 | 0.79 | 7.57 |

A second run disabled scheduler statistics. The table below counts
millions of completed handoffs per second, including signals that arrived
before a wait. Each cell gives the median of five samples. The four-worker
samples for the updated runtime ranged from 13.85 to 32.71 million per
second. At eight workers the median dropped. The instrumented run also
updates a shared queue depth counter on every enqueue and dequeue.

| Workers | Original | Updated |
| ---: | ---: | ---: |
| 1 | 8.49 | 9.00 |
| 2 | 4.06 | 15.80 |
| 4 | 1.90 | 28.66 |
| 8 | 0.70 | 21.38 |

### Updated relay at 128 TLS connections

This separate run interleaved three worker counts. The server measured
the stream rate. The client counted complete round trips. One worker gave
the highest stream median. Two workers gave the highest round-trip median.
The one-worker round-trip rate varied from 37,618 to 74,015 per second.

| Workers | Stream (Gbit/s) | Round trips/s |
| ---: | ---: | ---: |
| 1 | 24.59 | 72,873 |
| 2 | 22.05 | 75,680 |
| 4 | 22.46 | 50,115 |

## Original runtime at `e36a95f`

On 2026-12-24, the some-lang relay reached 14.66 Gbit/s with 16 TLS
connections. At 128 connections it delivered 12.85 Gbit/s, about 65% of
the Rust rate and 69% of the Go rate. The difference was larger for
small requests. At 128 connections, some-lang completed about one third
as many round trips per second as Go or Rust.

### Setup

- Host hardware was an Apple M2 Pro with 12 CPU cores and 32 GiB of RAM.
  The host ran macOS 15.8.5 on arm64. Background processes remained active.
- The native some-lang build used commit `e36a95f`, LLVM 23.1.1 and `-O2`.
  The other relays used Go 1.27.1, Rust 1.98.1 with Tokio 1.54.1, and
  CPython 3.14.7 with asyncio.
- The [runner](README.md) used two workers for some-lang and Tokio,
  `GOMAXPROCS=2` for Go and one event loop for Python. The direct control
  used the same load generator with no relay.
- Each cell shows the median of three runs. Each run used a one-second
  warm-up and a three-second measurement interval. The TLS endpoints,
  relay and kernel shared the same machine. The results include their
  combined costs. Small differences can fall within run-to-run variation.

### Continuous transfer

The server counted verified 16 KiB blocks. Rates use decimal Gbit/s.
Each connection allowed up to 256 KiB of unconfirmed application data.

| Transport | Connections | some-lang | Go | Rust | Python | Direct |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| TLS 1.3 | 1 | 8.11 | 14.98 | 15.45 | 15.66 | 18.48 |
| TLS 1.3 | 16 | 14.66 | 22.49 | 23.11 | 20.39 | 54.37 |
| TLS 1.3 | 128 | 12.85 | 18.68 | 19.87 | 19.34 | 53.95 |
| Plain TCP | 128 | 13.37 | 20.75 | 21.23 | 22.95 | 37.59 |

TLS changes the write sizes and timing at the endpoints. The two direct
controls illustrate why subtracting these rates cannot isolate TLS cost.

### TLS round trips

The client sent a 1 KiB request and verified the reply before sending
the next request on that connection. Rates count complete round trips
per second across all connections.

| Connections | some-lang | Go | Rust | Python | Direct |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 13,714 | 26,814 | 26,055 | 11,389 | 64,738 |
| 16 | 28,614 | 75,637 | 76,025 | 32,952 | 158,037 |
| 128 | 28,576 | 88,117 | 87,733 | 35,221 | 188,621 |
| 1,024 | 26,869 | 74,069 | 76,437 | 25,297 | 173,096 |

### Worker count on some-lang

A separate run interleaved three worker counts at 128 TLS connections.
The ranges in parentheses give the minimum and maximum over three runs.

| Task workers | Stream (Gbit/s) | Round trips/s |
| ---: | ---: | ---: |
| 1 | 15.03 (13.70–15.84) | 35,360 (35,292–35,958) |
| 2 | 13.06 (12.84–13.12) | 28,059 (27,937–28,302) |
| 4 | 12.17 (12.00–12.26) | 25,642 (24,831–25,818) |

One worker gave the highest throughput in both tests. The macOS runtime
[creates an event](../../src/native/io_wait.c#L28) for each read or write.
It [submits the operation](../../src/native/io_darwin.c#L126) to a
[serial queue](../../src/native/io_darwin.c#L17). Adding task workers
leaves that queue shared. Queue time and the cost of waking tasks are
worth profiling separately. These tests do not isolate either cost.

### Checks and limits

The driver verified each block and compared the final send and receive
counts for every connection. The runner used `SOME_SCHEDULER_STATS=1`
for all some-lang samples. The created and completed task counts matched
in every sample. Each 1,024-connection run completed 2,049 tasks.

An initial test with unlimited outstanding writes exhausted macOS socket
buffers. All reported stream samples used the same 16-block limit.
The results apply to established loopback connections. They do not
measure connection setup, physical network speed or some-lang `/tls`.
