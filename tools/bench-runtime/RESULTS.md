# Native runtime measurements on Apple M2 Pro

## Bulk byte copies, task submission and I/O dispatch

The [runner](README.md) compared two native `-O2` builds on 2026-12-24.
The baseline was the last build in the [first comparison](#first-comparison).
It already included local parent resumption, event notification coalescing
and buffered I/O changes. Each compiler built the same [source](main.lang)
with its own standard library. The host ran macOS 15.8.5 on arm64.

The runner shuffled the two builds and all four worker counts. It discarded
one warm-up round and measured five more. The 17 cases produced 680 timed
samples. Scheduler counters were off. The table shows median times at the
two ends of the worker range. Lower is faster.

| Case | Unit | 1 worker, before | 1 worker, after | 8 workers, before | 8 workers, after |
| --- | --- | ---: | ---: | ---: | ---: |
| `join` | ns/op | 155.7 | 153.0 | 372.8 | 380.7 |
| `fanout` | ns/op | 146.0 | 143.3 | 1,013.1 | 545.2 |
| `parallel` | ns/op | 64,320.8 | 64,242.7 | 8,785.8 | 8,735.7 |
| `mutex` | ns/op | 391.3 | 388.5 | 389.0 | 390.9 |
| `contended` | ns/op | 657.6 | 658.6 | 1,201.1 | 1,191.0 |
| `ready` | ns/op | 15.9 | 15.7 | 16.2 | 15.9 |
| `udp` | ns/op | 11,942.8 | 11,167.5 | 11,924.7 | 11,210.6 |
| `socket-ready` | ns/op | 5,185.2 | 897.8 | 5,212.3 | 897.1 |
| `http-small` | ns/op | 7,476.7 | 6,454.6 | 7,374.4 | 6,303.3 |
| `http` | ns/op | 81,070.3 | 12,755.4 | 80,551.2 | 13,046.7 |
| `length` | ns/op | 8,275.9 | 5,918.1 | 8,299.4 | 5,819.1 |
| `open` | ns/op | 24,255.6 | 22,612.3 | 24,307.8 | 23,028.7 |
| `read-all` | ns/byte | 2.370 | 0.326 | 2.395 | 0.320 |
| `read` | ns/byte | 0.303 | 0.283 | 0.329 | 0.324 |
| `write` | ns/byte | 0.420 | 0.429 | 0.410 | 0.507 |
| `append` | ns/byte | 2.109 | 0.099 | 2.097 | 0.108 |
| `append-small` | ns/byte | 2.060 | 1.234 | 2.080 | 1.227 |

### What changed

- Byte appends calculate the final capacity once and copy the entire slice.
  The compiler can pass the slice directly to the append operation.
  The 4-byte case checks the cost of small fields. The 1 KiB case
  measures larger blocks. The file tests use cached data.
- The HTTP cases encode a response, parse it and verify the body in memory.
  Both use the same headers. Throughput rose by a factor of 1.16 for
  64-byte bodies and 6.36 for 16 KiB bodies with one worker.
- A parent counts each child before publishing it to a worker queue.
  This removes the pool lock from ordinary local submissions.
  With 1, 2, 4 and 8 workers, `fanout` took 143, 231, 255 and 545 ns
  per child. The short jobs still contend on shared state. The compute
  case retained a 7.35-fold speedup from one to eight workers.
- An explicit socket wait can return immediately when data is queued.
  In a separate single-worker run, 4,096 checks of the same queued byte
  reduced the total park count from 4,103 to 6, including setup and
  shutdown. This case measures readiness checks. It consumes only one byte.
  The UDP test took about 11 to 12 microseconds per datagram.
- Length queries and closes go directly to file workers. A file operation
  still waits for the kernel to finish.

### Isolate byte appends

One release compiler built both programs with LLVM `-O2`. The first
standard library used the original `push` loops. The second used
`__append_bytes`. Both used the same scheduler, I/O code and array
allocator. The [comparison procedure](README.md#compare-byte-appends)
uses one worker and seven measured rounds after one warm-up.

| Case | Unit | Per-byte `push` | Bulk append | Speedup |
| --- | --- | ---: | ---: | ---: |
| 4-byte blocks to 16 MiB | ns/byte | 2.029 | 1.201 | 1.69× |
| 1 KiB blocks to 16 MiB | ns/byte | 2.152 | 0.104 | 20.72× |
| Read a cached 16 MiB file | ns/byte | 2.443 | 0.352 | 6.94× |
| HTTP, 64-byte body | µs/response | 7.43 | 6.37 | 1.17× |
| HTTP, 16 KiB body | µs/response | 80.71 | 12.98 | 6.22× |

The optimized loop still compared the length with the capacity and
updated the length for each byte. The bulk path checked capacity once
per slice and used `llvm.memcpy` for the data. Moving the loop into
the caller cost 2.062 ns/byte for 1 KiB blocks. Indexing the source
in the helper cost 2.150 ns/byte.

A separate size sweep used a block width from the command line. Each
time is the median number of nanoseconds per block. The first four rows
used 262,144 blocks each. The last row used 8,192 blocks.

| Bytes per block | Original loop | Loop in caller | Bulk append |
| ---: | ---: | ---: | ---: |
| 1 | 5.86 | 2.11 | 4.27 |
| 4 | 8.07 | 8.09 | 5.63 |
| 16 | 33.12 | 32.61 | 6.02 |
| 64 | 135.51 | 133.41 | 9.53 |
| 1,024 | 2,152.50 | 2,110.34 | 115.82 |

Use `push` for a single byte. Use `bytes::append` for a slice. The TCP
relay reuses a fixed buffer and does not append the payload to an array.

### Buffered file I/O

Buffered write times varied across worker counts in the first five rounds.
We repeated `read` and `write` for 15 rounds at each worker count. We paired
the times from the same round and worker count. Each row summarizes 60
ratios of the new time to the old time. A ratio above one means a slowdown.

| Case | 25th percentile | Median | 75th percentile |
| --- | ---: | ---: | ---: |
| `read` | 0.892 | 1.004 | 1.148 |
| `write` | 0.967 | 1.003 | 1.039 |

The write medians varied in both directions across worker counts.
These runs show no consistent improvement in buffered I/O. The large
gain for `read-all` includes the cost of building the output array.

### TLS relay check

The [relay runner](../bench-relay/README.md) interleaved both native builds
at 128 established TLS connections. The relay forwarded ciphertext.
The two endpoints processed TLS. The table shows median throughput
over five rounds with a 0.5-second warm-up and a 2-second measurement.
Each connection completed transfers in all 60 samples. Higher is faster.

| Workload | Workers | Before | After |
| --- | ---: | ---: | ---: |
| 64-byte round trips/s | 2 | 81,234 | 83,006 |
| 64-byte round trips/s | 8 | 79,256 | 81,802 |
| 1 KiB round trips/s | 2 | 77,778 | 81,067 |
| 1 KiB round trips/s | 8 | 80,298 | 78,132 |
| 16 KiB stream, Gbit/s | 2 | 23.02 | 23.09 |
| 16 KiB stream, Gbit/s | 8 | 22.80 | 22.95 |

Two earlier checks illustrate the variation at 8 workers with 64-byte
messages. Three 1.5-second samples gave 83,179 and 78,125 round trips/s
before and after the changes. Seven 3-second samples gave 81,912 and
83,488. The direction reversed. These tests show no consistent relay gain.

## First comparison

On 2026-12-24 the [runner](README.md) compared `d706089` with the updated
scheduler, cleanup code and I/O library. Both compilers built the same
[benchmark source](main.lang) at `-O2` with their own standard libraries.
The host ran macOS 15.8.5 on arm64. Each configuration used one warm-up
and five measured processes. The runner shuffled the order of both builds
and all worker counts in each round. Scheduler counters were off.

The first run exposed a lock on every wait for an already signaled event.
The runtime now checks the permanent ready flag before taking that lock.
We repeated the `ready`, `mutex` and `contended` comparisons after this
change. The tables use the repeat for those cases and the first run for
the other cases, including the relay.

### Time per unit

The times are medians in nanoseconds per operation. The last four rows
use nanoseconds per byte. Lower is faster. Worker counts refer to task
workers. The runtime can use other threads for blocking I/O.

| Case | 1 worker, before | 1 worker, after | 8 workers, before | 8 workers, after |
| --- | ---: | ---: | ---: | ---: |
| `join` | 194.8 | 159.3 | 10,137.9 | 382.4 |
| `fanout` | 156.5 | 144.0 | 3,190.9 | 1,003.8 |
| `parallel` | 65,288.4 | 65,670.3 | 8,793.6 | 8,699.7 |
| `mutex` | 2,415.9 | 389.2 | 2,423.4 | 387.6 |
| `contended` | 2,845.8 | 659.3 | 4,646.7 | 1,214.6 |
| `ready` | 20.4 | 16.0 | 21.4 | 16.2 |
| `udp` | 10,890.2 | 11,093.2 | 10,768.6 | 10,885.8 |
| `open` | 35,661.9 | 23,822.8 | 36,059.9 | 23,779.7 |
| `read-all` | 3.038 | 2.367 | 3.063 | 2.404 |
| `read` | 0.742 | 0.262 | 0.751 | 0.330 |
| `write` | 1.059 | 0.464 | 1.074 | 0.412 |
| `append` | 2.799 | 2.109 | 2.801 | 2.108 |

### Worker counts

The following times are nanoseconds per child after the scheduler changes.
The parent submits the same amount of work at every worker count.

| Case | 1 worker | 2 workers | 4 workers | 8 workers |
| --- | ---: | ---: | ---: | ---: |
| `join` | 159 | 382 | 382 | 382 |
| `fanout` | 144 | 255 | 452 | 1,004 |
| `parallel` | 65,670 | 33,227 | 17,025 | 8,700 |

The worker that completes a child can resume the parent locally. A burst
of tasks now wakes one idle worker. That worker wakes another if the
queues still have work. In `join`, only one child can run at a time.
In `fanout`, each child makes one update to the same atomic counter.
That case still costs more per child with eight workers than with one.
With more work per child, `parallel` achieved 7.55 times the throughput
of one worker at eight workers.

In a separate single-worker run with scheduler counters on, 65,536
uncontended mutex updates caused 3,342,446 stack segment growths before
the changes and 393,265 after them. The counters include setup and
shutdown. Inlining the vacancy check lets LLVM remove calls that would
clean up slots after their values moved.

### Loopback controls

The [relay runner](../bench-relay/README.md) tested 128 established TLS
connections. Each sample used a 0.4-second warm-up and 1.5 seconds of
measurement. The table shows medians over three rounds. Every connection
completed transfers. The largest change in these medians was 1.7%.
The UDP sample also showed no consistent gain across worker counts.

| Workload | Workers | Before | After |
| --- | ---: | ---: | ---: |
| 64-byte round trips/s | 2 | 79,884 | 79,898 |
| 64-byte round trips/s | 8 | 82,287 | 81,405 |
| 1 KiB round trips/s | 2 | 79,901 | 81,225 |
| 1 KiB round trips/s | 8 | 81,023 | 81,441 |
| 16 KiB stream, Gbit/s | 2 | 23.02 | 22.90 |
| 16 KiB stream, Gbit/s | 8 | 22.60 | 22.46 |
