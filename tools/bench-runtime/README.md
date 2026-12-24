# Native runtime benchmarks

Use [main.lang](main.lang) to measure native tasks, synchronization, sockets,
HTTP, file I/O and byte arrays separately. See the
[Apple M2 Pro measurements](RESULTS.md) for results across worker counts.
Use the [TCP relay](../bench-relay/README.md) to measure end-to-end throughput.

## Run

Install the [native toolchain](../../docs/cli.md#toolchain) and Python 3.11 or
later. Run the benchmark from the repository root.

```sh
python3 tools/bench-runtime/run.py > runtime.csv
```

The runner builds a native executable at `-O2`. It uses 1, 2, 4 and 8 task
workers by default. Each sample runs in a new process. The runner shuffles
configurations each round with a fixed seed. It discards the first round
and records three more rounds. Standard error shows the median time per
unit. The CSV contains each measured time in nanoseconds. Lower is faster.

The program starts its timer after process startup and fixture preparation.
The file cases use the operating system cache in a temporary directory.
The writer flushes its user buffer without a disk sync. These cases measure
the runtime on cached files. They do not measure durable storage throughput.

| Case | Unit | Timed work |
| --- | --- | --- |
| `join` | Child | Spawn one child and immediately join it. |
| `fanout` | Child | Spawn a group of children with one atomic addition each. Join the group. |
| `parallel` | Child | Run 16,384 modular updates per child. Add each result to a shared total. Join the group. |
| `mutex` | Update | One task locks a counter, increments it and releases the guard. |
| `contended` | Update | Sixteen tasks update the same locked counter. |
| `ready` | Wait | Wait on an event that is already signaled. |
| `udp` | Datagram | Send, receive and verify 64 bytes on IPv4 loopback. |
| `socket-ready` | Wait | Wait for readability on a TCP socket with one queued byte. Verify the byte after the last wait. |
| `http-small` | Response | Encode and parse an HTTP/1.1 response in memory. Verify its 64-byte body. |
| `http` | Response | Repeat the HTTP test with a 16 KiB body. |
| `open` | Pair | Open and close an existing file. |
| `length` | Query | Read the length of an open file and compare it with the initial length. |
| `read-all` | Byte | Read a 16 MiB file into a growing array with a 64 KiB workspace. |
| `read` | Byte | Read up to 1 KiB at a time through a 64 KiB buffer. |
| `write` | Byte | Write 1 KiB records through a 64 KiB buffer and flush it. |
| `append` | Byte | Append 1 KiB blocks to an empty array until it holds 16 MiB. |
| `append-small` | Byte | Repeat the append test with 4-byte blocks. |

The program checks task totals and array contents after timing. The runner
checks all bytes in the output file after each write sample. A failed
check, a nonzero exit or a 60-second timeout stops the run.

## Compare two builds

Save the first executable before rebuilding.

```sh
cp target/bench-runtime/runtime target/runtime-baseline
```

Run the same benchmark source with the second compiler and standard library.
The runner interleaves both builds. Select cases and worker counts as needed.

```sh
python3 tools/bench-runtime/run.py --baseline target/runtime-baseline \
  --cases join fanout parallel contended --workers 1 4 8 --rounds 5 > compare.csv
```

Pass `--binary PATH` to reuse a previously built executable. For a separate
diagnostic run, enable scheduler counters on the executable directly.
The counters include setup, verification and shutdown.

```sh
SOME_WORKERS=1 SOME_SCHEDULER_STATS=1 target/bench-runtime/runtime mutex 65536
```

## Compare byte appends

Run the default benchmark first. Keep its compiler and executable.
Use the same compiler to build a second executable with the original
byte loops from `d706089`. Keep the rest of the standard library unchanged.

```sh
work=$(mktemp -d)
cp -R std "$work/std"
for file in bytes/bytes.lang fmt/decimal.lang sql/dialect.lang
do
  git show "d706089:std/$file" > "$work/std/$file"
done
target/release/some-lang --std-root "$work/std" build tools/bench-runtime/main.lang -O2 -o "$work/loops"
```

Compare the executables on one worker. Both use the same native runtime.

```sh
python3 tools/bench-runtime/run.py --binary target/bench-runtime/runtime \
  --baseline "$work/loops" --workers 1 --rounds 7 \
  --cases append-small append read-all http-small http > byte-appends.csv
```
