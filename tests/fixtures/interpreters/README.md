# MIR interpreter benchmarks

Run the [benchmark](../../../src/lean/bench.rs) from the repository root.

```sh
cargo test --release --locked --lib lean::bench::interpreters -- --ignored --nocapture
```

Each file checks its result and aborts on failure. The runner compiles and
checks the source once. Both interpreters use the same finalized MIR. Each
execution starts with fresh machine state. The runner warms up each mode
once, rotates the order and reports the median of nine samples. Each sample
averages complete runs for at least 5 ms.

| Column | Measurement |
| --- | --- |
| `rust_steps` | MIR instructions counted by the Rust interpreter. |
| `check_ms` | One source compilation and check, including any proof cache misses. |
| `build_ms` | Construction of the shared runtime tables from checked MIR. |
| `capture_ms` | Additional preparation of the Lean program through the FFI. |
| `rust_ms` | Rust execution with the default runtime checks. |
| `rust_no_checks_ms` | Rust execution with the resource checks disabled, as in default macro expansion. |
| `lean_ms` | Execution with the full Lean runtime and its storage checks. |

The last two columns divide Lean execution time by each Rust time. The
execution times exclude all three preparation columns and Lean startup.

The `meta_*` cases use the standard library's fragment functions. They
exclude compiler services such as parsing and fresh name generation.
To measure other pure programs, set `SOME_BENCH_DIR` to a directory of
self-checking `.lang` files. Each program must finish within the CLI
instruction limit.

To measure how output size affects a transformation, copy
[`meta_emit.lang`](meta_emit.lang) into that directory under several names.
Each iteration appends 23 bytes. Use these bounds and expected results.

| Loop bound | Expected length | Index of the last newline |
| ---: | ---: | ---: |
| 4 | 92 | 91 |
| 16 | 368 | 367 |
| 32 | 736 | 735 |
| 64 | 1472 | 1471 |
| 128 | 2944 | 2943 |
