# Process and system information with `/os`

Use `import /os as os;` to inspect the process and its operating system.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Process | [`pid`](#pid) · [Arguments and environment](../env/README.md) |
| System | [`name`](#name) · [`cpu_count`](#cpu_count) |

[Runtime scheduling](../../skills/some-lang/references/10-tasks.md#108-runtime-scheduling) · [Standard library](../README.md)

### `pid`

Read the process ID of the executing program.

`fn pid() -> u32`

**Returns** — The native executable's process ID. With `some-lang run`,
the interpreter runs foreign calls in a separate C host. This call
returns that host's process ID.

### `name`

Identify the operating system that runs the program.

`fn name() -> &[u8]`

**Returns** — The byte literal `"darwin"` on macOS or `"linux"` on Linux.

### `cpu_count`

Read the number of online logical processors.

`fn cpu_count() -> usize`

**Returns** — The system count, or one if the system cannot supply a
positive count. The task scheduler can use a different number of workers.
See [`SOME_WORKERS`](../../docs/cli.md#environment-variables).

**Example — check the process and host**

```some-lang
import /fmt as fmt;
import /os as os;

fn main() -> void {
    if (os::pid() > 0 && os::cpu_count() > 0 && len(os::name()) > 0) {
        @(fmt::println) { "ready" };
    }
}
```

```output
ready
```

[Quick lookup](#quick-lookup) · [Standard library](../README.md)
