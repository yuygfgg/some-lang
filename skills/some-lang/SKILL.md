---
name: some-lang
description: Write, explain, review, and debug some-lang .lang programs and some.toml projects. Suitable for readers coming from Python, Rust, or C++; covers ownership, iterators, concurrency, C FFI shims, /meta source transformations, and compiler-checked Lean proofs. Use for idiomatic some-lang code and compiler diagnostics.
---

# some-lang Programming

This tutorial is aimed at readers familiar with Python and with some background in Rust or C++. The first eight chapters use statistics over sensor readings as an example to introduce some-lang's types, ownership, and iteration mechanisms. The remaining chapters cover matrices, concurrency, C interoperability, metaprogramming, projects, networking, databases, and program proofs with Lean.

## Starting from a Set of Readings

A device uses negative numbers to indicate a failed measurement; zero and positive numbers are valid readings. Computing the sum of the valid readings in Python takes only one expression.

```python
readings = [12, -2, 7, 0, 9]
print(sum(x for x in readings if x >= 0))
```

Four of these five measurements are valid, and the total is 28. Computing the average also requires the number of valid measurements. The reading 0 does not affect the sum, but it must count toward the denominator. Chapter 1 starts from this distinction and implements a function in some-lang that returns both the sum and the count.

If the device sends data continuously through a pipe, the scope of the statistics must be defined separately. For example, the tool may be required to report the average of two valid readings as soon as both arrive. For the input above, the program can already output 9.5 when it reads 7. If it reads all data before computing, it will wait until the pipe closes. Chapter 5 explains how to consume values on demand, and Chapter 8 applies that method to standard input.

[Start with Chapter 1](references/01-start.md) · [Syntax and common interfaces quick reference](references/quick-reference.md)

## Part I: Language Fundamentals

1. [Your First Program](references/01-start.md) — Define functions, process data with branches and loops, and return multiple statistics through a tuple.
2. [Ownership and Borrowing](references/02-ownership.md) — Compare how moves, clones, and borrows affect the caller, and analyze when resources are released.
    - [2A Which Conditions Can the Checker Use?](references/02a-conditions.md) — Trace which paths initialize a binding, keep a borrow live or select different array elements.
3. [Arrays, Slices, and Text](references/03-collections.md) — Access subranges of an array, partition writable regions, and count text occurrences.
    - [3A Local Assumptions About Array Access](references/03a-selections.md) — Check a layout invariant before you justify one access inside an `unsafe` block.
4. [Data Types and Error Handling](references/04-results.md) — Represent data with structs and enums, and distinguish absence, success, and failure through pattern matching.

## Part II: Abstraction and Data Processing

5. [Closures, Generators, and Iterators](references/05-iteration.md) — Save computation state, control iteration progress, and compose filtering, mapping, and reduction.
6. [Generics and Interfaces](references/06-interfaces.md) — Extract the first item from columns of different types, infer type constraints, and compare static and dynamic dispatch.
7. [Operators and Infix Calls](references/07-operators.md) — Apply sensor corrections, compare readings and build expressions that return predicates.
8. [Input, Output, and Pipelines](references/08-io.md) — Use `/fmt` and `/io` to write command-line tools and process records that span multiple reads.
9. [Matrices and Row Views](references/09-matrix.md) — Partition a matrix by rows and use different layouts to access and modify the underlying data.

## Part III: Concurrency, Interoperability, and Project Development

10. [Asynchronous Waiting and Concurrency](references/10-tasks.md) — Create and await tasks, handle timeouts and cancellation, and coordinate access to shared data.
    - [10A Sharing Data Between Tasks](references/10a-sharing.md) — Choose between a borrowed slice, a shared handle and a mutex. Trace when another task can read an update.
11. [C Interoperability](references/11-ffi.md) — Write C shims, pass buffers and callbacks, and manage the lifetime of external resources.
12. [Metaprogramming](references/12-meta.md) — Use `/meta` to parse source code, traverse syntax trees, and automatically generate implementations for structs.
13. [Modules, Projects, and Compiler Diagnostics](references/13-projects.md) — Partition modules, configure local dependencies, and locate errors from diagnostics.
14. [Networking and Databases](references/14-services.md) — Transmit readings over TCP, compare message boundaries in TCP and UDP, and store records in SQLite.
15. [Program Proofs with Lean](references/15-proofs.md) — Select proof goals, compare program and independent entries, combine laws, and reuse Lean theorems about compiled programs.

## Standard library

| Module | Purpose |
| --- | --- |
| `/algorithm` | Search, sort and reverse slices |
| `/ascii` | Classify and convert ASCII bytes |
| `/bytes` | Copy, compare and encode byte slices |
| `/clone` | Cloning values and owned containers |
| `/collections` | Hash maps, sets, double-ended queues and binary heaps |
| `/crypto` | Hashing byte sequences, authenticating messages and generating random bytes |
| `/csv` | Read and write CSV records |
| `/encoding/base64` | Encode and decode standard and URL-safe Base64 |
| `/encoding/hex` | Encode and decode hexadecimal text |
| `/env` | Read program arguments, variables and the working directory |
| `/fmt` | Formatted output |
| `/fs` | Inspect files and manage directory entries |
| `/http` | Reading and encoding HTTP/1.1 requests and responses |
| `/io` | File positioning, buffered I/O and byte streams |
| `/iter` | Slice cursors, iterator adapters and consumers |
| `/json` | Typed JSON encoding and decoding |
| `/math` | Clamp values and compute floating-point functions |
| `/mem` | Replace an initialized value or take an option's payload |
| `/meta` | Compile-time source transformations |
| `/net` | Host name resolution, TCP and UDP sockets |
| `/num` | Parse numbers and convert integer bases |
| `/ops` | Define operators and compare values |
| `/os` | Inspect the process and operating system |
| `/path` | Work with path components and normalize paths |
| `/random` | Sample and shuffle with a reproducible generator |
| `/regex` | CPython-style regular expressions for text and bytes, including compile-time literals |
| `/slice` | Strided views, element cursors and disjoint writable lanes |
| `/sql` | Typed queries, joins, aggregates and result cursors |
| `/sqlite` | SQLite connections, prepared statements and transactions |
| `/string` | Owned UTF-8 text and byte-slice operations |
| `/sync` | Protect values with guards, limit concurrent work and wait at barriers |
| `/task` | Collecting task results and waiting for scoped children |
| `/time` | Read timestamps and measure elapsed time |
| `/tls` | Establishing authenticated TLS 1.3 connections over TCP |
| `/unicode` | Character properties, case comparisons and character names |
| `/unwrap` | Extracting values from `Option` and `Result` or choosing defaults |
| `/url` | Encode URL components and parse query parameters |
| `/utf8` | UTF-8 validation, decoding and encoding |
| `/uuid` | Generate version 4 UUIDs and convert UUID text |
| `/wait` | Events, timers and selectors |

For APIs and runnable examples, read the module README in the some-lang source tree. Start at `std/README.md` or open `std/<module>/README.md` directly. The guide for `/clone` is in `std/prelude/README.md`. The guide for `/ops` is in `std/prelude/ops.md`. These paths are relative to the compiler repository, even when the skill is installed separately.

## Running the Examples

Unless stated otherwise, every complete example containing `main` can be saved as `main.lang` and run with `some-lang run main.lang`. Multi-file examples state their filenames. Save a named `lean` block next to the matching `.lang` file. Examples marked "expected failure" illustrate why the compiler rejects a program; use `some-lang check main.lang` to view the diagnostic.

## For Coding Assistants

For line output, use `import /fmt as fmt;` and `@(fmt::println) { value };`.
Use [`/io`](references/08-io.md) when a program must write exact bytes.

Choose the relevant chapters for the task, and use the [quick-reference page](references/quick-reference.md) to verify types, imports, and ownership. When explaining language features, derive design choices from concrete problems and explain whether the original solution still applies when conditions change. When writing programs, specify inputs, outputs, and failure modes. When execution is available and authorized, compile and run the program, correct it based on diagnostics, and verify edge cases. Run compiler commands only on trusted input. Source transformations, C dependencies and Lean commands can execute code on the build machine.
