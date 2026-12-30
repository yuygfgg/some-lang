# A doubly linked list

Run the example from the repository root.

```sh
target/release/some-lang run --manifest-path examples/some.toml --entry linked-list
```

[The program](main.lang) inserts 3 before 4. It then removes 2. The cursor
stays on the successor, 3.

```text
forward 1 2 3 4
backward 4 3 2 1
removed 2, now at 3
forward 1 3 4
backward 4 3 1
```

Run `target/release/some-lang run examples/linked_list/checks.lang` to check
both directions, empty lists, cursor positions and element cleanup.
The checks exit without output on success.

## Compare the links

A cursor borrows the list exclusively. It starts at a sentinel between the
last and first nodes. One step forward reaches the head. One step backward
reaches the tail. On an empty list, both steps return to the sentinel.

- [The indexed list](indexed.lang) owns one array. Each node stores the
  indices of both neighbors. Removal moves the last array element into the
  vacant slot and updates its links. Node addresses and indices can change.
- [The shared list](shared_nodes.lang) allocates each node separately.
  Both links own [shared handles](../../skills/some-lang/references/10a-sharing.md#10a2-returning-two-handles-to-one-array).
  Each access takes an exclusive claim. The list destructor breaks the
  cycles. For `i64` nodes, native cleanup can release a handle without
  scanning its neighbors. Elements with borrows or custom destructors
  can still require a dependency scan.

To run the same program and checks with shared nodes, change
`export import ./indexed;` to `export import ./shared_nodes;` in
[list.lang](list.lang). Both versions move elements on insertion and
removal. Reading a copy with `current()` requires `T: Copy`.

## Borrow one element at a time

Both versions use a [lending generator](../../skills/some-lang/references/05-iteration.md#55-lending-storage-from-a-generator).
This example changes the first box in list order. The inner scope drops
the generator after the early exit. In the shared version, the guard
publishes the claim before the second traversal starts.

```some-lang
import ./list;
import /fmt as fmt;

fn main() -> void {
    let @xs = list::<Box<i64>>();
    xs.push_back(boxed(2));
    xs.push_front(boxed(1));
    {
        let @items = xs.iter_mut();
        for (item in &mut items) {
            **item += 10;
            break;
        }
    }
    let @items = xs.iter_mut();
    for (item in &mut items) { @(fmt::println) { **item }; }
}
```

```output
11
2
```

## Measure native execution

Build the [benchmark](benchmark.lang) from the repository root.

```sh
target/release/some-lang build examples/linked_list/benchmark.lang -O2 -o examples/build/list-bench
SOME_WORKERS=1 examples/build/list-bench
```

Each row gives the node count, trial number, total time, append time,
visit time and removal time. All times are in nanoseconds.
Each program warms up with 50 nodes. A trial creates the list and appends
consecutive `i64` values. It visits each node in order and checks the value.
It then removes each tail, checks the value and destroys the empty list.
Removal time includes final cleanup. Timing excludes compilation, startup
and output.
Rebuild after changing the import in [list.lang](list.lang).

To compare both lists with [C](benchmark.c) and [Rust](benchmark.rs),
install `cc` and `rustc`. Run these commands from the repository root.

```sh
cargo build --release --locked --bin some-lang
python3 examples/linked_list/compare.py
```

The [script](compare.py) builds nine native executables at optimization
level 2 in a temporary directory. It leaves [list.lang](list.lang)
unchanged. Set `CC` to select a C compiler. The script runs each program
three times in rotating order. Use `--passes 1` for one run. Each run
measures nine trials per size. The script reports the median nanoseconds
per node for each column. Phase medians can sum to a different value
from the median total.

### Choose a comparison

| Name | Storage and access |
| --- | --- |
| C-raw | A stack sentinel and one allocation per node with raw links |
| C-local | Owning links with a single-threaded reference count |
| C-atomic | The same links with atomic reference counts |
| C-packed | Atomic reference counts and exclusive claims in one word |
| Rust-std | `std::collections::LinkedList` |
| Rust-Rc | `Rc<RefCell<Option<Node>>>` with `try_borrow_mut` |
| Rust-Arc | `Arc<Mutex<Option<Node>>>` with `try_lock` |
| indexed | The some-lang array with index links |
| Shared | The some-lang list with `Shared<Option<Node<i64>>>` links |

Compare **Shared with C-packed** first. The three [reference-counted C
lists](shared_nodes.h) use the same 56-byte slot layout as Shared on
64-bit targets. They allocate the
sentinel on the heap. They open a cursor for each append and removal.
A forward step and a value read each take a separate claim in C-packed
and Shared. C uses a typed destructor. The some-lang runtime uses a type
descriptor. The time difference also includes compiler and runtime costs.

For `n` elements, both C-packed and Shared allocate `n + 1` slots,
including the sentinel. Each trial retains `8n + 3` handles and releases
`9n + 4` handles. It acquires and publishes `8n + 2` claims. Each claim
uses the low bit of the atomic reference count.

Compare C-local with C-atomic to measure the change to atomic counts.
Compare C-atomic with C-packed to measure the additional claims.
C-raw also changes the node size and cursor ownership. The two
[Rust controls](shared_nodes.rs) use the same link operations. Their
guards borrow a live handle. Rust-Arc uses a separate mutex with its own
locking costs. All trials use one thread for list operations, so the
results exclude contention.

## Why a borrowed back link fails

The second node borrows the first node. Installing the second node in
`head.next` would modify the first node while that borrow is live.
The compiler rejects the assignment with C002.

```some-lang error=C002
struct Node { prev: Option<&Node>; next: Option<Box<Node>>; }

fn main() -> void {
    let @head = boxed(Node { prev: Option::None, next: Option::None });
    let tail = boxed(Node { prev: Option::Some(&*head), next: Option::None });
    (*head).next = Option::Some(move tail);
    drop head;
}
```
