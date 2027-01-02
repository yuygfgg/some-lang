# Implementation Decisions

This record freezes the defaults from Section 17 of
[the sequential compiler plan](history/compiler-implementation-plan.md) and
records the toolchain, dependency, and implementation choices made from M0
onward. Status values mean:

- **Frozen for implementation** — the implementation may rely on the decision;
  changing it requires a design correction and test updates.
- **Proposed frozen** — a concrete behavior is selected, but a named milestone
  must add the executable contract or proof before the decision is settled for
  acceptance.
- **Open / deferred** — the decision needs design work; the stated milestone
  does not yet have it.

## Toolchain

The package pins Rust in [rust-toolchain.toml](../rust-toolchain.toml) and
dependencies in [Cargo.lock](../Cargo.lock). Source `usize` has a fixed width
of 64 bits. See the [toolchain requirements](cli.md#toolchain).

## Native targets

The Linux backend produces x86-64 ELF executables for `x86_64-unknown-linux-gnu`
using LLVM 23.1, Clang 23, and the glibc development headers. On macOS the backend
produces Mach-O executables for `aarch64-apple-darwin` and `x86_64-apple-darwin`
using LLVM 23.1 with both target backends, Clang 23, and the macOS SDK.
Cargo embeds runtime bitcode and a static host runtime archive for each target.
The linker uses the archive for the selected architecture. Imported packages
supply their native libraries through their CMake targets. See the
[native build options](cli.md#native-build-options).

Each target has its own assembly routines for entering a task, growing its
stack, and switching back to its worker. See the
[arm64 implementation](../src/native/stack_darwin_arm64.S), the
[Darwin x86-64 implementation](../src/native/stack_darwin_x86_64.S), and the
[Linux x86-64 implementation](../src/native/stack_linux_x86_64.S).
For an interpreter-only build, use `cargo build --no-default-features`.

## Native values and calls

The compiler computes [size, alignment and field offsets](../src/native/emit/layout.rs)
after substituting generic arguments. Integers and floats use their declared
widths. Booleans occupy one byte in memory and use `i1` in scalar expressions.
Tuples, records and fixed arrays store their fields inline. Enum payloads
share space after a 32-bit discriminant. Zero denotes a vacant enum. Records
with a destructor track field initialization so cleanup can distinguish a
partially constructed value from a complete one containing zeroes.

An array owns a contiguous buffer and stores a data pointer, length and
capacity. A single pointer to the element layout precedes the buffer. This
lets the compiler stop expanding recursive types when it reaches an array.
Boxes and shared owners similarly keep the layout with their payload.
The [runtime](../src/native/rt.h) uses immutable layout descriptors for
operations such as copying a closure, cleaning up a frame and ordering
destructors across a group of locals.

The compiler marks a layout as trivial when all its inline components
can be copied and discarded without visiting a loan, owner or destructor.
The check covers every variant of an enum. References still affect
destruction order when runtime loan tracking is off. The runtime can
skip trivial children during cleanup. It still checks initialization
when a destructor requires a complete receiver. See the
[partial initialization tests](../tests/native_partial_init.rs).

The [generator emitter](../src/native/emit/generator.rs) stores a small,
movable frame inline when its fields need no runtime cleanup. The first
field holds the resume state. The remaining fields hold the MIR locals.
The step writes a yielded item directly into the `Some` payload of the
caller's `Option`. A new frame counts as one initialized value even when
its body has yet to initialize temporary slots. Cleanup can still inspect
the frame's borrows to order other destructors.

The [inline frame analysis](../src/native/emit/inline_frames.rs) first
checks scalars, references, tuples and eligible nested frames. For a
concrete generator that borrows its own storage, the pass also checks
every reachable suspension in every call context. External loans can
remain in complete input parameters or the outgoing item. The cleanup
descriptor visits only the input parameters after the item leaves.
This excludes stale addresses in temporary slots.

A `for` loop such as the one in [`zip`](../std/iter/iter.lang) can retain
an exclusive reference to a cursor parameter across yields. If each
suspension proves the same unique binding and whole parameter, the
[step](../src/native/emit/body.rs) reconstructs the reference from the
parameter slot on entry. The frame stores no pointer to itself. The
checked MIR still enforces the original borrow and movement rules.
See the [generator regressions](../tests/native_codegen.rs).

The pass keeps a heap handle for recursive layouts, suspensions with
unresolved local borrows, managed fields and frames larger than 2 KiB.
The size limit bounds the cost of moving a frame before LLVM optimization.
A tracked slice loan needs runtime cleanup, so its frame also keeps a
heap handle.

The [strided descriptors](../src/native/rt.h) extend the slice layout
without changing the ABI of ordinary slices. One view adds a stride.
A lane cursor adds a width and the next lane index. The
[projection operations](../src/native/rt.c) count in elements and check
the product of strides. An empty suffix starts one element past the last
selected element. Advancing by a full stride could leave the allocation.
The [native tests](../tests/native_strided.rs) check addresses, physical
gaps and allocation calls in optimized code.

The [internal calling convention](../src/native/emit/signature.rs) passes
scalar arguments and results in registers where possible. A numeric leaf
function can receive a slice as a pointer and length. A view that can escape
also carries its storage origin. Programs that use slice recombination
track loan identities. Indirect dispatch, wide calls and stack switches use
a common entry with pointers to the result, environment and argument
addresses. Each address refers to storage in the concrete type's layout.

These internal layouts can change with the compiler. Existing C libraries
use the [public C prototypes](syntax.md) and opaque callback contexts.
Native byte arguments borrow the underlying bytes for the duration of the
call. The interpreter has a separate transport for its host process.

## Task stacks

### Scheduling a task

The native compiler runs a non-scalar entry as a root task on the process
entry thread. This thread runs only the root. It submits children to the
pool and sleeps on a condition variable while the root is parked. A wake
marks the root ready under the pool lock and signals the entry thread.
The root uses the same stack and wait protocol as a suspended child.

The [interpreter C host](../src/runtime/host/host.c) reserves lane zero
for ordinary calls from the root on the host's entry thread. A separate
reader routes commands and callback replies even during a blocking call.
Lanes 1 through `SOME_WORKERS` serve children.

The [scheduler](../src/native/scheduler.c) gives each worker two FIFO queues.
One holds tasks that any worker can run. The other holds tasks bound to
this thread by a thread-affine C call. A worker takes the older of its two
queue heads. A busy worker also checks a peer periodically. A worker that
runs out of local work can steal an unbound task from a peer. A task
keeps its stack addresses across waits and worker changes.

Each worker has one lock for its queues. An atomic flag tells peers when
the unbound queue has work. The pool lock protects join registration,
completion and the list of idle workers. Before sleeping, a worker announces
its search under the pool lock and checks every queue again. A worker
that publishes a task checks the announcement after releasing the queue
lock. This order prevents a wake from passing between the last check
and the wait.

A worker queues new children locally. It wakes one idle worker to search
for work. Other publishers can share that notification until the search
starts. If work remains after the search, the worker wakes another peer.
An affinity-bound task always targets its own worker.

The runtime separates two rights. One thread can execute a task at a time.
One handle or group can consume its completion. Moving the handle changes
the consumer. Parking can change which worker runs a child. The task keeps
the same execution record in both cases.

The executing thread registers a wait before it saves the task context.
A wake during registration or stack switching records a pending reschedule.
The thread that saves the context publishes the task after it returns to
the scheduler stack. A later wake can publish a suspended task directly.
A budget yield uses the same handoff without a wait registration.
No thread can claim a task while another thread still uses its stack.

| State | Who can advance the task | Next action |
| --- | --- | --- |
| `READY` | The entry thread or an eligible worker | Resume the root or take a queued child and enter `RUNNING`. |
| `RUNNING` | The current thread | Finish, register a wait or let another ready child use the worker at a scheduling point. |
| `PARKING` | The current thread or a notifier | The thread atomically commits the saved context to `WAITING`. An earlier wake records `RESCHEDULE`. |
| `RESCHEDULE` | The thread after an early wake or budget yield, or the notifier after a late wake | Signal the entry thread or queue the child. |
| `WAITING` | A notifier | Publish the task once when the wait completes. |
| `COMPLETED` | The completion owner | Collect the result or release the group child. |

The [stack switch](../src/native/stacklet.c) restores the saved stack pointer,
continuation, callee-saved registers and floating-point control state. It updates
the worker link for this dispatch. Resumption leaves the call chain, local
addresses and loan identities in place. A [thread-affine binding](syntax.md#c-bindings)
records its required worker separately. The worker can run other tasks during the wait.

Pool workers use existing suspension boundaries for cooperative scheduling.
The [call-site analysis](../src/driver.rs) identifies calls that can park
the current task. Each such call spends one unit of a child's budget.
The root has no budget because it never shares its thread.
The native scheduler and the interpreter with a C host currently use
64 units per dispatch. The language makes no guarantee about the size of
this budget. When it runs out the scheduler checks for other eligible work. This
lets another task run even if a series of accepts or reads completes
immediately. A child submission alone spends no units. The child's own
parking effect stays on the child side of that call.

A computation with no suspension boundaries can hold a worker indefinitely.
The native scheduler reserves an eligible task before a budget yield.
A worker-stack call or a synchronous C callback must finish before the
task can switch.

### Events and socket I/O

An [event](../src/native/events.c) protects its own waiters. A signal
publishes the producer's writes through a permanent ready flag. An ordinary
wait checks the flag before taking the lock. A pending wait checks again
under the lock before registration. When a selector
first adds an event, the event transfers its waiter list to the shared
selector lock. The notifier can then select a winner and remove all sibling
subscriptions in one critical section.

The [byte transfer adapter](../src/native/io_wait.c) first tries a
nonblocking socket transfer. An immediate result needs no event. A
descriptor with `O_NONBLOCK` keeps its original would-block behavior.
For a blocking socket that must wait, the reactor registers a watch.
With multiple native workers, the reactor reports readiness and the
worker retries the transfer. Another reader can consume the data first.
Each retry keeps the original absolute deadline. With one worker, the
reactor performs the pending transfer to overlap I/O with task execution.
The reactor also classifies non-socket descriptors and serializes the
temporary changes to pipe flags.

An explicit socket readiness wait first checks readiness with a zero-timeout
poll. A pending wait uses the reactor with the original deadline.
File operations with a known destination, such as a length query or close,
go directly to the file workers. The first such operation starts the file
queues. A blocking open can reuse an idle thread. Concurrent opens must
be able to run independently because a FIFO may need another opener.

Each pending native request has one waiting task and one producer.
The scheduler gives the producer a single-use ticket for the parked task.
The reactor collects up to 64 completed tickets and returns them before
the next kernel wait. The scheduler publishes tasks from the same pool
under one lock and honors each task's thread affinity. The same parking
protocol handles completions that arrive before the task saves its stack.
The interpreter host uses a retained event for each pending request.

The [macOS reactor](../src/native/io_darwin.c) uses a one-shot kqueue
registration per watch. The [Linux reactor](../src/native/io_linux.c)
uses a duplicate descriptor for each epoll watch. Both share the
[submission queue and deadline heap](../src/native/io_async.c). The first
request in an empty queue wakes the reactor. The reactor processes the
entire readiness batch before it expires watches. This keeps every pointer
in the batch valid until its last use.

### Child completion

Individual tasks and task groups use the same completion protocol.
The owner increments the pending and live counts before it publishes a
child. Atomic counters let earlier children finish during enrollment.
The owner can register a join only after the last submission returns.
The child finishes cleanup before it publishes completion. A handle
retains the result until join. A group releases each finished child
immediately. The last child can resume a waiting parent on its worker
when the parent's affinity permits it.

The [ownership analysis](#ownership-analysis-and-memory-use) keeps the
child's completion effects with the handle or group through moves and calls.

The [interpreter](../src/runtime/machine/tasks.rs) stores an activation vector
for each suspended task. With a C host, the interpreter steps the active lanes
in turn. A lane keeps its task through a synchronous C call and its callbacks.
The host sends a park notification when an asynchronous wait releases the lane.
An idle lane can select a task from the ready queue. A task bound to another
lane must wait for that lane. Without a C host, the interpreter can alternate
between runnable tasks at each MIR instruction.

### Choosing a stack

The compiler uses the parking summary for each ordinary call site. A
proven synchronous call can borrow the worker stack, including a recursive
call through a closure. A child whose body and final capture cleanup both
qualify can run directly on a worker stack. Other children start with a
1 KiB stacklet from a shared slab. A call that can suspend uses the task stack.
Destructors, generator cleanup and indirect calls keep their own ABI.
See [flow summaries](semantics.md#4-flow-summaries) and
[worker configuration](cli.md#environment-variables).

After LLVM optimization, the backend routes calls and stored code pointers
through assembly entries. A single LLVM backend invocation emits the object
and its static frame sizes. Linux invokes the backend through Clang and macOS
invokes `llc` directly. Each entry checks capacity before the target
prologue. The check includes space for the ABI red zone and the bridge.
The bridge allocates on the worker stack, keeps the old segment live, and
returns to the old stack before recycling the new segment. A task can cache
one returned segment of up to 16 KiB. The entry also handles scalar and
generator calls without changing their argument or return conventions.

The ABI pass counts integer and floating-point argument registers separately.
It allows six integer registers on x86-64 and eight on arm64. Both targets
use up to eight floating-point argument registers. For a wide synchronous host call,
a generated function rebuilds the outgoing arguments on the worker stack.
The object check routes known compiler-generated library calls through
worker-stack entries. Builds reject unsupported dynamic frames, stack
realignment above 16 bytes, and unknown machine library calls. Native builds
use the matching LLVM installation's `llc`, `llvm-nm`, `llvm-objcopy`, and
Clang. The `--emit-llvm` output precedes these target-specific steps.

On a source abort, the platform unwinder reads the call frames on the worker and
task stacks. The stack gate's DWARF CFI describes the caller's saved registers
on the old stack. The task entry marks its return address as undefined. The
walker stops there after visiting every active stack segment. At build time,
the compiler reads DWARF from the generated object. It stores function-relative
PC ranges, inline callers, and source locations in a read-only section of the ELF or Mach-O executable.
The linker resolves the function addresses. The abort reporter reads the table
in process. The walk reads active frames and then the process exits with code 3.
Normal calls and stack switches require no trace bookkeeping.

Each worker installs an alternate signal stack. An unblocked custom signal handler must
use `SA_ONSTACK` throughout the worker's lifetime. Exception propagation across
stacklets and third-party sanitizers are outside the supported configuration. A synchronous C callback
must return to its C caller without parking.

On some macOS arm64 systems, `longjmp` can set `SS_ONSTACK` on a normal
thread stack. The kernel then delivers the next signal on the interrupted
stack, which can be a small task stack. The [FFI guard](../src/native/foreign.c)
checks the flag when an external call returns and when C enters a callback.
The native gate keeps the call and the check on the OS stack. The interpreter
host runs the same check on its own threads. See the
[Qt probe](../tests/fixtures/qt_signal_stack/README.md) for the system
behavior and the regression test.

**Verification**

```sh
cargo test --no-default-features --test task_execution --test parallel_analysis --test parking_analysis
cargo test --release --test task_completion --test consuming_obligations --test task_api --test task_affinity
cargo test
cargo test --release --test native_scheduler --test native_stacklet --test native_parking --test native_foreign_abi
```

To run the Intel runtime tests on Apple silicon, install Rosetta and run

```sh
SOME_LANG_TARGET=x86_64-apple-darwin cargo test --release --test native_target --test native_scheduler --test native_stacklet --test native_parking --test native_foreign_abi
```

The stacklet fixture checks register and address preservation, stack
alignment, and signal delivery during a nested call. The language tests
check a 48-level indirect call chain, a single large frame, both callback
effects on one higher-order function, and two successive destructor joins.
The scheduler tests exercise early and duplicate wakes, cross-worker
publication, and a join cycle after the last runnable task finishes.
The [handoff tests](../tests/support/native/native_scheduler.c) keep the
original worker busy so another worker must restore the suspended stack.
One case resumes after an event. The other resumes after the task uses its
scheduling budget. The [affinity test](../tests/task_affinity.rs) then checks
that a thread-bound foreign call keeps subsequent execution on that worker.
The large-frame fixture reached a 16 KiB segment at both `-O0` and `-O2`
on macOS 15.7.2 arm64 with LLVM 23.1.1.

The nested-join fixture creates 400 children per process. The following
measurements predate the shared ready queue. On that host,
the median time including startup was 16.86 ms at baseline `c8625be`
(one pthread per child). With the worker pool the medians were 6.63 ms
for one worker, 9.77 ms for two, and 10.57 ms for four. Each measurement
used three warm-ups and fifteen interleaved runs of the `-O2` executable.

## Ownership analysis and memory use

The [`/slice` module](../std/slice/README.md) wraps two opaque reference
targets. A program can reborrow a target but cannot move it out of its
reference. A selection retains the original grant and loses any assumption
that a logical index identifies a physical member. A split transfers the
input grant to two disjoint holders. Repeated calls can assign the same
abstract loan role to several different holders. The
[region checks](../src/analysis/transfer/regions.rs) carry separation
through further selections and splits. A `ViewRoot` guarantee identifies
the backing array of one holder when several arrays share a loan site.
The checker requires evidence for each holder before using disjointness.
The [Rust interpreter](../src/runtime/machine/sequences.rs) tracks the
selected cell identities for each grant. It leaves their values in place.

A loop can store several results of one split site in an array. When
the loop [recombines the slices](../tests/slice_recombine.rs), the growing
prefix and the next item can share a static loan role. The checker requires
two distinct, owned exclusive descriptors. The runtime checks the concrete
loans and ranges before it joins them. A failed join returns both inputs
in argument order.

A matrix cell and its row view share an analysis slot. Replacing the cell
keeps the row membership and source loan in that slot, including when a
[record field holds the view](../tests/row_matrix_analysis.rs). The matrix
retains the lenders of references written into the cell.

The checker counts rows independently of the number of columns. A
[split or append](../tests/row_requirements.rs) records whether each group
can have zero, one, or more rows. An unknown count includes all three
possibilities. Discarding a possibly nonempty group prevents recombination.
An empty group carries no missing rows when it ends.

The [count analysis](../src/analysis/prepare/counts.rs) tracks the source
of `row_count` and `len` through local copies and zero tests. A direct
function call can return a count or an emptiness test when all reachable
returns measure the same shared input. At a join, all incoming paths must
agree on the source. Replacing or exclusively borrowing the owner invalidates
earlier observations. Loop headers and generator suspensions also discard
observations.

A zero row count proves that the measured view has no rows. A zero length
proves that an array is empty if the slice covers the entire array.
An empty subslice does not release the caller from joining the
[remaining tasks](../tests/consuming_obligations.rs).

Before a function can measure a [partially initialized array](../tests/transfer_holes_and_loans.rs),
the checker verifies that each use of the shared input reads only the
length. A function that returns the length can still read an element
before it returns. A foreign call marshals the entire buffer view before
the foreign function runs. A [foreign model](../tests/ffi_models.rs)
cannot grant a length-only exception to its callers.

The [array access checks](unsafe-assumptions.md) keep the selected
element separate from the state of the complete array. A move records
the possible vacancy even when the checker knows the element slot.
After a join, the element can be vacant on only one incoming path.
A write through an unknown index can remove certainty about the
vacancy. Only a matching repair can remove the possible vacancy.
The symbolic pass compares the evaluated index with both earlier
index temporaries and known positions. A guard that excludes index
zero can therefore justify reading another element after `move a[0]`.

The [interprocedural solver](../src/analysis/solver.rs) visits newly created
callees first and orders blocks by reverse postorder within each context.
This lets incoming branches contribute to a join before the solver analyzes
its continuation. Loops and recursive calls can still revisit a point.
Arguments with different possible lenders or callable implementations keep
separate call mappings.

For a direct call with one isolated [read-only record](../src/analysis/boundary/read_only.rs),
the solver can name the lender and its loan by the formal parameter.
Calls with the same input facts then share a context. Each return edge
restores the caller's slot, storage and loan IDs before it applies the
exit facts. A second loan, a partial record or a result that can borrow
from the record keeps the caller's original IDs throughout the call.
See the [call boundary tests](../tests/analysis_boundary_solver.rs).

When a named function becomes a value, [lowering](../src/mir/lower.rs)
constructs an empty environment at the use site. All uses of the same
function share one forwarding body when both the function and the
enclosing scope have no type parameters. Generic uses keep separate
signatures. The [lowering tests](../tests/closures_lowering.rs) check
the body IDs and the source locations of the individual constructions.

The [capture layout](../src/analysis/prepare/captures.rs) follows reachable
constructors and calls. It places compatible closure bodies in the same
layout. A caller with unknown type arguments keeps all possible choices.
Before a generic body uses a narrower layout, the checker verifies that
the concrete arguments belong to the set used to prepare that layout.

At a spawn the solver enters the child once for each distinct input context.
The context records that the child owns its closure environment. This makes
final capture cleanup part of the child's exit. A handle carries a reference
to that context through moves, calls and arrays. At a [join](../src/analysis/solver/tasks.rs)
the solver maps the child result to the destination in the joining function.
It applies each result variant with the corresponding lender updates. A new
exit or an error in the child reschedules its consumers. The solver never
reconstructs the original closure from a handle at a join.

An array with a known layout can keep separate member slots. When the
indices become unknown, [member summaries](../src/analysis/transfer/members.rs)
retain the possible obligations and loans by field path. Selecting one item
keeps the unvisited items live. The [MIR verifier](../src/mir/verify/cursor.rs)
checks that an owned cursor visits each index once and consumes its item.
Only the false edge of that cursor's length test can discharge the remaining
sequence. A `break` to the same exit still owns the unvisited suffix.

When the array has separate element slots, each slice descriptor carries
its origin into the callee context. Two live results of the same slicing
function can share a loan role and have different origins. Copying or
moving the descriptor preserves its origin. The outer offset applies once.
An index into a nested array starts at that array's own origin.
When the solver gives a selected row its own slot, it discards the
offset for the enclosing array. If a reference still targets the outer
array, its column index cannot identify a row.
An unknown outer index can select several rows. The checker retains
the lenders from the selected field of each possible row. See the
[nested array tests](../tests/native_nested_arrays.rs).

An empty array satisfies every condition on all its members. The checker can
therefore keep a guarantee about initialized captures across a loop that
appends functions. It checks possible implementations separately to determine
which captures can actually exist. For enum elements, a payload is absent
only if every possible member excludes it. A write through a dynamic index
can introduce a new payload while leaving earlier loans on other elements.
When a child array has the same recursive type as its parent, both arrays
use the same member paths. A leaf action keeps its captures across each
level. See the [callable](../tests/callable_families.rs),
[variant](../tests/analysis_member_variants.rs), and
[recursive tree](../tests/fixtures/generator_callables/recursive.lang) tests.

The checker also tracks empty arrays by member path. For example, each
record in a row can have an empty array of callbacks. An owned cursor
passes that guarantee to its current item. Replacing one record through
an unknown index invalidates the guarantee for every possible destination.
An unrelated field keeps its own guarantee. The [static view test](../packages/view/tests/static.lang)
combines labels without creating a callable.

An exclusive cursor borrows a row before the loop selects a field. The
checker follows that borrow through local bindings. A direct helper can
take the same row when its body proves that it only accesses fields.
Editing the [window's input queue](../packages/view/core/desktop.lang) preserves
the other fields, including any callbacks and pending tasks. A helper
that moves an element out of a borrowed array must restore that same
position before returning. See the [restoration tests](../tests/analysis_member_restore.rs).

An exclusive reference returned by a field accessor has two roles.
`Targets` identifies the field for later projections. `Suspends` keeps
the original argument borrowed until the returned reference and its
reborrows expire. For example, a [builder](../packages/view/core/builder.lang)
can append a filter through a reference to its settings. The caller
cannot modify a sibling field during the borrow. See the
[returned field tests](../tests/analysis_returned_fields.rs).

Nested callback dispatch follows the selected array and the remaining
field and index steps. Two closures can use one capture position for
different types. The selected closure's concrete capture type determines
whether that position can hold a loan. A scalar read through a captured
reference must be valid for every possible lender. See the
[closure tests](../tests/analysis_closure_shapes.rs).

[Point histories](../src/analysis/point_states.rs) store changes within a
block. A block entry can share an immutable base with other entries in
its context. Several partitions can share one change while retaining
their own guards. Consecutive guarantees of the same kind use one run
of role IDs. A [suspended caller](../src/analysis/context.rs) uses the
same encoding when it reduces storage. A return restores the caller's
full set of guarantees.

A [local transfer](../src/analysis/point_states/local.rs) uses the facts
for its operands and their inline fields when the values are independent.
The ordinary transfer rule checks the selected state. Consecutive steps
can reuse the same dependency index until a dependency changes. The
index includes every partition. A drop or replacement can retire a loan
outside the selected slots if any path lacks a live marker or a holder.
In that case cleanup keeps all possible loan facts. An access through
a reference or an index uses the full state. A terminator takes the
current working copy. The block
history can reconstruct that state on a later visit. A jump forwards
the state without scanning its facts. A branch reads one condition per
partition. The solver accounts for additional copies, joins and cleanup
of an exhausted cursor. [Analysis measurements](../tests/analysis_measurements.rs)
count storage and the expanded facts at program points separately.
[Limit tests](../tests/resource_limits.rs) exercise both explicit budgets
and the [defaults](cli.md#exit-codes).

## Last use and scalar path proofs

[Last-use analysis](../src/mir/liveness.rs) computes the live holders of
borrows by propagating uses backwards through the control-flow graph.
A whole assignment defines a new value. A projected assignment still uses
the base. A move transfers the dependency. A later read, call or explicit
drop keeps the current value live. The analysis follows aliases of a
holder when it can account for their uses. It keeps the holder alive
when an alias can escape.

The compiler inserts `Drop` operations with reason `LastUse` into the
shared MIR. An operation can release a holder only when every feasible
continuation has finished using its value. A successor can release a
holder that another successor still needs. This pass preserves the cleanup
of owned resources and values with destructors. The interpreter, the
capability checker and the native backend use the same MIR.

[Scalar analysis](../src/mir/symbolic.rs) implements the
[automatic scalar rules](semantics.md#automatic-scalar-analysis).
The [expression table](../src/mir/symbolic/terms.rs) gives each input its
own identity and interns equal expressions. The checker constructs only
Boolean and linear integer terms. A query includes the definitions and
integer ranges reachable from its predicate and requested model values.
The [encoder](../src/mir/symbolic/smtlib.rs) emits each definition once.
The [cvc5 session](../src/mir/symbolic/cvc5.rs) isolates each query in
its own assertion scope. Sessions use SMT-LIB 2 and QF_LIA. They run
independently of the Lean proof pipeline.

Only an unsatisfiable counterexample query can exclude an edge or prove
two regions disjoint. A model can suggest a constant index. A second
query must exclude every other value. The [decision table](../src/mir/symbolic/query.rs)
shares results within a body. A small per-thread cache also reuses yes or
no answers for identical closed queries across compilations. It never
stores models. No expression or solver process enters the capability state.

[Conditional lowering](../src/mir/lower.rs) routes each operand of a
short-circuit condition directly to its two continuations. The checker
starts each loop header with arbitrary scalar inputs. Each acyclic region
collects the tests and the effects controlled by each arm. The
[path table](../src/mir/symbolic/paths.rs) distinguishes outcomes at a join
when an arm can affect a resource and a later test shares inputs, directly
or through other comparisons. An effect on a path that already returned
does not reach the join. A branch extends only the feasible histories
that reach it. Each transition maps an incoming history to the successor
history or excludes that edge. Liveness and ownership use the same rule.
The caller saves its history across a call. The callee starts a new one.

For a vacant scalar that the program only assigns and copies, the checker
tracks one initialization condition per binding. At a read or an edge into
a loop header, it checks whether any path can leave the binding vacant.
This avoids a separate resource state for each combination of independent
assignments. A borrow, move or explicit drop requires the full resource state.

The [counter analysis](../src/analysis/guarded_moves.rs) visits eligible
field moves and element reads together. It skips temporaries that each
iteration creates anew. Counters initially distinguish zero from positive
values. If a comparison needs to distinguish two values in the same range,
the pass discards its tentative results and doubles the threshold up to
128. At a block with the same counter values, it intersects the initialized
members. It revisits the block only when this set shrinks. An unknown
choice, call or repeated state ends the search for an exact generator
suspension sequence. The ordinary frame analysis still checks every
possible resume.

Region proofs compare snapshots of half-open intervals at the original
borrow and the later access. They apply to individual accesses through
the same sequence or stable descriptor. They do not authorize relocation
or restore a vacant member. An ordinary dynamic extraction can exclude a
second evaluated index when the checker proves separation. An index
relative to one slice parameter cannot restore a different parameter's
element at the same relative index. A reborrow or a split records its
offset at creation. Releasing an intermediate holder can shorten the
loan chain, but cannot change the position of a surviving view.
When a function returns a new slice, the checker translates its start
to the caller's coordinates. If several starts are possible, a move or
drop records each possible vacancy. A write can restore an element only
at a definite position. If the set exceeds its limit, the checker treats
the start as unknown.

An exclusive parent can delegate two separate fields of an indexed
record. For example, a function can take `&rows[i].text[..]` and
`&mut rows[i].selection` together. The checker compares the field paths
even when the indices can coincide. A prefix overlaps every field below
it. The proof stops at a stored reference. The parent stays suspended
while its child grants are active.

A slice needs a stable source address even when the slice is empty.
An empty slice grants no access to elements. Its address requirement
can still prevent relocation of the source.

After `clear`, the next `push` writes index zero. The analysis tracks
this position within the finite set of prepared array slots. An exclusive
call preserves the position when every returning path agrees. A shorter
array has no cells in the old suffix. A prepared slot there loses its
initialization guarantee. A dynamic access beyond the new end fails the
runtime bounds check. A moved element within the current length still
needs a write to the same position before a read.

An unavailable solver reports I002. An unknown result, a broken connection
or an invalid reply reports I004. Resource exhaustion during preparation
or analysis produces an incomplete result. The checker never discards
required distinctions to meet a query or partition limit. On rejection,
a [separate search](../src/mir/symbolic/counterexample.rs)
can show input values for a possible path in the failing function.
For a conflict with a local borrow, the search follows the holder past
the conflicting access to a later use. The model must satisfy the guards
on that same path. This search cannot affect acceptance.

See the [scalar contract](../tests/symbolic_contract.rs),
[conditional lowering](../tests/structured_conditions.rs),
[loop counters and suspensions](../tests/counter_flow.rs),
[solver failures](../tests/symbolic_failures.rs),
[liveness](../tests/nll.rs), [control flow](../tests/symbolic_paths.rs)
and [sequences](../tests/symbolic_ranges.rs) tests. The
[finite input checks](../tools/fuzz/verify_paths.py) also compare reported
counterexamples with the inputs that trigger each conflict.

## Section 17 decisions

| ID | Topic | Decision | Status | Milestone / condition |
| --- | --- | --- | --- | --- |
| D01 | Target object width | The language target uses a 64-bit `usize`. Host pointer width does not select source semantics, runtime widths, or layout calculations. | Frozen for implementation | M0 |
| D02 | Prelude lookup | Compiler-known intrinsic names and prelude type names are reserved. Ordinary prelude library bodies live in an outer lookup scope; an ordinary source definition with the same name shadows the ordinary body. The registry is the only name-to-intrinsic binding point. | Frozen for implementation | M0 contract; analysis and runtime both dispatch by registry kind/`IntrinsicId` (runtime map built from definitions; direct-program fallback uses the deterministic registry ordinal, never source names or value types) |
| D03 | Completed resume | `next(&mut frame)` on a completed frame returns `Option::None` again. It performs no repeated source cleanup and creates no new loan. | Complete | M6 runtime fixtures and `generator_mobility_precision::mixed_generator_completion_cleanup_is_observable_once`, `generator_mobility_precision::early_return_before_a_later_yield_completes_once`; `generator_runtime::counter_yields_zero_one_two_then_none_twice` |
| D04 | Empty stride layout | A stride layout requires `step > 0`. When `count == 0`, no member index is evaluated and unused `first` values are permitted. Index arithmetic is checked and overflow is a layout `Err`. | Complete | M7 runtime fixtures; `matrix_runtime::empty_layout_allows_unused_first_but_still_requires_positive_step`, `matrix_runtime::matrix_edge_shapes_and_invalid_counts` |
| D05 | `parse_i64` grammar | Input is the complete byte string: an optional ASCII `+` or `-`, followed by one or more ASCII decimal digits. There is no surrounding whitespace, no separators, no radix prefix, and no empty digit sequence. Full input must be consumed. Success is `Ok(value)`; an empty string, sign-only string, non-digit byte, or value outside `i64` is `Err(ParseError::Invalid)`, not an abort. | Frozen for implementation | M5 grammar/runtime fixtures in `intrinsic_dispatch_runtime`, `array_runtime`, and the CLI cases |
| D06a | `remove` signature | `remove<T>(array: &mut Array<T>, index: usize) -> T`. An out-of-range or invalid index aborts; it does not return a recoverable error, because the result type is `T`. The removed element is transferred and the container gap is closed with the documented relocation checks. | Frozen for implementation | M5: implemented; `array_runtime::remove_shifts_left_and_returns_the_removed_element` |
| D06b | `clear` signature | `clear<T>(array: &mut Array<T>) -> void`. It cleans every present member, retains family facts consistent with an empty container, and returns `void`. | Frozen for implementation | M5: implemented, including whole-region cleanup; `array_runtime::clear_destroys_elements_and_retains_the_backing_allocation` |
| D06c | Slice split signature | `split_at<T>(whole: &mut [T], index: usize) -> (&mut [T], &mut [T])` aborts when `index > len`. The two outputs are exclusive views with the same source-slot identity, exact ordered ranges, and no overlap. | Frozen for implementation | M5: implemented; `slice_split` |
| D06d | Slice recombination signature | `recombine_slices<T>(a: &mut [T], b: &mut [T]) -> Result<&mut [T], (&mut [T], &mut [T])>`. `Ok` requires the same source allocation and source-slot identity, `a` immediately before `b` in source order, disjoint/adjacent ranges, complete coverage of the returned `a..b` range, and no surviving child loans on either input. Both inputs are consumed and the result is one exclusive view; no element moves. `Err` returns the original two views in their original order with their loans and authority unchanged. A gap, reverse order, different source, or live child loan produces `Err`, not an abort. The explicit tuple error is the frozen spelling; D06c's earlier `LayoutError` shape is superseded for slice recombination. | Frozen for implementation | M5: implemented; prelude metadata, runtime source-slot/child-loan validation, coarse static SameSource/Separate transfer, `slice_recombine` |
| D07 | Vacant call and loan restoration | An explicit `vacant` marker opts one call target into error-path vacancy. Entry and `Ok` still require `Full`; only the marked `Err` path may report `Vacant`, and independently existing ordinary ancestor obligations survive. An inner `vacant &mut` may be forwarded through a field or target of an ordinary exclusive reference when the enclosing function explicitly repairs the component before its ordinary loan ends. Forwarding through `?` without repair is rejected at the forwarding site. A fresh caller-owned local still requires the explicit `vacant &mut` marker, and ignoring a vacancy-permitting result loses the initialization guarantee. | Complete for explicit repair | M4 fixtures; `vacancy_contracts::vacant_parameter_accepts_an_explicit_marker_and_restores_on_error`, `vacancy_contracts::ordinary_reference_leaving_vacancy_on_error_is_rejected`, `vacancy_contracts::forwarding_vacancy_through_an_ordinary_reference_is_rejected`, `vacancy_contracts::ignoring_a_vacancy_permitting_call_loses_initialization`, `vacancy_forwarding::explicit_repair_forward_through_ordinary_mut_parameter_is_accepted`, `vacancy_forwarding::try_forward_through_ordinary_mut_parameter_is_rejected_at_the_forwarding_site`, `vacancy_forwarding::callable_transform_forward_with_explicit_repair_is_accepted` |
| D08 | Cleanup order | Cleanup uses a dependency-valid order with deterministic ties. A separate whole-region rule handles values whose components cannot be ordered independently. If no verified order exists, preparation rejects the program; declaration order is not proof. | Implemented | M1 baseline, whole-region cleanup, and M6 runtime frame cleanup are implemented and tested; the ordering argument remains local and executable rather than machine-checked |
| D08a | User-defined destruction | A module can bind one destructor to each of its own nominal types. All generic instances share the declaration. A complete value runs the user body before recursively cleaning its owned fields. Moving the value transfers this obligation. | Interpreter | `destructor_declarations`, `modules::exported_guard_runs_its_destructor_at_explicit_drop_and_scope_exit` |
| D09 | Finite boundary quotient | Preparation builds the reached specialization states, rejects a call cycle that visibly grows a constructor around an argument, and rejects nonregular inline nominal layout. Unchanged recursion, finite permutations, finite closed substitutions, and data behind `Box`, `Array`, a reference, or another indirection are admitted. A budget exhaustion is reported as incomplete, never as a regularity proof. | Complete for the implemented finite-state check | M3/M8; `specialization_regularity` unchanged/swap/rotation/closed-substitution, expanding-cycle, inline-recursion, and resource-limit tests |
| D10 | Coverage transport | Fixed group-role coverage masks support split, selection, append, recombination, loop normalization, and boundary projection. Per-field moves and constant-index element children have precise prepared slots; a dynamic index uses a family member unless scalar analysis proves a specific selection. | Implemented for the prepared fixed-role model | The checker uses the prepared roles for layout and membership |
| D11 | Unsafe result order | Use an absorbing unsafe top for a failed required safety check. Unsafe top implies `Bad` and dominates all exits and status observations. Safe nontermination has no exits and carries `MayAbort`; it is not unsafe top. Source abort produces `MayAbort` and no continuing state. An empty exit table is not success. Status propagation preserves failure independently of exits. | Frozen for implementation | Order semantics frozen at M0; executable tests now exist in `tests/abstract_domain.rs` and `tests/transfers.rs` |

## Prelude signatures frozen by D06

These are language-level signatures. M5 chooses the concrete prelude ABI and
adds the corresponding contracts and tests.

```text
fn remove<T>(array: &mut Array<T>, index: usize) -> T
fn clear<T>(array: &mut Array<T>) -> void
fn split_at<T>(whole: &mut [T], index: usize) -> (&mut [T], &mut [T])
fn recombine_slices<T>(a: &mut [T], b: &mut [T])
    -> Result<&mut [T], (&mut [T], &mut [T])>
```

The recombination signature is frozen by D06d. Its error payload is the original
ordered pair of views, so `Err` preserves both inputs without inventing a
`LayoutError` value. The lifetime and ownership encoding in the prelude ABI must
not weaken the explicit error outcome.

## M0 implementation decisions made by this package

These are implementation-level decisions that were not separate Section 17
rows. They remain frozen except where a later milestone extends the behavior;
the status/current-behavior column records what the code does now.

| Topic | Decision | Current behavior |
| --- | --- | --- |
| ID backing | Source, declaration, code, type, schema, role, origin, observation, and solver IDs are `u32`. Runtime instance IDs (`CellId`, `AllocationId`, `LoanInstanceId`, `PermissionId`, `DomainInstanceId`, `GroupInstanceId`, `ActivationId`) are `u64`. | implemented |
| ID overflow | Every allocator returns `Result<Id, IdOverflow>` except infallible convenience methods that document an impractical panic (`SourceMap::intern`, `TypeInterner` constructors). Tests cover the checked `IdCounter` path at `u32::MAX`. | implemented |
| Line/column coordinates | `Span` is a half-open UTF-8 byte range. Internal line/column values are zero-based; human-facing rendering adds one. | implemented |
| Invalid UTF-8 | `SourceMap::add_file` accepts a Rust `String` and therefore cannot receive invalid UTF-8. `SourceMap::add_file_bytes` rejects invalid UTF-8 with `SourceError::InvalidUtf8` before assigning a `FileId`. | implemented |
| CLI ownership of exit | The library never calls `std::process::exit`. `driver::run_cli` returns a structured `CliOutcome`; `main` renders and exits. | implemented; checked by `structural_invariants::library_sources_have_no_exit_todo_or_mutable_global_state` |
| Commands | `check`, `run`, and `dump mir`/`dump schema`/`dump analysis` run the implemented pipeline. A schema dump depends on preparation but not on a successful analysis. `dump expanded` emits the plain, expanded entry module before binding it. | implemented |
| Library entry points | `compile_source` runs parse/collect/lower/finalize; `analyze_main` prepares and tabulates `main`; `check_main` freezes a successful report; `execute_checked` runs the concrete interpreter. | implemented |
| Exit codes | `0` success, `1` source rejected, `2` usage/I/O/resource limit/unsupported, `3` source abort, `4` internal defect. | implemented; unsupported-source exit-2 classification and no exit-4 cascade covered by `driver_classification` |
| CLI default execution limit | `run` installs a finite default `ExecutionLimits { max_instructions: Some(500_000), .. }` instead of `ExecutionLimits::unlimited()`. Exhaustion is `ExecutionOutcome::Incomplete`, CLI exit 2, and the message `instruction limit reached`; bytes written to stdout before the limit are preserved. The library entry points remain configurable and tests may still request unlimited or custom budgets explicitly. | implemented; `DEFAULT_CLI_INSTRUCTION_LIMIT` in `driver`, covered by `cli_limits` |
| Dump format | Mode names and the header `some-lang dump <mode>`, `# source: <name>`, `# format: some-lang-dump-v1` are stable. MIR, prepared schema, and successful analysis dumps are deterministic. A failed analysis dump carries only `analysis rejected` or `analysis incomplete`; a failed schema dump carries `schema dump incomplete`; an unknown dump mode is a structured usage error. None carries a checked-result header or status. | implemented for `mir`/`schema`/`analysis`; `schema_dump`, `resource_limits`, `runtime_byte_views_and_argv::dump_mode_labels_and_usage_failures_are_structured` |

## M2-M4 decisions added by this package

| Topic | Decision | Status |
| --- | --- | --- |
| Closure environment hidden argument | A callable call passes a hidden first argument with `ArgumentConvention::CallableEnvironment`. It has type `InternalType::CallableEnvironment` and is treated as an exclusive package handle. A capture place is `env.Dereference.TupleField(index)`; reads, moves, borrows, assignments, and compound assignments use the same projection path. Preparation records positional K-schema environment fields in capture order with independent slots, storage, allocation, and selection roles so analysis can move and restore individual captures across calls. | Implemented for prepared callable families; callable analysis and runtime dispatch covered by `closure_analysis`, `closure_runtime`, and `callable_families` |
| Internal `CallableEnvironment` type | `CallableEnvironment` is an internal `TypeTerm`/`TypeKind`, not a source-spellable nominal type. It carries a closure environment package through MIR verification, lowering, analysis, and runtime call boundaries. | Implemented; not a source type |
| String constants | A string literal lowers to a shared reference to a `u8` slice. Each distinct `ConstantId` allocates one storage cell per machine execution and reuses it; the storage is never source-dropped. Distinct literals have distinct storage. | Implemented; "program lifetime" means machine-execution lifetime, not a second static pool |
| Abort exit behavior | Source `abort()` produces `ExecutionOutcome::Aborted`, CLI exit 3, a plain notice (not an error diagnostic), and no language cleanup or `StorageDead`. A prior capability `Bad` before abort remains an ordinary rejection (exit 1). | Implemented; covered by `driver_classification::abort_run_is_not_an_error_and_preserves_stdout` |
| Unsupported features | A structured unsupported-feature rejection (`NotImplemented`/`I003`) maps to CLI exit 2 and stops the pipeline before finalization, verification, or analysis. Lowering emits one deduplicated `I003` per unsupported construct. Execution-level `Unsupported` also maps to exit 2. | implemented; covered by `driver_classification` |
| Intrinsic registry dispatch | `CallTarget::Intrinsic(IntrinsicId)` is the MIR binding. Lowering attaches the registry ID. Analysis and runtime dispatch must use the registry entry, not recover behavior from names or argument/destination types. `execute_checked` builds the runtime map from the collected definitions. | implemented and tested for analysis and runtime (`analysis_loans_and_dispatch`, `intrinsic_dispatch_runtime`) |

## M5 array, slice, range, and intrinsic decisions added by this package

These decisions describe the current executable subset. Per-field moves and
constant-index element children are precise. A dynamic index can select a
specific member under a guard. The checker can also prove that two evaluated
indices differ without determining their values.

| Topic | Decision | Status |
| --- | --- | --- |
| Array literal shape | `[a, b, c]` defaults to owned `Array<i64>`; an expected `[T; N]` selects an inline array and requires exactly `N` elements; an empty literal needs a contextual element type. Inline arrays are aggregate components; owned arrays are handles. | Implemented; `arrays_lowering`, `inference` |
| Owned array representation/backing | `Array<T>` owns an `ArrayBacking` allocation with element cells in index order. Moving the handle preserves cell identity. When the backing is full, `push` checks surviving loans, doubles the capacity (starting at one), and relocates the elements to a new backing. An append within capacity preserves existing cells. Removal shifts survivors left in the same backing. `clear` cleans the elements and retains the empty backing. | Implemented; `array_runtime` |
| Byte slice append | The internal `__append_bytes` operation borrows the destination array exclusively and the source slice for reading. It computes the capacity of repeated pushes before it moves any storage. The native backend copies the slice in one block. Rust and Lean preserve the same element order and capacity. | Implemented. See [`bytes::append`](../std/bytes/README.md#append) and [the capacity contract](../lean/Examples/Contracts/Bytes/Append.lean). |
| Index places | `Projection::Index(local)` stores an index evaluated once before the access. The base is dereferenced when it is a reference. Indexing works on owned array handles, inline arrays, and slice-view references. A negative index or index at/above the length aborts as a bounds failure; the analysis marks every index/subslice place as possibly aborting and does not prove static bounds. | Implemented; `arrays_lowering`, `array_analysis`, `array_runtime` |
| Slice places and bounds | `Projection::Subslice { start, end }` stores optional evaluated bound locals. An omitted start means zero and an omitted end means the sequence length. A negative signed bound, a value that does not fit `usize`, `end > len`, or `start > end` aborts as a bounds failure. A slice reference carries its explicit element-cell range, length, and element type; an empty slice uses a stable handle cell. `split_at`/`recombine_slices` use the same explicit element-range view metadata, and `single_bytes` reuses the fixed split roles on each loop iteration. | Implemented for bounded subslice places, split/recombine, and the `single_bytes` loop |
| Slice recombination model | Each view records its source slot, element cells and offset. `split_at` preserves the source identity on both halves. The checker requires two distinct, movable exclusive descriptors and retains the dependencies of both inputs. The runtime checks source identity, adjacency, concrete loan identity and live child loans. A successful join creates one exclusive loan over the union and leaves the elements in place. | Implemented; `slice_recombine` |
| Range `for` codegen | `for (pattern in start..end)` is half-open with step one. Both bounds are evaluated once in written order, must resolve to the same integer type, and the item pattern must be irrefutable. Lowering uses an internal index local, tests `index < end` before the body and before each increment, branches body/exit, and adds a finalized integer constant `1` in the increment block. Because the test precedes the increment, the last increment reaches `end` but does not pass it. `break` targets the exit cleanup; `continue` targets the increment. Empty and reversed ranges execute no iterations. Non-iterable sources remain a structured rejection. | Implemented; `for_range_lowering` |
| Collection `for` lowering | A `for` over a shared/exclusive slice reference, a `&Array`, or an owned/inline array evaluates its source once and obtains its length through the `len` intrinsic. Lowering uses one index local tested against the cached length, indexes the source place, and makes the item a shared/exclusive element reference for borrowed sources or a move of the indexed element for owned sources. The loop body is a scope, so each item loan ends before the next iteration; `break` targets exit cleanup and `continue` targets the increment. The item pattern must be irrefutable. | Implemented for the documented sources; `iteration_lowering`, `owned_iteration_analysis` |
| Element precision and dynamic indices | A provably constant index over an array with a statically known length resolves to one prepared element child slot, so distinct child moves and repeated same-child moves are precise. A dynamic index remains one family member keyed by the index local; a second ordinary dynamic move is rejected statically unless the analysis can prove the keys distinct. The synthetic loop cursor advances through one fixed role without allocating per-iteration identities. | Implemented; `element_precision`, `dynamic_index_analysis`, `owned_iteration_analysis` |
| Slice `split_at` and `single_bytes` | `split_at(&mut [T], index)` aborts when `index > len`; it consumes the input reference and produces ordered exclusive prefix/suffix child loans with the same source-slot identity and no overlap. Empty halves keep a stable handle cell. Preparation reserves one fixed prefix/suffix loan-role pair per call site, reused on loop backedges, so `single_bytes` (repeated one-byte `split_at` plus `push`) checks, runs, and produces three one-byte views without abstract role growth. | Implemented; `slice_split` |
| Field and dereferenced projection precision | Direct record, tuple, and enum values have deterministic child slots for declared fields. Moving or dropping one field vacates only that child and its subtree while siblings remain precise; a conditional move removes the parent whole-`Full` guarantee and a repeated same-field move is rejected. A projected place starting with `Dereference` resolves the unique loan target and selects declared fields on that target, preserving the ordinary exclusive-reference whole-target restoration contract. | Implemented; `field_precision`, `reference_field_precision`, `acceptance_contracts` conditional-join test |
| `parse_i64` runtime | The runtime consumes the exact byte argument, applies the D05 grammar, and builds an ordinary `Result`: `Ok(i64)` or `Err(ParseError::Invalid)`. Parse failure never aborts. The result layout is resolved from installed prelude definitions, and CLI `run` attaches both the intrinsic registry and this prelude metadata. | Implemented; `intrinsic_dispatch_runtime`, `array_runtime` |
| Milestone regression suites | `driver_classification`, `analysis_loans_and_dispatch`, `intrinsic_dispatch_runtime`, `array_runtime`, `array_analysis`, `iteration_lowering`, `owned_iteration_analysis`, `slice_split`, `slice_recombine`, `closure_analysis`, `closure_runtime`, `generator_analysis`, `generator_mobility_precision`, `generator_runtime`, `partition_labels`, `vacancy_contracts`, `matrix_runtime`, `matrix_full_runtime`, `acceptance_contracts`, `concrete_abstract_validation`, `specialization_regularity`, `analysis_measurements`, and `resource_limits`. | present and passing |

## M6-M8 decisions added by this package

| Topic | Decision | Status |
| --- | --- | --- |
| Generator frame model | A generator constructor creates a distinct frame value in `Initial` (state 0) and does not execute body operations. Each `yield` has its own suspension state; `Completed` is the first positive state not named by a `Suspend`, so an early return may complete before a later source yield. `next(&mut frame)` transitions between these states: `Some` per reachable yield state, and `None` for completion. Completed resume returns `None` again without repeated cleanup or a new loan. | Implemented for the supported frame subset; `generator_mobility_precision`, `generator_analysis`, `generator_runtime` |
| Generator internal/yield loans | Construction installs a persistent internal loan held by the frame. It need not target the frame root, so by itself it does not pin the payload address. Each yield state projects only that state's saved/self-borrow loans and external targets onto the caller; a yielded item is a per-resume child loan with the internal loan as parent. A surviving yielded item blocks conflicting re-entry and frame drop; ending it restores access. | Implemented; `generator_mobility_precision`, `generator_analysis`, `generator_runtime` |
| Generator mobility per frame state | Movement is decided per active partition. A suspended inline frame with a live self-borrow targeting its own storage blocks movement; a suspended inline frame holding only external caller loans moves between yields. `Initial`, non-self-borrowing yield states, and `Completed` move; completion carries `FrameCompleted` to the destination. A Box handle move relocates only the handle, while unboxing relocates the payload and follows payload address rules. A yielded reference into frame storage pins the frame only while the item lives. | Implemented; `generator_mobility_precision::scratch_internal_borrow_blocks_inline_movement_after_item_drop`, `scratch_box_handle_move_and_unbox_follow_payload_addresses`, `scratch_completed_inline_frame_moves_and_runs`, `external_lender_only_frame_moves_between_yields`, `external_lender_box_handle_and_unbox_are_allowed_while_suspended`, `mixed_generator_moves_in_states_without_a_self_borrow`, `mixed_generator_rejects_a_move_from_the_self_borrowing_yield_state` |
| Closure environment field schema | Explicit captures follow source order and implicit captures follow first resolved use. Each position has a slot, storage footprint, allocation role, and selection role. Calls map nested captures in both directions. On return, the holders in the exit state replace the previous holders even when a capture stays full. | Implemented in `closure_analysis`, `closure_runtime`, and `callable_families` |
| Function choices | A local of type `fn` has a partition coordinate for the selected body. Repeated calls use that choice until the holder changes. Implementation facts retain generic bindings. A dynamic call through an array considers the entire family. Moving one element into a local partitions the new holder by body and leaves the array's other candidates intact. | Covered by `closure_analysis`, `callable_families`, and `concrete_abstract_validation` |
| Matrix group coverage and runtime validation | Preparation reserves one domain port, source-domain loans, element-child loans, storage roles, an allocation role, group roles, and selection roles per matrix/row intrinsic site. Transfers track `BelongsTo`, `SameSource`, `Separate`, cardinality, live-child-loan facts, and fixed coverage masks through loops and call boundaries. Exact layout, bounds, and membership are validated by the runtime per spec. | Implemented; `coverage_loops`, `coverage_boundaries`, `matrix_runtime`, `matrix_full_runtime` |
| Matrix/row runtime validation | `matrix_from_values`, `matrix_rows`, `row_count`/`column_count`, `split_rows`, `take_row`, `append_rows`, `try_row_layout`, `element_mut`, and `recombine_rows` execute with checked dimensions, bounds, source identity, membership, and live-loan rules. `row_pipeline` checks and runs with byte-identical stdout. | Implemented at runtime; `matrix_runtime`, `matrix_full_runtime`, `row_matrix_analysis` |
| Row index table capacity | The interpreter supports up to 1,048,576 entries per row membership table (8 MiB of indices). `matrix_rows` returns `Incomplete(Capacity)` before allocating a larger table. The limit applies to zero-column matrices because each row still has a distinct identity. | Implemented; `matrix_runtime` |
| Specialization regularity | Preparation admits unchanged recursion, finite permutations, finite closed substitutions, and opaque `Box`/indirection boundaries; it rejects visible constructor growth and nonregular inline layout. Budget exhaustion is an incomplete preparation result, never acceptance. | Implemented (D09); `specialization_regularity` |
| Differential coverage | At each sampled boundary, validation checks every observed `may` fact and every abstract `must` fact, including facts about compiler temporaries. A live concrete loan without a prepared role fails validation. | Implemented; `concrete_abstract_validation` |
| Schema dump | `dump schema` dumps the prepared body-shape table, including locals, places, field and element child schemas, footprints, storage roles with deterministic storage origins, allocation roles, loan roles with loan origins, fixed selections, group roles and masks, domain ports, boundary ports, frame slots/states, and cleanup sets. It uses ordered maps only, is deterministic, and does not require a successful capability analysis. | Implemented; `schema_dump`, `resource_limits` |
| Validation correspondence | Observation projects concrete storage, loans, permissions, and holders into `MayObs`/`MustObs`; correspondence requires may coverage and must support at a reachable selected partition. Loan instances sharing one origin remain distinct. | Implemented and sampled; `concrete_abstract_validation` |
| Plan 15.3/15.4 acceptance regressions | `acceptance_contracts` asserts the remaining matrix trace claims (exact matrix, classifier count, zip order, source-write count/authority, table release, tail write, and a fresh full view after recombination with no classifier rerun) plus late waiter status, third-caller separation, conditional vacancy and moved-field joins, ignored-value cleanup, lender/descriptor negatives, and consumed-callable rejection. Static matrix acceptance tracks fixed coverage masks; exact layout/membership remains runtime-authoritative. | Implemented; `acceptance_contracts` |
| Measurement and full limit bookkeeping | Representative accepted programs pin deterministic context/waiter/partition/fact/work counts for small stable cases; `row_pipeline` uses sanity bounds plus exact repeated-run equality. Every preparation, inference, analysis, and execution limit produces a structured incomplete result and never a checked/returned result. | Implemented; `analysis_measurements`, `resource_limits` |

## Audit-fix decisions (source, runtime, and documentation)

These decisions record the rules pinned by the strict adversarial audit. They
extend the earlier milestones and are not machine-checked proofs; each cites the
executable contract that backs it.

| Topic | Decision | Status and evidence |
| --- | --- | --- |
| Index/slice base dereference | An index or slice base that is a reference to an indexable container dereferences one reference level automatically. `view[i]` and `&view[1..3]` are therefore accepted for a sequence view, and `(*view)[i]` remains an equivalent explicit spelling. The rule also applies when the reference comes from a pattern binding, a record or tuple field, or a function return. It is narrow: field access, calls, and arbitrary projection chains do not gain implicit dereference. | Implemented; `arrays_lowering::slice_references_are_dereferenced_for_index_and_range_places`, `array_runtime` index/slice tests, `docs_conflicts::index_and_slice_bases_auto_dereference_one_reference_level`, `frontend_bindings_and_types::auto_deref_applies_to_pattern_field_tuple_and_return_references` |
| Exclusive-reference parameter reborrow | An exclusive-reference parameter is reborrowed when passed directly as an exclusive-reference argument, including a reference parameter of a prelude operation. A local that merely holds an exclusive reference still requires explicit `move` or an explicit child borrow. There is no general automatic reborrow for locals, stored fields, or other expressions. | Implemented; `type_aggregate_and_callable::reference_parameters_reborrow_for_calls_and_intrinsics`, `reference_result_typing::missing_move_is_the_only_primary_reference_diagnostic`, `docs_conflicts::exclusive_parameter_reborrow_is_allowed_but_locals_still_need_move` |
| Discarded expression statements | Expression statements must produce `void` or `never`. The compiler checks the inferred type after defaulting. `let _ = expression;` explicitly discards the value and runs its cleanup before the next statement. | Implemented; `type_aggregate_and_callable::explicit_discard_evaluates_and_cleans_up_before_the_next_statement`, `acceptance_contracts::an_ignored_owned_value_is_still_cleaned_at_scope_exit`, `docs_conflicts::expression_statements_require_explicit_discard` |
| `move`/`drop` operand place requirement | The language requires the operand of `move` and `drop` to be a place. A literal or other non-place expression is a source error; no placeholder `void` value is installed. | Implemented; `lowering_places_and_calls::move_drop_and_unknown_constructors_are_source_errors`, `frontend_bindings_and_types::move_and_drop_require_places`, `lowering_source::move_read_and_borrow_have_distinct_operations` |
| Explicit moves at value sinks | A noncopyable value must be written `move place` when it enters an aggregate field or element, a variant payload, a by-value pattern subject, or a `?` operand. Ordinary use of a noncopyable place at these sinks is rejected with a move-required source diagnostic. | Implemented; `type_moves_and_vacancy::implicit_moves_into_aggregates_and_try_are_rejected`, `type_moves_and_vacancy::explicit_moves_into_aggregates_and_try_still_work` |
| Implicit closure capture | An implicit capture is `name = name` under ordinary value rules: a copyable source is copied at creation and a noncopyable source needs an explicit `move` or borrow. An implicit capture is a value snapshot, not a hidden shared reference. | Implemented; `closures_lowering::implicit_capture_builds_environment_and_callable_call`, `never_and_callable_values::copyable_scalar_capture_closure_copies_dispatch_independently`, `docs_conflicts::implicit_closure_capture_is_a_value_snapshot` |
| Never-bottom and callable variance | `never` is bottom at value sinks, including aggregate fields, arguments, results, `return`, closure bodies, and yields. Parameters are contravariant, results are covariant, and `never` is bottom in the callable order, so a `never`-returning function can satisfy an ordinary callable result and a function accepting an ordinary value can satisfy a `never` parameter. The reverse directions are rejected. | Implemented; `type_never_closures_patterns::never_is_bottom_across_value_lists_and_control_contexts`, `type_moves_and_vacancy::never_is_bottom_in_later_positions_and_other_sinks`, `type_never_closures_patterns::callable_never_variance_is_sound_in_both_directions` |
| Recursive pattern exhaustiveness | Exhaustiveness is structural and recursive through tuple components and variant payloads. A literal payload such as `Option::Some(5)` covers only that value; the remaining finite cases or `_` are still required. Boolean payloads may be enumerated. | Implemented; `pipeline_pattern_and_never::refutable_closure_match_payload_is_not_exhaustive`, `pipeline_pattern_and_never::irrefutable_closure_match_payloads_still_prove_coverage`, `type_never_and_patterns::nested_and_product_pattern_coverage_is_recursive` |
| Immutable binding and exclusive descriptors | Only a mutable binding may be reassigned, take an exclusive borrow of its owned value, perform projected writes through an owned field, tuple slot, index, or box payload, `push` into an owned array, or call a closure that performs closure-environment mutation. An immutable binding may own an exclusive reference and write through it, but changing the descriptor itself needs a mutable binding. While that loan is live, the lender cannot be read, written, or moved. A shared reference to an exclusive descriptor neither duplicates nor grants that authority. | Implemented; `frontend_bindings_and_types::immutable_bindings_reject_owned_mutation_and_exclusive_borrows`, `frontend_bindings_and_types::immutable_bindings_still_allow_reference_writes`, `type_moves_and_vacancy::immutable_owned_bindings_reject_projected_writes_borrows_and_push`, `analysis_reborrow_loans::parent_access_is_suspended_by_a_live_child_reborrow`, `acceptance_contracts::an_immutable_binding_owning_an_exclusive_descriptor_can_mutate_its_referent` |
| Parser depth guard | Parsing is bounded by a recursion-depth guard. Exceeding it produces a structured resource-limit diagnostic and exit 2 rather than a host stack failure or an internal defect. | Implemented; `frontend_cli_diagnostics::deep_parentheses_report_a_structured_resource_limit`, `frontend_parser_and_bindings::deeply_nested_parser_inputs_exit_two_without_aborting`, `frontend_bindings_and_types::deep_parser_inputs_are_rejected_without_host_stack_overflow` |
| Recovered syntax | `parse_source` and `parse_lexed` return the syntax tree, transformation sites and diagnostics together. The parser leaves a following declaration in place when a closing brace is missing. The diagnostic links the insertion point to the opening brace. | [Parser recovery tests](../tests/frontend_recovery.rs) |
| Checks after a body error | The driver retains callable signatures after body errors. It checks independent bodies when the declarations are valid. Unexpanded sites and parser limits stop recovery. The driver discards partial drafts before MIR finalization. | [Cross-stage recovery tests](../tests/frontend_recovery.rs) |
| Frontend grammar and diagnostics | Closure parameter lists accept a trailing comma, and a block or control-flow statement may carry a trailing semicolon. Wildcard declarations require an initializer (`let _ = expr;` or `let @_ = expr;`). Unknown constructors and record types are source unknown-name errors. User diagnostics use source type names and never expose internal `TypeId`/`TypeVarId` values, and unknown dump modes are structured usage errors. | Implemented; `frontend_parser_and_bindings::closure_trailing_comma_and_bare_block_semicolon_are_accepted`, `frontend_bindings_and_types::closure_parameters_allow_trailing_comma_and_bare_block_statements`, `frontend_bindings_and_types::unknown_constructors_are_source_errors`, `frontend_bindings_and_types::user_diagnostics_do_not_expose_internal_type_ids`, `runtime_byte_views_and_argv::dump_mode_labels_and_usage_failures_are_structured` |
| Byte output and parsing | The `/fmt/raw` module writes an explicit byte slice without a newline. `parse_i64` reads only the supplied byte view. A parse error returns a `Result::Err` value. | Implemented; `print_and_abort::raw_output_writes_exact_bytes_without_a_newline`, `print_and_abort::repeated_writes_preserve_shared_views`, `docs_conflicts::raw_output_and_parse_accept_byte_views`, `intrinsic_dispatch_runtime::source_level_parse_i64_runs_through_the_driver`, `intrinsic_dispatch_runtime::cli_parse_i64_out_of_range_invalid_and_empty_are_err` |
| Loop temporary cleanup | Compiler-created temporaries in a loop body, including reused call destinations, are scoped to the iteration, use fixed prepared roles, and are cleared/cleaned on the backedge and on `break`/`continue` exits rather than leaking a stale value into the next iteration. | Implemented; `runtime_byte_views_and_argv::reused_compiler_temporary_call_destinations_are_cleared_in_loops`, `e2e::loop_body_reusing_temporaries_checks_and_runs`, `for_range_lowering::break_cleans_the_body_scope_and_targets_the_exit_block`, `iteration_lowering::break_and_continue_end_the_item_loan_each_iteration` |
| Partial aggregate initialization and drop | A mutable binding may be initialized component by component. Present components are tracked independently, so partial cleanup skips vacant components, including inline array elements, while a partial error-path vacancy summary still reaches the caller for explicit repair. | Implemented; `runtime_byte_views_and_argv::componentwise_initialization_runs_and_partial_drop_skips_vacant_components`, `analysis_loops_closures_vacancy::vacant_partial_component_err_summaries_reach_the_caller` |
| Box payload restoration through the vacated target | Moving a payload out through `*box` vacates the payload slot but keeps the allocation usable through the surviving handle. A later assignment through the same handle, an exclusive reference to it, a field, or an array element restores the payload at the same slot. A second payload move or use after the handle is moved or dropped is rejected. | Implemented; `analysis_matrix_box_generators::a_moved_box_payload_can_be_restored_by_assignment`, `analysis_loops_closures_vacancy::box_payload_can_be_restored_after_a_move`, `runtime_box_payload_restore::box_payload_restoration_through_references_and_fields_is_checked_and_runs`, `runtime_box_payload_restore::array_element_holes_remain_reinitializable_after_a_move` |
| Matrix source and coverage witness | Each runtime matrix value has its own allocated source origin; equal construction sites do not make different matrices one source. Split/append/recombine require a matching source-instance witness. Fixed group-role coverage masks are tracked through loops and boundaries, while exact layout, bounds, membership, adjacency, and stale partial coverage remain runtime-validated. Runtime authority also keeps cross-domain append, unboxing a boxed matrix with a live view, and stale-coverage recombination as runtime errors rather than silently succeeding. | Implemented; `prelude_registry_identity::matrix_domains_use_allocated_origins_not_a_fabricated_zero`, `analysis_matrix_and_generators::matrix_append_requires_a_source_instance_witness`, `analysis_mutation_soundness::recombination_requires_a_source_instance_witness`, `runtime_byte_views_and_argv::cross_domain_matrix_append_remains_a_runtime_error`, `runtime_byte_views_and_argv::box_matrix_unbox_with_a_live_view_remains_a_runtime_error`, `runtime_byte_views_and_argv::stale_partial_coverage_recombine_remains_a_runtime_error`, `coverage_loops::partition_rows_loop_exports_exact_ab_coverage_and_recombines` |
| External-yield frame relocation | Loans that target only caller/external storage do not pin an inline generator frame, even while a yielded item is live. A saved self-borrow into frame storage pins the suspended state even after the yielded item ends. A yielded reference into frame storage pins only while that item survives. A `Box` handle move leaves the payload address unchanged; unboxing follows payload address rules. | Implemented; `generator_mobility_precision::external_yield_allows_the_suspended_move_while_the_item_is_live`, `generator_mobility_precision::external_lender_only_frame_moves_between_yields`, `generator_mobility_precision::scratch_internal_borrow_blocks_inline_movement_after_item_drop` |
| Generator frame instances and array-of-frame behavior | Each constructor call is a distinct frame instance, and resume/movement are refined per suspension state. Arrays of frames keep per-element state: resuming one element does not advance a sibling, pushing an external-lender sibling is allowed, moving the array handle preserves a suspended frame payload, and growth that would relocate a suspended self-borrowing frame is rejected. | Implemented; `analysis_false_rejects::interleaved_sibling_frames_from_one_body_are_distinct`, `analysis_false_rejects::frames_in_owned_arrays_resume_twice_and_push_siblings`, `analysis_callable_never_and_resume::generator_growth_and_reentry_with_a_live_child_are_rejected`, `generator_runtime::moving_an_array_handle_preserves_a_suspended_frame_payload`, `generator_runtime::array_growth_that_relocates_a_frame_with_an_internal_loan_is_rejected` |
| `void` value binding | A block producing no value, a call that returns `void`, and an `if` whose continuing branches are `void` may initialize a `void` binding. Binding or materializing the value runs the expression normally and stores no payload. | Implemented; `frontend_void_and_abort::void_values_can_be_bound_and_stored` |
| Immutable descriptor referent writes | An immutable binding may hold an exclusive reference and write through it because the referent, not the descriptor, is mutated. This includes an exclusive reference reached through an immutable field (`*q.r`), one stored in an immutable box (`*(*c)`), and a pattern-bound `split_at` half (`l[1]`). Reassigning the descriptor, taking `&mut` of an owned value, projected writes through owned storage, and `push` still require `@`. | Implemented; `frontend_void_and_abort::immutable_descriptors_can_write_through_their_referents`, `frontend_void_and_abort::owned_mutation_and_descriptor_reassignment_stay_rejected` |
| Diverging initializer block | A `let` right-hand-side block that ends in `abort()` has type `never` and type-checks through the never-bottom rule. No store occurs on that path; execution aborts instead of leaving the binding with an unresolved type. | Implemented; `frontend_void_and_abort::abort_inside_a_let_rhs_terminates_instead_of_leaving_unresolved_types` |
| Array element holes across boundaries | A moved element hole propagates through an exclusive `&mut` helper and through a returned array; a conditional restoration leaves the result may-be-vacant rather than full. The caller may repair, `push`, remove a different element, or call `len(&a[..])` because length does not read elements. Reading or removing the still-vacant element is `Bad`. | Implemented; `analysis_element_holes::helper_element_holes_reach_the_caller_and_can_be_repaired`, `analysis_element_holes::helper_element_holes_stay_rejected_when_read_directly`, `analysis_element_holes::returned_array_hole_conditional_restore_is_selected_by_the_call`, `analysis_element_holes::a_hole_survives_push_and_len_only_observes_the_length` |
| Shared reborrow of disjoint split halves | Two `split_at` halves own disjoint targets, so a shared reborrow of each half (`&*l`, `&*r`) is independent and ends with its use or scope. Printing or reading both halves in turn retains no loan on the other half and does not consume the exclusive descriptor. | Implemented; `analysis_element_holes::shared_prints_of_disjoint_exclusive_halves_do_not_retain_loans` |

### Generator frame-state partitioning (M6 precision update)

The generator analysis partitions each caller-visible frame value by the body's
static frame states instead of joining every suspension exit at a resume:

- `Initial` is state 0, the constructor entry. Construction installs the frame's
  presence/ownership facts and the persistent internal loan, but executes no body
  operations and installs no suspension-derived self-loan. A constructor summary
  therefore carries only the `Initial` partition.
- Each `Suspend` terminator names a yield state. `FrameValueSchema` gives every
  caller frame slot a fixed partition position labeled `Inactive`, `Initial`, the
  unique yield states, and `Completed`. A resume reads the current label, walks
  the static control flow from that state's continuation until the next
  suspension or completion, and produces one `Some` successor per reachable yield
  state plus a `None` completion alternative only when the walk can complete or
  the frame is already completed.
- A suspension exit is recorded against its state. Projection onto the caller
  keeps that state's body-local self-borrows (as children of the persistent
  internal loan), preserves external caller targets, removes the yielded item's
  own child loans from the persistent summary, and installs only the selected
  state's facts. Distinct yield states are not joined with each other; exits that
  share one state are joined within that state.
- When a generator yields a closure, the checker maps the implementation and
  its captures to the matching field of `Option::Some`. The checker uses the
  instantiated generator layout for generic arguments. A captured borrow
  can still prevent the next resume. The [yielded closure tests](../tests/fixtures/generator_callables/README.md)
  cover direct calls and calls after collection.
- Two frames of the same generator can stop at different yields. Each frame
  records the origin of its own saved borrows. Moving a box or a containing
  record transfers the frame state along the same field path. Resuming or
  dropping a sibling cannot end those borrows. The [frame tests](../tests/generator_mobility_precision.rs)
  check both the operation that would move the payload and the source of
  the conflicting borrow.
- Movement is decided per current partition. A suspended inline frame whose live
  self-loans target its own storage or require its address cannot move. A
  suspended inline frame holding only external caller loans can move, including
  while a yielded item into caller storage is still live. The `can_write` or
  `FrameCompleted` fact makes self-held loans movable (exempt from the address
  requirement), so not-yet-externally-suspended and completed frames can move. A
  Box handle move relocates the handle cell, not the payload; unboxing relocates
  the payload and follows payload address rules.
- Completion releases the frame and child loan holders, merges the body
  completion state so loans the body keeps alive survive, records
  `FrameCompleted`, and restores read/write access. Re-resuming an already
  completed frame returns `None` without repeating cleanup or creating a loan.

Remaining conservatism is explicit: unknown or ambiguous frame-target resolution
is structured unsupported rather than guessed, and state summaries depend on the
prepared frame roles. This is a local simulation argument backed by tests, not a
machine-checked whole-frame proof. Dynamic-index distinctness, callable dispatch
ambiguity, and matrix runtime layout remain conservative or runtime-authoritative
as described below.

## Remaining design and proof gaps

- An unresolved dynamic index still denotes a possible member of the whole
  sequence. Loop iterations and unknown view offsets can hide the distinction
  between two members. The checker then rejects a second move that might
  select a vacant member.
- Coverage transport is implemented for the prepared fixed group-role masks,
  including loop normalization and call-boundary projection. General
  source-indexed rewriting beyond those prepared roles is not claimed.
- Matrix static analysis tracks source/separation and fixed coverage masks where
  group roles are known. Exact layout, bounds, and membership remain
  runtime-authoritative per spec; the static model does not duplicate that exact
  calculation and no complete static matrix proof is claimed.
- Generator resumes use per-frame-state partitions (`Initial`, each yield,
  `Completed`) and movement is decided from the active state's self-borrow
  address requirements; distinct yield states are not joined with each other.
  Unknown or ambiguous frame-target resolution is structured unsupported rather
  than guessed. Recursive generator construction and iteration schemas remain
  outside the supported subset. Frame preservation is argued locally and tested,
  not machine-checked, and the runtime remains authoritative for body execution.
  Dynamic-index distinctness, callable dispatch ambiguity, and matrix exact
  layout/membership remain conservative or runtime-authoritative as noted above.
- A dynamic call such as `rows[i].handler()` considers the `handler` field of
  each possible row. Each candidate keeps its capture storage. When a call
  transfers an owned array and erases its length, the checker groups candidates
  and captures by field path. It can then reject separate uses of two indices
  if one use consumes a capture. Replacing a callback through an unresolved
  element requires a more precise storage location and is rejected.
  For a generic field, preparation substitutes the parameter and result
  types and looks up the interned signature. This preserves the field path
  when a helper calls the handler through a borrowed slice.
  A missing implementation still produces `I003`. A moved callable or a
  consumed capture produces a capability diagnostic.
- [Owned interfaces](syntax.md#interfaces-implementations-and-receiver-selectors)
  use one box containing a tagged payload. The closed program determines the
  concrete variants. The largest variant affects allocation size. Building
  the tag before allocation keeps the box handle uniform. Borrowing a payload
  produces an ordinary dynamic reference to the active variant. The
  [dispatch tests](../tests/interface_dynamic.rs) check cleanup, exclusive
  access through indexed boxes, surviving loans and thread markers.
- A [shared payload](semantics.md#67-in-place-package-handoff) can receive
  a replacement callback through any retained handle. The checker groups
  publications by payload type, allocation site and initial resource facts.
  These facts include callback bindings, borrowed fields, empty resource
  arrays and inactive payloads. Repeated allocations at one site can share
  a summary. See the [publication tests](../tests/analysis_shared_payload.rs).
  A claim inherits the handle's external loans as a set. When several
  lenders are possible, the checker can reject an operation that requires
  one definite target.
- Vacancy forwarding through an ordinary reference is accepted only when the
  enclosing function explicitly repairs the component before the ordinary loan
  ends. Forwarding through `?` without repair is rejected. This is a local
  repair contract, not automatic vacancy propagation.
- Some statically conservative rejections are deliberate because the runtime
  rejects the same operation: array-remove with a live sibling element loan, and
  matrix-owner-view moves where the matrix owner or a containing aggregate moves
  while a view of it is live. Ending the conflicting loan restores the accepted
  shape, and exact matrix layout/bounds remain runtime validation.
- Each target uses `main` as its capability root. Each transformation is a separately checked program with a synthetic root.
  All bodies are type-checked, but a body not reachable from `main` does not
  receive a capability summary, so it cannot contribute an unreachable
  capability error to the executable check.
- The entry file and its transitive imports share one fixed prelude and one
  analysis. Each imported file contributes its declarations once.
- Differential coverage is sampled by the corpus and generated suites, not
  exhaustive.
- All transfer contracts are local simulation arguments backed by tests. They are
  not a machine-checked whole-program safety theorem.

No open item may be marked complete merely because a placeholder test or a
snapshot exists. The named executable contract must be present. D03, D04, D07,
D09, and the former `parse_i64` grammar gate are closed by executable tests.
