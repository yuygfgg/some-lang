# Roadmap: Missing Language Features and Native Code Generation

This roadmap records a design discussion from the sequential PoC. Subsequent
work added modules, interpreter tasks, and user-defined destructors. The
implemented destructor syntax is `drop(g: &mut Guard) { ... }`. For its
semantics, see [the language guide](language-guide.md#user-defined-destructors).

The analysis below uses the sequential PoC as its baseline:

- `compile_source` consumes one source string plus the built-in prelude
  (`src/driver.rs:104-186`).
- The executable pipeline checks and analyzes `main` (`src/driver.rs:188-364`)
  and runs typed MIR through the concrete interpreter
  (`src/driver.rs:611-622`).
- MIR is typed and non-SSA, with explicit places and cleanup operations
  (`src/mir/body.rs:184-254`, `src/mir/place.rs:13-51`).
- The concrete runtime has storage cells, loans, permission stores, checked
  numeric operations, generator frames, and matrix/row state
  (`src/runtime/mod.rs:1-43`, `src/runtime/storage.rs:11-78`).
- There is no native backend dependency, no user-defined destructor, no module
  loader, no general trait system, and no debug-info emission.

## Summary of conclusions

1. **MIR is a good semantic base but is not a code generation IR.** Native
   lowering needs an explicit monomorphization key (exact `TypeId` arguments, not
   only the regularity summaries in `SpecializationTable`), concrete layout,
   initialization/drop flags, and a CGIR that removes host-dynamic
   `RuntimeValue` behavior.
2. **User-defined destruction is the highest-risk language feature.** Current
   cleanup is structural and assumed to be compiler-understood. Adding user Drop
   changes analysis, cleanup ordering, partial initialization, generic
   instantiation, array/frame cleanup, and the native ABI. Freeze its semantics
   before any backend drop-glue ABI is committed.
3. **A usable native backend is feasible before the full ecosystem.** The
   current subset (functions, generics by finite specialization, references,
   aggregates, arrays, Box, slices, closures, generators, matrix intrinsics,
   abort, checked numerics) can be compiled with a backend-neutral CGIR and a
   first backend. Cranelift is the best first production-iteration backend;
   LLVM should follow for optimization and debug-info quality. C emission is a
   useful optional oracle, not the primary plan. A custom backend is not
   justified.
4. **Do not remove source-semantic checks.** Bounds, overflow, division by zero,
   shifts, conversions, allocation failure, and matrix membership/layout are
   observable source behavior and must remain. Runtime loan/permission checks
   may be disabled only in an explicitly gated fast release mode, after
   differential coverage and audits; the interpreter remains the oracle.
5. **Language-ecosystem gaps cost more than the first backend.** Modules,
   traits/interfaces, a real standard library, and destructors are larger and
   more invasive than scalar/aggregate instruction selection. They should be
   sequenced deliberately, not discovered during codegen.
6. **Methods, operator overloading, const eval, dynamic trait objects, FFI,
   threads, and async are convenience/ecosystem features, not blockers for a
   first native compiler.** Exceptions/unwinding should remain out of scope.
   Exact static matrix/layout proofs and machine-checked whole-program safety
   are research work.

---

# Part A. Missing and critical language features

## A.1 Classification and priority

The priority is about the **next credible language/compiler**, not about the
existing PoC acceptance target. Cost is rough, assuming the current codebase and
one or two experienced compiler engineers.

- **P0**: needed before a native backend can be called semantically complete.
- **P1**: needed for a language that real programs can be written in, or needed
  to avoid freezing an ABI that must later be broken.
- **P2**: important ecosystem/convenience work after the core is stable.
- **P3**: research, defer, or deliberately reject.

| Feature | Class | Priority | Cost | Main dependency / reason |
| --- | --- | --- | --- | --- |
| Exact monomorphization keys and concrete layout | Backend enabler | P0 | M | `SpecializationTable` records summaries, not exact instantiation identities |
| User-defined destructors / Drop | Language-essential | P1 | XL | Cleanup is structural today; affects analysis, ABI, arrays, frames, generics |
| Modules, imports, visibility, multi-file | Ecosystem-essential | P1 | L | One source string today; needed before a real standard library |
| Traits/interfaces/protocols, static dispatch | Language-essential for abstraction | P1 | XL | Needed for iterators, formatting, collections, drop, operator protocols |
| Richer generics, bounds, monomorphization | Language/backend-essential | P1 | L | Native code must know concrete value shapes; runtime currently does not |
| Standard library baseline: String, formatting, collections, iterators | Ecosystem-essential | P1 | XL | `String` exists as a builtin name but has no API; only `Array`/`Matrix` exist |
| Debug info and source-location metadata | Tooling-essential | P1 | M | Needed for usable native debugging and abort notices |
| Methods and receiver sugar | Convenience | P2 | M | Natural after traits; currently free functions and explicit borrows |
| Operator overloading | Convenience | P2 | M | Requires traits; index overloading also affects place/borrow rules |
| Dynamic dispatch / trait objects / type erasure | Ecosystem | P2 | L | Callable families exist, but no general heterogeneous abstraction |
| Const evaluation | Convenience/optimization | P2 | M | Literal-only constants today; useful for layout and static assertions |
| Separate compilation and incremental builds | Ecosystem/build | P2 | XL | Requires stable metadata, mangling, ABI, and summary serialization |
| FFI and raw pointers | Platform/ecosystem | P2 | XL | Needs an explicit unsafe/trusted boundary; capability leakage is the risk |
| Threads | Ecosystem | P3 | XL | Needs a concurrency capability model and runtime; not a quick add-on |
| Async | Ecosystem | P3 | XL | Can reuse frame/task machinery but needs scheduler, cancellation, drop policy |
| Exceptions and unwinding | Optional/risky | P3 | XL | Conflicts with no-unwind abort model and cleanup guarantees; recommend reject |
| Exact matrix/layout static proofs | Research/quality | P3 | XL | Runtime is currently authoritative for exact membership/layout |
| Differential/proof completeness | Quality | P2, ongoing | M-XL | Current coverage is sampled, not exhaustive or machine-checked |

## A.2 User-defined destructors / Drop

### Current behavior

Cleanup is compiler/structural, not user code:

- `OperationKind::Drop` and `OperationKind::Cleanup` destroy places or execute
  cleanup sets (`src/mir/body.rs:244-253`).
- `build_cleanup_sets` creates sets from lexical scopes and frame states
  (`src/mir/body.rs:543-630`).
- Analysis validates cleanup sets and computes a dependency-valid root order;
  independent roots use reverse declaration order as a deterministic tie-breaker
  (`src/analysis/cleanup.rs:177-267`).
- The concrete runtime recursively clears values, drops aggregate components in
  reverse component order, releases Box/Array/Matrix allocations, and performs
  frame-state cleanup (`src/runtime/machine.rs:2755-2920`).
- `type_requires_cleanup` is a pure structural predicate over the type shape
  (`src/types/properties.rs:584-670`). There is no user callback anywhere.

`syntax-poc.md:169-172` uses `drop place;` as an in-place structural destruction
statement. It is not an invocation of a user destructor.

### Why this is hard

A user destructor turns cleanup from a compiler-known structural operation into
an arbitrary checked computation. That computation can:

- observe or mutate the value being destroyed,
- call ordinary functions, other destructors, print, abort, or diverge,
- create and end loans during destruction,
- affect analysis summaries (`MayAbort`, call contexts, generic
  instantiations),
- change drop order and failure behavior in arrays, closures, frames, and
  whole-region cleanup.

The current capability analysis and concrete interpreter both assume that
destruction has no user-visible control flow. That assumption must be replaced
explicitly, not patched locally in one engine.

### Semantic questions to freeze

1. **When does the destructor run?** Only when the whole value is fully
   initialized, or also on a partially moved/partially initialized value?
2. **In place or by relocation?** The source `drop` statement destroys in place
   and does not relocate the value (`syntax-poc.md:169-172`). A destructor must
   not silently move the value to a new address.
3. **Before or after field destruction?** A typical design runs the user
   destructor first, then compiler-generated field/element glue. Field drop order
   must be specified and kept consistent with the existing reverse-component
   behavior or the specification must change with tests.
4. **What can the body do?** Read, mutate, borrow fields? Move fields out? Call
   arbitrary functions? Print? Abort? The answer determines the capability
   model and the drop-check.
5. **What is the return type?** `void` is the simplest. `never` is meaningful
   only if cleanup is allowed to terminate without completing. `Result`/`?`
   must be rejected: cleanup cannot recover or propagate an error.
6. **What happens if the destructor aborts?** The current model says abort runs
   no source cleanup (`compiler-implementation-plan.md:58-59`). A destructor
   abort should preserve that: no remaining fields/elements are cleaned and the
   process exits. No unwinding path exists.
7. **What about external loans?** The current `drop` requires no incompatible
   external survivor. Destructor execution must not run while another live value
   still depends on the storage being destroyed.
8. **What about generics?** A generic `T` may or may not have a destructor. The
   cleanup effect must be expressible at the generic boundary.

### Candidate surface designs

**Option 1: narrow built-in `Drop`**

```text
impl Drop for T {
    fn drop(self) -> void {
        ...
    }
}
```

This is familiar and future-compatible with traits. `Drop` is special: one
built-in interface, no generic trait resolution for the call itself, and a
compiler-known `DefId` per destructor. It introduces `impl` and a method-shaped
declaration earlier than full traits, but that surface can be reused later. It
must not be implemented as a magic free function name; that would violate the
current registry/name discipline (`docs/implementation-decisions.md` D02).

**Option 2: a dedicated declaration form**

```text
drop fn T(self) -> void {
    ...
}
```

or an associated compiler-known item. This avoids pretending that general traits
exist, but it adds a one-off item form and complicates later trait syntax.

**Option 3: `fn drop(self)` as an ordinary free function by naming convention**

Reject. Recognizing `drop_T` or similar by text is exactly the kind of
name-based semantics the current implementation avoids.

**Recommended surface:** a narrow built-in `Drop` interface, with the destructor
associated with a nominal type and resolved to one compiler-known `DefId`.
Initially support only `fn drop(self) -> void`; later allow a `never` body only
if it has a clear semantic use. No `?`, no `Result`, no implicit conversion.

### `self` convention: consuming `self` versus `&mut self`

Both are viable; they have different implementation costs.

- `fn drop(self)` gives the body ownership and permits custom cleanup of fields.
  It cannot be a normal move into a new activation, because the ordinary
  scope-exit cleanup of the `self` local would invoke the destructor again. It
  needs a **destructor context**: `self` projects into the original storage,
  moves are in-place or explicitly forbidden, and the context's end-of-body
  cleanup drops residual fields without re-entering the outer destructor.
- `fn drop(&mut self)` matches the existing exclusive-reference/capability model
  and needs no ownership trick. The value remains fully initialized during the
  body; the body can read, write, and borrow fields but cannot move them out.
  After the body returns, ordinary drop glue destroys the fields and releases
  owned allocations. The compiler can synthesize the exclusive borrow; source
  code does not need implicit borrow insertion.

**Recommendation:** define `fn drop(self)` as the intended surface because it
makes destruction consuming and avoids surprising post-destructor access, but
implement it as a special in-place destructor context, not as an ordinary
source-level move-call. If the destructor-context implementation is too
invasive for the first version, use `fn drop(&mut self)`; the drop glue,
drop-check, capability contract, and native ABI are otherwise the same. Do not
support both spellings initially.

### Drop glue and MIR

The backend and both analysis engines need a uniform representation of
destruction. Recommended design:

- Synthesize one **drop-glue unit** per concrete nominal type (and per
  monomorphized generic instance). A unit knows the type layout, the optional
  user destructor, and the field/element glue.
- Represent the user destructor invocation and the structural field cleanup
  explicitly enough that analysis can tabulate it. Two acceptable choices:
  1. Lower cleanup sites to explicit calls to a compiler-generated drop-glue
     body; or
  2. Keep `Drop`/`Cleanup` as high-level operations but extend both engines with
     a prepared drop-glue table and a destructor-call contract.
  The first makes effects and abort propagation visible in MIR and is easier to
  share with native codegen. The second preserves the current structural
  operations more closely but needs parallel logic in analysis and runtime.
- Drop glue must be **monomorphized**. A generic `T` cannot call the right
  destructor or compute field offsets without its concrete instantiation. The
  current runtime is dynamic and can inspect `RuntimeValue`; a native backend
  cannot.
- For type-erased values (future trait objects), drop glue becomes a function
  pointer in a vtable. For statically known values, call the concrete glue
  directly.

### Partial initialization and drop-check

The current MIR and runtime support partial initialization: aggregate cells are
explicit, and cleanup visits only present components. That is necessary for
partial field moves and conditional vacancy. A user destructor that expects a
whole `self` cannot safely run on an arbitrarily partial value.

Recommended rule: **a type with a user destructor must be fully initialized
whenever its destructor is invoked, and its fields may not be partially moved
out while it remains droppable.** This is a drop-check at the type/capability
level:

- Moving a field out of a value whose type has a destructor is rejected unless
  the whole value is first consumed through a future explicit
  `ManuallyDrop`-like escape hatch.
- `vacant` on a type with a destructor is rejected.
- Partial construction that fails before the whole value exists cleans the
  constructed fields structurally; the user destructor is **not** called,
  because there was never a whole value.
- Once a whole value exists, all cleanup paths must prove Full before invoking
  the destructor, or use a dynamic drop flag that skips the destructor and
  performs partial structural cleanup instead. Dynamic partial drop of a
  user-Drop type should be a diagnostic, not silently invoked with a partial
  `self`.

Without drop-check, the only sound alternative is a Rust-like hidden drop flag
plus a destructor that can observe a partially valid value. That is a much
harder API to explain and verify. Reject it for the first design.

Native codegen still needs initialization flags for non-Drop types with partial
moves and conditional vacancy. The current interpreter gets this for free from
`CellState`; native code does not. See Part B.

### Borrows and loans

- `drop place` must continue to require that no incompatible external loan
  survives.
- A destructor body is an ordinary capability-checked function over `self`.
  Any borrows it creates into `self` must end before it returns; it cannot return
  a reference because its result is `void`/`never`.
- The destructor must not retain a loan into `self` in a closure, owner, or
  global (globals/modules do not exist yet). Once modules and statics arrive,
  storing an escaped borrow from a destructor must be rejected by the ordinary
  loan rules, not by a special destructor exception.
- Field destructors run after the user body. A field destructor may not rely on
  an external borrow of the container; the existing cleanup ordering already
  checks external survivors.
- A user destructor that calls `resume` or otherwise re-enters the value being
  destroyed must be rejected or must have a defined reentrancy rule. The simplest
  rule is to forbid obtaining a new owner of `self` during its destructor.

### Generics, capabilities, and destructor contracts

A generic body that drops a `T` cannot know whether `T` has a destructor. Two
designs work:

- **Monomorphized drop:** each concrete instantiation knows its drop glue. This
  is required for native code generation anyway.
- **Generic drop contract:** a destructor must satisfy a caller-independent
  contract: it consumes only `self` (or borrows `self`), retains no outgoing
  loans, may abort, and has no effects that depend on caller storage. Then a
  generic summary can say “destroy value, possibly abort” without importing
  caller-specific facts.

If destructors may print, mutate external state, or call arbitrary future
globals, the generic summary must include those effects. For the current
language (no globals, no threads), the restrictive contract is enough and is
much cheaper. It should be stated as a language rule, not inferred by accident
from the current absence of globals.

The analysis should tabulate destructor bodies like ordinary direct callees,
with `self` boundary contracts. For `Drop` types, cleanup sites introduce calls
that can be `Bad`, `MayAbort`, or non-returning. The solver must propagate these
statuses exactly as it does for explicit calls.

### Arrays, Box, slices, frames, and whole-region cleanup

- Array element destruction becomes a loop of drop glue. An abort during element
  cleanup stops the rest, consistent with source abort. A `clear` of a Drop type
  must call each element destructor; it is no longer a purely structural region
  operation.
- Box destruction calls the payload destructor before releasing the allocation.
- Slice views do not own elements; dropping a view does not call element
  destructors. The owner (Array/Matrix/Box) does.
- Generator frame cleanup must call destructors only for initialized frame
  slots, respecting the saved frame state. A suspended frame’s internal and
  yielded loans may block destruction, as today.
- Whole-region cleanup for recursive owned structures (`docs/implementation-decisions.md`
  D08 and M5) becomes a recursive traversal that invokes user destructors. It
  must use an explicit task stack in the interpreter and generated iterative
  native glue where possible. This removes the “single pure region operation”
  assumption and must be validated with drop-order and abort tests.

### Abort, no-unwind, and failure

Keep the current no-panic/no-unwind model:

- Destructors return `void` (or a future `never` with no recovery).
- No `?`, `Result`, exception, or unwinding through cleanup.
- Arithmetic/bounds/allocation failures inside a destructor abort the process
  without running the remaining source cleanup.
- Native functions and destructor glue are `nounwind`; the runtime must not use
  a host unwinder.

If a destructor could panic or unwind, every cleanup site would need landing
pads, drop-during-unwind rules, and exception ABI compatibility. That cost is
not justified by the language’s `Result`-plus-abort design.

### Pitfalls and recommendation

Main pitfalls:

- double destruction (normal self-local cleanup plus outer glue),
- destructor on partially initialized values,
- moving a value during destruction and invalidating references,
- drop order inconsistencies with the current reverse-component sweep,
- destructor aborts mid-array or mid-frame,
- generic/dynamic dispatch to the wrong destructor,
- destructor side effects breaking cleanup determinism or differential tests,
- destructors creating loans that outlive the body,
- recursion through Box/Array without a termination argument,
- analysis context explosion from treating every cleanup as a call.

**Recommendation:** design and implement Drop in the interpreter before freezing
native drop glue. Freeze: narrow built-in `Drop`, one destructor per nominal
type, `void` result, full-initialization drop-check, no field moves out of a
droppable type, no runtime unwinding, monomorphized drop glue, and an explicit
destructor contract for generic callers. Add drop-glue hooks to the backend from
day one, even if user Drop is not enabled yet. Cost is XL; benefit is high
because resource-owning application types are otherwise forced into manual,
error-prone cleanup.

## A.3 Modules, imports, visibility, and multi-file compilation

Current state:

- One source string plus the prelude is compiled (`src/driver.rs:104-186`).
- `SourceMap` already supports multiple files, but `Definitions::collect_into`
  and lowering receive one parsed file.
- Qualified type paths are rejected (`src/types/definitions.rs:1327`); value
  paths support only a restricted subset.
- There is no `mod`, `use`, `pub`, private field visibility, or package/module
  graph.
- The prelude is an outer lookup scope; source definitions can shadow ordinary
  prelude bodies (`docs/implementation-decisions.md` D02).

Design notes:

- Add a deterministic module graph: module IDs, parent/children, file mapping,
  inline `mod` blocks, external file modules, and a root module.
- Resolve `use` before type/body checking; keep separate type and value
  namespaces, as the current resolver does.
- Define visibility for items and fields. Field privacy matters because places
  and construction currently expose declared fields; private fields must be
  checked in construction, projection, and patterns.
- Keep stable definition identity (`DefId`, `TypeDefId`) independent of source
  spelling. Native symbol mangling needs a deterministic module-qualified name
  derived from IDs/paths, not a hash that changes with map iteration.
- Handle cycles across modules at the declaration level. The current collector
  already supports forward references within one file; extend it to a module
  graph without making body checking recursive.
- Make the standard library ordinary modules wherever possible. Compiler-known
  intrinsics remain registry entries, not name-based special cases.
- Error reporting must keep file identities and spans stable across modules.

This is ecosystem-essential but not semantically deep. Do it before splitting
the prelude into a real standard library; retrofitting module identity after
symbols and debug info exist is more expensive. Cost L, priority P1.

## A.4 Traits, interfaces, user protocols, and type erasure

Current state:

- Only callable shapes and finite callable families exist. `TypeKind::Function`
  records parameters/result; closures keep a body and environment
  (`src/types/mod.rs:60-67`, `src/types/interner.rs:15-20`).
- Analysis tracks prepared implementations and dispatches callable families,
  including constant and dynamic selections
  (`docs/implementation-decisions.md` M4).
- There is no user trait declaration, generic bound, associated type, trait
  object, or general type erasure.
- Methods are not looked up; calls use free functions (or callable values).
- Operators are built-in only (`syntax-poc.md:228-233`).

Design notes:

- **Static traits first.** Add trait declarations with method signatures,
  `impl Trait for Type`, generic bounds, and monomorphized static dispatch. This
  is the minimum needed for iterator/formatting/collection/operator protocols.
- **Trait objects later.** Add a vtable representation with size, alignment,
  drop glue, and object-safe method pointers. A dynamically dispatched value
  needs an owned handle or a borrowed fat pointer, with explicit ownership
  rules.
- **Generic bounds and associated types.** Bounds are needed for operator and
  iterator protocols. Associated types are useful but can be deferred; they
  complicate type inference and monomorphization.
- **Capability contracts.** A trait implementation must not silently change
  ownership/loan behavior. The existing callable-family model already keeps
  implementation state; traits should reuse that discipline rather than erase
  it. A trait object must retain enough drop and ownership metadata to preserve
  affine behavior.
- **Drop as a built-in interface.** A narrow `Drop` interface should be the
  first trait-like construct even if general traits arrive later. Do not make
  general trait resolution a prerequisite for basic destruction.
- **Iterator/format/collection protocols should be designed with traits.**
  Adding ad-hoc compiler-known iterator or formatting methods now would create a
  second abstraction system that must later be unwound.

Cost XL; priority P1 for static traits, P2 for trait objects. The benefit is
large: without abstraction over types, a standard library and ergonomic generic
code are not credible.

## A.5 Richer generics, trait bounds, and monomorphization

Current state:

- Types have rigid generic parameters (`TypeKind::Parameter`), and generic
  bodies are checked with only declared-type operations
  (`src/types/mod.rs:69`, `docs/implementation-decisions.md` M2/M3).
- Finite specialization preparation rejects visibly expanding constructor
  cycles and admits unchanged recursion, finite permutations, closed
  substitutions, and indirection boundaries
  (`src/analysis/specialization.rs:1-14`, `docs/implementation-decisions.md` D09).
- `SpecializationTable` records canonical `TypeSummary` states, not exact
  instantiation identities:
  `states: BTreeMap<BodyId, Vec<SpecializationState>>`
  (`src/analysis/specialization.rs:142-174`).
- The interpreter does not monomorphize or clone bodies; `Activation` has an
  empty `type_arguments` vector in `make_activation`
  (`src/runtime/machine.rs:44-60`, `src/runtime/machine.rs:455-463`). It executes
  dynamic `RuntimeValue`s and ignores concrete generic arguments for storage
  layout.
- `PreparedBodyShape::instantiate` substitutes local types while preserving role
  IDs (`src/analysis/prepare.rs:350-401`), but it is used for analysis contexts,
  not for native code generation.

Design notes:

- **Record exact instantiation keys.** At each call terminator, MIR already
  stores `type_arguments: Vec<TypeId>` (`src/mir/body.rs:664-675`). Build a
  deterministic `(BodyId, Vec<TypeId>) -> InstanceId` map, deduplicated by
  canonical `TypeId` vectors. Do not use `TypeSummary` as the codegen key; it
  intentionally collapses `Box`/indirection and is not a concrete layout.
- **Monomorphize generic bodies, closures, generators, and drop glue.** Replace
  `TypeKind::Parameter` in local declarations with concrete types using the same
  substitution discipline as `PreparedBodyShape::instantiate`. Compute layout
  and drop glue per instance.
- **Use the finite specialization table as the admission check.** The current
  expanding-cycle rejection gives a finite set of reached states. Derive native
  instances from reached call sites; do not monomorphize all possible source
  types.
- **Reachability.** All bodies are type-checked, but executable codegen should
  start from `main` and instantiate only reachable bodies/instances. The current
  analysis roots at `main`; native codegen needs an explicit reachability pass
  so unreachable generic bodies do not explode the binary.
- **Trait bounds.** Add bounds for operations that generic code may use:
  arithmetic/comparison, formatting, iteration, cloning/copying, destruction.
  Until traits exist, the current rigid-parameter rules remain the honest
  behavior; a generic `T` does not gain fields, operators, or implicit copy.
- **Zero-sized and never types.** Decide their layout and calling convention
  explicitly. Unit is already normalized from the empty tuple
  (`src/types/interner.rs:226-233`). A `never` result is noreturn.
- **Reject unsupported expanding specializations.** Keep the existing
  diagnostic; monomorphization must not become an unbounded compile-time loop.

Cost L for exact instantiation and monomorphization; priority P0 for the native
backend, P1 for richer bounds/traits. This is the single most important backend
enabler after layout.

## A.6 Standard library: String, formatting, collections, iterators

Current state:

- `String` is a compiler-known builtin type name (`BuiltinType::String`) and
  participates in “owns allocation”/cleanup classification, but there are no
  String constructors, methods, or operations
  (`src/types/definitions.rs:24-58`, `src/prelude/definitions.rs:300-305`).
- String literals are immutable program-lifetime byte storage and produce
  `&[u8]`; they do not allocate an owned `String`
  (`syntax-poc.md:45-49`, `docs/implementation-decisions.md` string constants).
- Collections are limited to `Array<T>`, `Matrix<T>`, `RowView<T>`, `Box<T>`,
  and tuples/enums. No map, set, deque, or general iterator exists.
- `for` loops are built into lowering for ranges, slices, arrays, and generators
  (`docs/implementation-decisions.md` M5/M6); there is no user iterator protocol.
- Formatting is absent; output is `print(&[u8])`, `print_i64`, and byte strings.
- `parse_i64` is a fixed intrinsic with the frozen grammar D05.

Design notes, in recommended order:

1. **Owned `String` / UTF-8 text.** Decide whether source text is `String` or
   `&[u8]`; today string literals are byte slices. Add constructors,
   concatenation, slicing, and UTF-8 validation only if the language promises
   text semantics. Keep exact byte output for compatibility.
2. **Formatting.** Either add a small compiler-known formatting facility or wait
   for trait-based `Display`/`Debug`. Exact integer/float formatting must reuse
   the same numeric rules as `print_i64` and checked conversion, including
   negative minima and NaN/infinity behavior. Do not silently depend on host
   locale or `printf` defaults.
3. **Iterators.** Prefer a trait/interface protocol over adding more compiler
   special cases. Existing built-in `for` sources can lower to the same protocol.
   Borrowed iteration must preserve the current item-loan lifetime rule: the
   item loan must end before the next iteration (`syntax-poc.md:391-407`).
4. **Collections.** A growable array already exists as `Array`. A map/set needs
   hashing/ordering protocols and an ownership story for keys/values. Build it
   on traits and drop glue, not as a new intrinsic graveyard.
5. **Library/codegen split.** Ordinary library code should be checked source,
   as `partition_rows` is intended to be, not hidden trusted intrinsics. Only
   allocation, I/O, parse, and matrix primitives should stay registry intrinsics.

Cost XL for a credible baseline; priority P1. It depends on modules, traits, and
Drop, so it is not a parallel shortcut around them.

## A.7 Methods and receiver sugar

Current state: no method lookup, no automatic dereference/borrow/reborrow; calls
are free functions with explicit references (`syntax-poc.md:613-620`).

Design notes:

- Methods should be syntactic sugar for associated functions with an explicit
  `self` parameter. Lowering can reuse the existing direct-call machinery.
- Do not add implicit autoref/autoderef initially. The capability model is
  explicit about moves and borrows; implicit receiver borrowing would create a
  second access mode that must be specified and analyzed.
- `Type::method` path resolution and method-call resolution need traits for
  generic receivers; free-function UFCS should remain available.
- Receiver mutation must follow the binding mutability and reference rules, not
  invent a mutable `self` that bypasses control of the closure/environment.

Cost M; priority P2 (convenience). It becomes much cheaper after traits and
module resolution.

## A.8 Operator overloading

Current state: built-in operators only; no operator overloading
(`syntax-poc.md:228-233`). Indexing is a place projection, not a user operation.

Design notes:

- Most operators can desugar to trait methods (`Add`, `Eq`, `Ord`, etc.) once
  traits and bounds exist.
- Indexing is different: `a[i]` denotes a place and participates in borrows,
  partial moves, and lending. A user `Index` protocol must return a place-like
  projection with checked bounds and loans, not merely a value. Do not add
  value-only indexing and pretend it is general.
- Assignment/compound assignment operators need careful evaluation-order and
  destination-resolution rules; the current lowering resolves destinations once
  (`compiler-implementation-plan.md:567-587`).
- Keep built-in numeric operators exact; do not let overloading turn checked
  source arithmetic into unchecked host operations.

Cost M after traits; priority P2 (convenience). Not a native blocker.

## A.9 Exceptions, unwinding, and abort

Current state: `abort() -> never` terminates without language cleanup; there are
no exceptions, panic, or unwinding (`syntax-poc.md:457-460`). Bounds failures,
overflow, division by zero, invalid shifts, conversions, and some allocation
failures abort. Recoverable failures use `Result`.

Recommendation: **keep the abort/no-unwind model** and make it explicit in the
native ABI. Reasons:

- Cleanup is already structured around explicit cleanup sets, no-unwind frames,
  and source abort without cleanup.
- Destructors are easier and safer without unwinding through cleanup.
- FFI and host integration are simpler when generated functions are `nounwind`.
- `Result` covers recoverable errors; abort covers invariant/defined fatal
  conditions.

If exceptions are ever added, they require landing pads, cleanup during unwind,
double-drop rules, foreign-exception boundaries, and a full ABI contract. That is
a separate language design, not a backend feature. Priority P3; recommended
rejection for the foreseeable roadmap.

## A.10 Threads, async, FFI, and raw pointers

Current state: absent by design. The capability model is single-activation and
has no `Send`/`Sync`, atomics, task scheduler, unsafe boundary, pointer
provenance, or foreign contract mechanism. Reference targets are concrete cell
IDs, not host pointers (`src/runtime/value.rs:58-120`).

Design notes:

- **Threads** require a concurrency capability model: which ownership/borrow
  packages may cross threads; how exclusive references and shared references
  interact with data races; how cleanup and aborts behave; whether there is a
  `Send`/`Sync`-like protocol. Add after traits and Drop so these can be
  expressed in the type system. Cost XL, P3.
- **Async** can reuse generator frames and state machines, but needs a task
  representation, suspension/resumption protocol, cancellation, drop policy,
  and a runtime scheduler. It must not be confused with the existing lending
  generator semantics. Cost XL, P3.
- **FFI** needs an explicit `unsafe`/trusted boundary that can state ownership,
  lifetimes, and cleanup obligations. Source-level raw pointers would undermine
  the capability model unless their safe use is contractually checked. Start
  with a small runtime ABI (allocate/print/parse/matrix helpers) and no
  general source FFI. Cost XL, P2.
- **Raw pointers** should remain compiler/runtime internals until there is an
  unsafe contract language. Exposing them in safe source would make the
  existing loan/initialization analysis unsound by construction.

## A.11 Const evaluation

Current state: constants are a literal pool (`Constant::Int`, `Bool`, floats,
unit, byte strings; `src/mir/mod.rs:46-60`). Array lengths are literal lengths;
matrix layout and dimensions are runtime/checked. There is no const evaluator.

Design notes:

- Restrict const evaluation to a pure MIR subset with no allocation-dependent
  effects, no input, no printing, and no source abort escaping as a runtime
  event. Checked overflow in const context should be a compile-time diagnostic,
  not a runtime abort.
- Reuse the exact numeric rules; do not use host arithmetic or host float
  formatting. Preserve handled `Result` errors (for example a layout validation
  that returns `Err`).
- Useful first uses: const array lengths, static assertions, descriptor
  constants, compile-time matrix layout checks, and potentially const generic
  arguments.
- Keep an escape hatch: a const evaluation limit is an incomplete compilation,
  never a false proof.

Cost M; priority P2. Not required for the first native backend.

## A.12 Debug information

Current state: no native debug info. The compiler has rich spans (`SourceRef`,
`ProgramPoint`) and deterministic MIR/schema/analysis dumps, but no DWARF/PDB,
line tables, variable locations, or type debug metadata.

Design notes:

- Emit at least line tables mapping generated instructions to source spans and
  a function-level source range. MIR points are stable after finalization and
  frame preparation (`compiler-implementation-plan.md:324-336`).
- Preserve variable names/types where available; optimize-out variables can be
  described as unavailable.
- Keep source-location metadata for abort notices even in release builds. The
  current CLI prints an abort notice with a span; a native binary should be able
  to produce the same source location without full debug info.
- Debug info for generated drop glue, closure bodies, and generator resume
  functions must be understandable. Mark synthetic frames clearly.
- Do not make debug metadata part of deterministic golden dumps unless the
  format is explicitly versioned; use separate dumps for layout/drop glue.

Cost M; priority P1 for a usable backend, not a semantic blocker. There is no
reason to wait for optimization/debug-info perfection before shipping basic line
tables.

## A.13 Separate compilation and incremental builds

Current state: whole-program compilation from source to typed MIR in one process;
no serialized metadata, no incremental cache, no stable object-level symbol
mangling. Generic bodies are all type-checked and specialization is prepared per
root.

Design notes:

- Separate compilation needs stable metadata for: module/export identities,
  signatures, type layouts, drop glue, generic instantiation rules, capability
  summaries, and ABI conventions.
- Generic code and capability analysis are the hard parts: a caller may need a
  callee’s summary and drop/instantiation behavior. Either publish checked
  summaries/metadata or require whole-program compilation for generic code.
- Native symbol names must be deterministic and collision-free across modules
  and monomorphized instances. Use structural IDs plus a stable hash/encoding,
  not randomized maps.
- Incremental builds need dependency tracking at module/body/type-instance
  granularity. The current driver rebuilds everything.

Cost XL; priority P2. Do it after the ABI, drop glue, and module identities are
stable. Whole-program native compilation is acceptable for the first backend.

## A.14 Dynamic dispatch and callable families

Current state: callable values carry a closure body and environment; analysis
tracks finite prepared implementations, including constant and dynamic
selections. Zero-implementation or ambiguous dispatch is structured unsupported
(`docs/implementation-decisions.md` M4/M6 remaining gaps). There is no general
type erasure or trait-object representation.

Design notes:

- Native representation for a callable value: environment pointer/handle plus a
  code pointer, and for owned dynamic families a drop/copy thunk or vtable.
  Devirtualize when the analysis has a single implementation.
- Preserve the current hidden environment convention and per-call environment
  transitions (`docs/implementation-decisions.md` closure environment decisions).
  A closure environment is owned/borrowed according to the capability summary,
  not blindly copied.
- Do not infer `Fn`/`FnMut`/`FnOnce` repeatability from a callable shape; the
  language deliberately does not have that hierarchy (`syntax-poc.md:636-650`).
- General trait objects can reuse the same vtable/drop machinery later, but
  object safety, ownership, and dynamic destruction must be specified.

Cost L; priority P2 (ecosystem). The existing finite callable families are
enough for the current PoC; general type erasure is not needed for the first
native backend.

## A.15 Exact matrix/layout static proofs and differential completeness

Current state:

- Static analysis tracks source/separation and fixed coverage masks where group
  roles are known. Exact layout, bounds, membership, and some frame preservation
  remain runtime-authoritative (`docs/implementation-decisions.md` M7, remaining
  gaps; `docs/conformance-map.md` matrix rows).
- Dynamic-index distinctness is conservative; only constant-proven indices are
  precise (`docs/implementation-decisions.md` M5/M8 gaps).
- Differential coverage is sampled by the corpus and generated suites, not
  exhaustive; there is no machine-checked whole-program safety theorem
  (`docs/implementation-decisions.md:192-195`).

Design notes:

- Do not make native code generation depend on an exact static matrix proof.
  Keep the runtime membership/layout checks in the first native backend; they
  are part of the current source contract.
- If later proving exact layout statically, the proof must cover source
  identity, membership, uniqueness, order, overflow-free index arithmetic,
  coverage, and separation. This is research/verification work (P3, XL).
- Differential completeness should grow continuously: accepted programs,
  rejected programs, numeric edge cases, partial initialization, frame
  movement, drop order, abort/no-cleanup, and limit outcomes. Machine-checked
  safety remains a separate goal.

---

# Part B. Native code generation plan

## B.1 What the backend can and cannot assume

The backend should consume the same finalized semantic artifacts as the
interpreter:

- `CompiledProgram`: source map, definitions, types, constants, signatures,
  bodies, frame layouts, cleanup sets, body map (`src/driver.rs:70-84`).
- `PreparedBodyShapeTable` and `ContextShape`, including slots, storage/loan
  roles, cleanup sets, frame schemas, and matrix roles
  (`src/analysis/prepare.rs:350-401`, `src/analysis/shape.rs:667-725`).
- Cleanup sets and frame layouts (`src/mir/body.rs:399-473`,
  `src/mir/frames.rs:20-95`).
- Specialization admission and exact call-site `type_arguments`
  (`src/analysis/specialization.rs`, `src/mir/body.rs:664-675`).

It must **not** assume:

- that generic bodies are already concretely typed;
- that `SpecializationTable` is an exact monomorphization table;
- that the interpreter’s dynamic `RuntimeValue` model will exist at run time;
- that cleanup is purely structural;
- that all MIR operations are executable by the current interpreter
  (`OperationKind::ResolvePlace` is rejected by the runtime at
  `src/runtime/machine.rs:532-534`);
- that the current runtime checks for loans/matrix membership are optional;
- that all source constructs accepted by the frontend are currently lowered
  (qualified paths, captured value places, generic expressions, and some
  callable cases are structured unsupported; see `src/mir/lower.rs` unsupported
  sites).

The backend therefore needs a **CGIR preparation pass** that is semantically
explicit and independent of both the interpreter and any specific emitter.

## B.2 Backend options

| Option | Maturity | Optimization | Debug info | Build deps / portability | Control of checked semantics | Suitability |
| --- | --- | --- | --- | --- | --- | --- |
| LLVM IR | Very mature | Excellent | Good (DWARF/PDB) | Heavy LLVM build/version dependency; many targets | Good: explicit overflow intrinsics, bounds calls, noreturn abort, `nounwind` | Best production backend after bootstrap |
| Cranelift | Mature enough, Rust-native | Good basic optimization, not LLVM-level | Improving; less mature | Pure Rust, lighter build, narrower target set | Good: explicit checks, no unwinding, straightforward ABI | Best first backend for iteration and CI |
| C emission | Mature compilers, immature generator | Depends on C compiler | Via C compiler, `#line` helps | Needs a C compiler; portable in principle | Requires careful UB-free C for checked semantics, affine moves, drop flags | Useful bootstrap/oracle, not ideal production |
| Custom backend | Immature | Poor initially | Expensive | No external dep, huge engineering | Total control | Not justified |

**Recommendation: backend-neutral CGIR, Cranelift first, LLVM later.**

- Cranelift gives a Rust-native implementation path, fast builds, deterministic
  object emission, and simple control of checked arithmetic and abort. It is a
  good fit for a compiler whose semantics are already lowered explicitly.
- LLVM should be the production optimization/debug-info backend once the CGIR and
  ABI are stable. It offers better optimization and debug information, at the
  cost of a heavy toolchain dependency and version management.
- C emission is valuable as a readable debug oracle or emergency bootstrap, but
  generating UB-free C for partial initialization, affine moves, fat pointers,
  and generator state machines is not easier than emitting a low-level IR. Do
  not make it the primary backend.
- A custom backend should be rejected. The project already has enough semantic
  complexity; instruction selection/register allocation/debug info would consume
  effort better spent on language correctness.

Regardless of backend, keep the generated functions `nounwind`, emit explicit
abort calls, and do not rely on host exceptions or undefined behavior.

## B.3 Backend-neutral CGIR

Recommended pipeline:

```text
Typed MIR + prepared shapes
  -> reachability and exact monomorphization
  -> concrete layouts and drop-glue plan
  -> CGIR (explicit control flow, typed values/places, checked operations)
  -> CGIR verification
  -> backend emitter (Cranelift / LLVM / optional C)
  -> object + runtime library -> executable
```

CGIR should be lower-level than MIR but still typed and deterministic. A
suggested shape:

```rust
struct CgProgram {
    functions: BTreeMap<CgFunctionId, CgFunction>,
    data: CgDataSection,
    entry: CgFunctionId,
    layouts: LayoutTable,
}

struct CgFunction {
    id: CgFunctionId,
    source: BodyId,
    instance: Option<InstanceKey>,
    signature: CgSignature,
    locals: Vec<CgLocal>,      // concrete types, initialization flags
    blocks: Vec<CgBlock>,      // explicit CFG
    cleanup: CgCleanupPlan,
}

struct CgBlock {
    statements: Vec<CgStmt>,
    terminator: CgTerminator,
}
```

Do not attempt full SSA conversion first. Non-SSA MIR maps naturally to allocas
or mutable local slots, and drop flags are local-state facts. Run a mem2reg pass
later if profitable. Explicit cleanup and place operations are an advantage, not
a reason to invent an SSA dialect immediately.

CGIR must preserve:

- evaluation order and single evaluation of operands,
- explicit storage live/dead (for debug/liveness; not necessarily runtime),
- checked numeric/abort behavior,
- place projections and bounds,
- cleanup reasons/order,
- source spans for abort/debug.

## B.4 What must be lowered and monomorphized

### Generic bodies and finite shape contexts

- Build an exact instance map from reachable call sites:
  `(BodyId, Vec<TypeId>) -> InstanceId`. Deduplicate by canonical type IDs.
- Substitute local/place types through the instantiation. Use the same
  substitution rules as `PreparedBodyShape::instantiate`, but produce concrete
  CGIR types rather than analysis types.
- Emit one CGIR function per reached instance. Direct recursive/shared generic
  calls reuse the instance; do not clone for every call site.
- Derive layout/drop glue per concrete type instantiation. Nominal recursion
  behind Box/Array/reference is already admitted; inline recursion is rejected.

### Closures and callable families

- Represent a closure as an environment value plus a code pointer/body
  identity. For statically known implementations, devirtualize to a direct call.
- The hidden environment argument in MIR becomes an explicit pointer/reference
  to the environment representation. Preserve the current ownership/transition
  rules; do not copy the environment implicitly.
- For dynamic callable families, use a function pointer plus environment
  pointer, and a drop thunk/vtable if the value is owned and type-erased.
- Closure environment fields are concrete after monomorphization; capture
  projection lowers to field offsets.
- A closure type used as `fn(...)` in a generic signature needs a uniform fat
  representation at that boundary. Decide whether to monomorphize the callable
  environment type or use an opaque handle plus code pointer.

### Generator frames as state machines

- A generator frame layout already records slots, states, resume blocks, active
  scopes, and cleanup sets (`src/mir/frames.rs:20-95`). Preserve those identities
  in CGIR.
- The analysis now partitions each caller frame value by `Initial`, every static
  yield state, and `Completed`, and does not join distinct yield states. Preserve
  that partition in native lowering rather than collapsing it into one coarse
  frame state.
- Movement is state-sensitive. A suspended inline state with a live self-borrow
  needs the payload to stay at its address and blocks relocation; an
  external-lender state or a completed state can move. Native lowering must keep
  the same need-address checks or keep frames heap-stable.
- First implementation: heap-allocate the frame object (or use a stable
  allocation) and represent the generator value as a handle. This matches the
  runtime’s frame-cell behavior and keeps references into frame locals stable
  across suspension.
- Resume is a function that takes the frame pointer and returns a tagged
  `Option<Y>`: `Some(value)` for suspension, `None` for completion/repeated
  completion. Dispatch on the saved state to the resume block.
- `Suspend` stores the yielded value, updates state/active scopes/cleanup set,
  creates/retains the yielded loan in full-check mode, and returns `Some`.
- `CompleteGenerator`/return runs frame-state cleanup once, installs the
  completed state, and returns `None`. A later resume on the completed frame
  returns `None` without repeating cleanup.
- Inline frames can be an optimization only when the per-state analysis proves
  the frame is not address-sensitive and no live self-borrow or yielded
  reference crosses that suspension. Do not start there.
- Partial initialization of frame locals needs per-state flags or a proven state
  map. The runtime currently has per-cell state; native CGIR does not.
- Remaining native work: materialize the state tag, per-state drop/initialization
  flags, full-check loan and address checks matching `TR-FRAME-RESUME`/
  `TR-FRAME-MOVE`, and debug spans. The static argument is test-backed, not a
  machine-checked preservation proof.

### Arrays, Box, slices, strings, matrices

Concrete layouts (initial, not niche-optimized):

- `Array<T>`: owned handle `{ ptr, len, cap, maybe alloc }`, elements contiguous
  in `T` layout. Current runtime keeps `cap == len` and reallocates on growth;
  preserve semantics even if capacity grows later.
- `Box<T>`: owned pointer to a separately allocated `T`.
- `&T` / `&mut T`: pointer to `T`. `&[T]` / `&mut [T]`: fat pointer
  `{ ptr, len }`. Exclusive references are affine; shared references copy.
- `String`: owned UTF-8 buffer `{ ptr, len, cap }` if supported; string literals
  are static `&[u8]` data with a known length.
- `Matrix<T>`: source identity, dimensions, and one dense backing allocation.
- `RowView<T>`: source identity, permission/group identity in full-check mode,
  dimensions, and layout descriptor (index table or stride). The native runtime
  library can implement the matrix/row operations behind a C ABI.
- Tuples/records: field offsets in declaration order with alignment. Do not
  reorder fields initially; dump/layout determinism matters.
- Enums: explicit tag (fixed width, at least `u32` initially) plus payload
  storage. No niche optimization in the first implementation; it complicates
  drop glue, references, and pattern lowering.

Matrix/row intrinsics should lower to runtime-library calls rather than being
inlined into every call site. Their runtime checks for source identity,
membership, bounds, and layout must remain. The static analysis is intentionally
coarser than the runtime for these operations.

### Match/tag layouts, cleanup sets, and frame-state dispatch

- `SwitchTag` becomes a tag load and switch. Payload projections must be
  dominated by a tag test, as MIR verification already requires.
- `Drop`/`Cleanup` lower to drop-glue calls with initialization flags and the
  explicit cleanup root order. For non-Drop types, the glue is structural; for
  Drop types, it invokes the user destructor once on a full value.
- Cleanup sets can be represented as generated helper functions or inlined
  sequences. Preserve survivor rules (the return carrier survives local
  cleanup), frame-state cleanup, and dependency-valid ordering.
- Whole-region cleanup of recursive owned values needs an iterative worklist in
  the runtime/glue if recursion depth could be large. Native recursion is
  acceptable only with a depth limit or a guaranteed finite shallow structure.

## B.5 Initialization and drop flags

This is a major native-specific requirement that the interpreter hides.

Current MIR has explicit `StorageLive`/`StorageDead`, `Drop`, and `Cleanup`, and
the runtime stores `CellState::{Vacant, Present}` for every cell
(`src/runtime/storage.rs:11-17`). This allows partial moves and conditional
vacancy without any explicit flags in MIR. Native code must represent the same
information.

Options:

1. **Per-local/per-component initialization flags.** A byte (or bit) per
   droppable slot/component. Drop glue checks the flag before destroying.
   Arrays with dynamic element moves need per-element flags, an initialized
   count, or a conservative whole-array rule.
2. **Static proof.** Use the capability analysis to prove Full or Vacant at every
   cleanup site and omit flags. This is only safe where the analysis is exact;
   conditional vacancy and dynamic indices are currently conservative, so a
   pure proof approach would reject valid programs or be unsound.
3. **Hybrid.** Flags where the analysis cannot prove; omit where it can.

Recommendation: hybrid, starting conservatively with flags. Keep flags for
user-Drop types even in release until drop-check proves full initialization.
Flags are also needed for partial aggregate construction failure and for
array/Box cleanup after early exit. Optimize them away only with a proven MIR
analysis.

## B.6 Safety and dynamic checks

### Compile-time

- Keep the capability analysis as the acceptance gate. Native code generation
  must not run on an unchecked program.
- Use the prepared body shapes, boundary maps, cleanup sets, and specialization
  table. Do not re-infer ownership from source names or value types.
- Monomorphized drop glue and type layouts must be derived from the same type
  substitution used for codegen.

### Always-on source-semantic checks

These are part of the language, not just safety instrumentation:

- array/slice bounds and subslice bounds,
- integer overflow, division by zero, invalid shift counts,
- numeric conversions that would be out of range,
- allocation failure where the contract says abort,
- `remove`/index invalid arguments,
- matrix dimension/size arithmetic, membership, layout, and element bounds,
- explicit `abort`.

They must abort with the same reason/exit behavior as the interpreter.

### Debug/validation checks

The current interpreter also validates loans, permissions, relocation, storage
liveness, frame state, and resource limits. Keep these in native test/debug
builds:

- loan liveness and holder/relocation checks,
- permission/control checks,
- initialized-use and double-drop checks,
- frame active-state/initialization checks,
- matrix exact membership/layout checks,
- instruction/cell/activation limits (fuel) for tests,
- trace/dump equivalence hooks.

### Release mode

Recommended default:

- Keep source-semantic checks always.
- Keep initialization/drop flags always until a proof-based optimization exists.
- Keep matrix runtime membership/layout checks because the static analysis does
  not prove them exactly.
- Keep allocation/failure checks.
- Disable runtime loan/permission validation only in an explicit
  `--checks=release-fast` mode, after differential coverage and audits. The
  current analysis has documented conservative/coarse areas and is not a
  machine-checked soundness proof; silently dropping these checks is a real
  risk.
- Do not disable bounds/overflow even in fast mode; they are observable
  semantics.

The interpreter remains a required differential oracle and debug execution
engine. Do not delete it when the native backend lands.

## B.7 ABI and runtime

### Calling convention and values

- Target is fixed 64-bit `usize`; do not inherit host pointer width
  (`docs/implementation-decisions.md` D01).
- Use a C-like internal ABI per target (System V x86-64, AAPCS64, etc.), with
  explicit rules for:
  - by-value parameters,
  - aggregates returned in registers vs hidden `sret` pointer,
  - small enums/tagged values,
  - fat pointers/slice references,
  - closures/callable objects,
  - generator resume,
  - `never`/abort (noreturn).
- Decide early whether large aggregates are always passed by pointer. A simple
  first rule is “small scalars in registers, everything else by pointer or
  `sret`”; document it and test cross-function behavior.
- References use raw pointers at the machine level; full-check builds may use
  shadow loan metadata in the runtime, but release does not embed Rust
  references or host ownership.

### Entry point, return, and abort

- The language entry is `fn main() -> void` with no parameters
  (`src/driver.rs:231-244`).
- Generate a small native wrapper that calls the language `main`, flushes output,
  and returns 0. Source abort should call a noreturn runtime helper that emits
  the existing notice and exits with the frozen code 3
  (`src/driver.rs:997-1010`).
- Bounds/overflow/division/shift/conversion/allocation aborts use the same
  runtime helper with the appropriate reason and source location.
- There is no panic, exception, or unwind path. Generated functions should be
  marked `nounwind`; the runtime library must be compiled with unwinding
  disabled or otherwise guarantee no host unwind crosses the boundary.

### Runtime library services

Provide a small `some-lang-rt` static library with a stable C ABI:

- allocation/reallocation/free,
- write bytes to stdout / flush,
- exact `print_i64` decimal formatting,
- exact `parse_i64` grammar (D05),
- source abort/notice and exit-code plumbing,
- matrix/row-view construction and operations,
- optionally String/format helpers once the standard library exists,
- debug/check hooks for loans, flags, and traces (compiled out in release).

Build it as a separate crate or a dedicated `native_runtime` module with a
narrow `extern "C"` surface. Do not link the compiler’s interpreter runtime into
generated programs. The runtime library must not depend on host-specific numeric
formatting where the source semantics are defined independently.

Linking can use the system linker or a C compiler driver. Adding this build
dependency is a real project cost; keep it isolated from the compiler’s normal
`cargo build` and make native output an explicit `build`/`emit` command.

## B.8 Suggested implementation phases

These phases assume the current subset and no user Drop/traits/modules yet.
Language-feature work in Part A can proceed in parallel only where it does not
change the ABI being frozen.

### Phase N0: Freeze the native contract and CGIR

- Freeze layout rules, ABI, abort/exit behavior, drop-glue interface, and check
  policy.
- Add an exact monomorphization key and reachability map; do not reuse
  `TypeSummary` as a codegen key.
- Implement layout computation and a deterministic layout dump.
- Define CGIR and a verifier: CFG, types, place projections, cleanup/flag
  consistency, abort/return termination.
- Add `dump cgir`/`dump layout` golden tests in addition to existing MIR dumps.
- Decide the `ResolvePlace` story: implement it or prove lowering does not emit
  it for native/accepted programs.

### Phase N1: Scalars, control flow, calls, abort

- Lower constants, locals, unary/binary/convert, branches, direct calls,
  returns, and abort.
- Implement checked numeric helpers/intrinsics and exact conversion behavior.
- Emit a trivial entry wrapper and link a minimal runtime.
- Differential-test numeric edge cases, evaluation order, recursion, and abort
  against the interpreter.

### Phase N2: Aggregates, references, arrays, Box, slices, cleanup

- Lower places/projections, references, tuples/records/enums, inline arrays,
  owned arrays, Box, and slices.
- Emit initialization/drop flags and structural drop glue.
- Lower explicit cleanup sets, including survivors and dependency-valid order.
- Keep bounds/allocation/matrix checks; implement runtime array/Box services.
- Differential-test field moves, partial init, early exits, loops, owned
  iteration, slice split/recombine, and abort-without-cleanup.

### Phase N3: Closures, callable families, generators, matrix

- Lower closure environments and callable dispatch; devirtualize known
  implementations.
- Lower generator frames as heap state machines preserving the `Initial`, each
  yield, and `Completed` partitions; implement resume dispatch, once-only
  completion cleanup, and the per-state address/loan rules for movement.
- Lower matrix/row intrinsics as runtime-library calls with exact validation.
- Differential-test the full `row_pipeline` example, including stdout, frame
  destruction order, and matrix membership.
- Add debug line tables and abort source locations.

### Phase N4: User Drop integration

- Implement the frozen Drop design in the interpreter first.
- Add monomorphized drop glue, user-destructor calls, drop-check, and
  full-check/drop-order tests.
- Native lowering should already have the drop-glue hook from N0/N2, so this is
  a semantic integration rather than an ABI rewrite.

### Phase N5: Optimization and production backend

- Add LLVM as an alternate emitter for optimized/release builds.
- Tune drop flags, devirtualization, frame allocation, and checks only after
  semantic equivalence.
- Add link-time/debug-info polish, binary-size measurement, and cross-target
  validation.
- Keep Cranelift as a fast development/test backend if it remains useful.

### Phase N6: Ecosystem features

- Modules/multi-file, standard library, static traits/bounds, methods, operator
  protocols, const eval, dynamic trait objects.
- Then separate compilation/incremental builds, FFI, threads, async, if still
  desired.

## B.9 Test strategy

Minimum required:

1. **MIR/CGIR golden tests.** Deterministic textual CGIR, layout dumps, drop-glue
   dumps, and cleanup plans. Golden output must use IDs, not host pointers or
   randomized map order.
2. **Differential execution on the corpus.** Compile and run every accepted
   `tests/cases/regression/valid*`, `examples/row_pipeline.lang`, and targeted
   generated programs under both interpreter and native. Compare stdout bytes,
   exit code, abort kind/reason/span, and where feasible observable storage
   effects. Dynamic loan checks should match in full-check mode.
3. **Negative parity.** Rejected programs must be rejected before codegen; do
   not let native execution discover a capability error. Unsupported constructs
   must remain structured unsupported.
4. **Fuzzing and property tests.** Grammar-based source generation plus MIR-level
   mutation. Compare interpreter/native outcomes and check invariants
   (no double drop, no use after drop in full-check mode, no leaked live loans at
   normal return, abort performs no cleanup).
5. **Sanitizers.** Build the runtime and generated code with ASan/UBSan in CI;
   add TSan for any future threading runtime. Run the differential corpus under
   sanitizers. Use `panic=abort`/`nounwind` and ensure abort paths do not leave
   undefined behavior in generated code.
6. **Debug/abort metadata tests.** Verify line tables and abort notices for
   nested calls, loops, generated closures, drop glue, and generator resumes.
7. **Limit tests.** In full-check/debug mode, execute with fuel/instruction
   limits and compare incomplete outcomes with the interpreter. Release native
   execution is not required to implement the interpreter’s instruction limit,
   but the CLI behavior must be documented.
8. **Drop/partial-init matrix.** Explicit tests for user destructors (once
   implemented), partial field moves, conditional vacancy, arrays with dynamic
   moves, early exit, frame suspension, destructor abort, and no cleanup after
   abort.
9. **Matrix representation tests.** Preserve the current trace claims: classifier
   counts, membership-table release, source-cell writes, group totals, and
   recombination. Numeric output alone is not sufficient.
10. **Deterministic rebuilds.** Re-running codegen on the same input should
    produce byte-identical dumps and stable symbol names. Object-file exact
    equality may depend on the backend; CGIR/layout dumps should be stable.

## B.10 Risks and mitigations

| Risk | Impact | Mitigation |
| --- | --- | --- |
| Generic monomorphization misses exact instances | Wrong layout/drop/ABI | Build explicit `(BodyId, Vec<TypeId>)` map; test every reached call site; dump instances |
| Drop glue assumes full initialization | Use of vacant fields, double drop | Drop flags plus drop-check; full-check tests for partial init |
| Generator frame relocation/state bugs | Dangling references, wrong resume | Heap frame first; preserve frame states/loan rules; row_pipeline and generator corpus |
| Niche/layout assumptions break pattern/drop code | Incorrect tags/offsets | No niche optimization initially; explicit tag + payload; layout dumps |
| Runtime loan checks removed too early | Undetected capability bug becomes UB | Keep full checks by default; fast mode opt-in only after audits |
| Matrix exact membership proved statically by mistake | Wrong-cell writes | Keep runtime membership/layout validation; do not duplicate coarse static proof |
| No-unwind assumption violated | Host panic/exception through cleanup | `nounwind`, panic=abort runtime, no foreign unwinding; test abort paths |
| User destructor changes cleanup order | Compatible source changes behavior | Freeze order/drop-check before backend; differential tests |
| Debug info for synthetic code is poor | Unusable native debugging | Stable span mapping; mark generated glue/frames; line tables early |
| Code size/compile time from monomorphization | Slow builds/large binaries | Reachability pruning; deduplicate instances; measure and set limits |
| ABI mismatch for aggregates/fat pointers | Cross-function corruption | Single documented ABI module; ABI conformance tests |
| Backend dependency/version churn | Build fragility | Isolate emitter; pin versions; keep CGIR backend-neutral |
| Separate compilation metadata incomplete | Wrong generic/drop behavior | Defer separate compilation until ABI/drop metadata stable |

## B.11 Recommended module structure

Do not add these files until the corresponding phase starts; this is a placement
recommendation, not a request to create empty modules.

```text
src/codegen/
  mod.rs                 public entry points, phase wiring
  ir.rs                  CGIR types, IDs, deterministic display
  verify.rs              CGIR structural/semantic verification
  reachability.rs        roots, reachable bodies, call graph
  monomorph.rs           exact (BodyId, Vec<TypeId>) instances, dedup, limits
  layout.rs              size/align/field offsets, enum tags, fat pointers,
                         closure/frame/array/Box/String/Matrix descriptors
  abi.rs                 calling conventions, sret, noreturn, symbol names
  lower/
    mod.rs
    program.rs           program-level traversal and instantiation
    body.rs              CFG and local/place storage
    place.rs             projections and checked address computation
    ops.rs               constants, copy/move, construct, numeric, convert
    term.rs              branch/switch/call/return/suspend/complete/abort
    cleanup.rs           cleanup sets, survivors, flags, drop-glue calls
    drop_glue.rs         structural and user destructor glue
    closures.rs          environments, callable dispatch, devirtualization
    frames.rs            generator state machines and frame object layout
    intrinsics.rs        runtime-library calls and inlining policy
  debug.rs               line tables, source locations, type metadata
  dump.rs                deterministic CGIR/layout/drop dumps
  emit/
    mod.rs               emitter trait / selection
    cranelift.rs         first backend
    llvm.rs              later optimized backend
    c.rs                 optional debug/bootstrap emitter
```

Recommended runtime boundary:

```text
src/native_runtime/     (or a separate crates/some-lang-rt crate)
  lib.rs                C ABI entry points
  alloc.rs
  io.rs
  parse.rs
  numeric.rs
  matrix.rs
  checks.rs             full-check loan/flag/trace hooks
  abort.rs
```

Keep the compiler’s interpreter runtime (`src/runtime`) separate from the native
runtime. Sharing value definitions is acceptable only if it does not force the
interpreter’s dynamic representation into generated code.

## B.12 Rough effort and priority

Rough, not a schedule commitment; assumes one or two experienced compiler
engineers and the current codebase size (~64k lines). “pw” = person-weeks, “pm”
= person-months.

| Work package | Priority | Rough effort | Notes |
| --- | --- | --- | --- |
| Native contract freeze, CGIR, layout, ABI, exact instances, dumps | P0 | 4-6 pw | Must precede emitter work |
| Scalars/CFG/calls/abort + checked numerics | P0 | 4-6 pw | First executable native subset |
| Aggregates/references/arrays/Box/slices/cleanup/flags | P0 | 8-12 pw | Largest core backend chunk |
| Closures/callable families | P1 | 4-6 pw | Devirtualization matters |
| Generators/frames | P1 | 6-10 pw | High semantic risk |
| Matrix/row runtime and intrinsics | P1 | 4-6 pw | Keep runtime validation |
| Debug info + abort/source locations | P1 | 4-6 pw | Needed for usability |
| User Drop design + interpreter + native glue | P1 | 8-12 pw | Design earlier; integration after core |
| Modules/multi-file/visibility | P1 | 6-10 pw | Before standard library split |
| Standard library baseline | P1 | 3-6 pm | String, formatting, collections, iterators |
| Static traits/bounds/type erasure | P1 | 3-6 pm | XL; static first, trait objects later |
| Optimized LLVM backend/release checks | P2 | 8-12 pw | After semantic parity |
| Const eval, methods, operators, dynamic traits | P2 | 3-8 pw each | Convenience/ecosystem |
| Separate compilation/incremental | P2 | 3-6 pm | ABI/metadata heavy |
| FFI/raw pointers | P2 | 3-6 pm | Unsafe boundary required |
| Threads/async | P3 | quarters | Runtime + capability model |
| Exact matrix static proofs / machine-checked safety | P3 | research | Do not block native backend |

A reasonable first milestone is a native backend for the current accepted subset
in roughly 6-9 person-months, excluding user Drop/traits/modules/std. A credible
application language with modules, a standard library, traits, and Drop is much
larger: plan for 18-30+ person-months, with concurrency/FFI/separate compilation
additional.

## B.13 Key conclusions for implementation

1. **Freeze the semantic ABI before writing an emitter.** Drop, layout,
   initialization flags, abort, and monomorphization must be decided first.
2. **Use exact `TypeId` instantiation, not `TypeSummary`.** The existing
   specialization table is a regularity admission check, not a monomorphization
   map.
3. **Build CGIR and a verifier.** Do not lower straight from dynamic MIR to
   machine code in one pass.
4. **Start with Cranelift; add LLVM for optimized/debug-quality output.** Keep
   the CGIR backend-neutral.
5. **Keep source-semantic checks and the interpreter oracle.** Release-fast
   loan-check removal is a later, gated decision.
6. **Represent partial initialization explicitly.** Drop flags are not optional
   for the current language’s partial-move/vacancy behavior.
7. **Heap-allocate generator frames first.** Optimize to inline frames only with
   a proven no-escape/no-relocation condition.
8. **Do not block native codegen on exact matrix proofs or full verification.**
   Keep the runtime checks that are already part of the contract.
9. **Treat Drop as a language design task, not a codegen detail.** It touches
   analysis, cleanup, arrays, frames, generics, and the ABI.
10. **Sequence ecosystem work deliberately.** Modules and traits are prerequisites
    for a real standard library; methods/operators/FFI/async should follow the
    core native backend.
