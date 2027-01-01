# Source syntax

This document defines the source language. Types
specify value shape. The compiler derives dependency, permission, initialization,
and cleanup effects from typed bodies using the capability ledger described in
[the semantic design](semantics.md).

The language uses braces, semicolons, postfix type annotations, and explicit
ownership operations. References are ordinary values. Function summaries record
whether a call retains an input reference. The source has no lifetime parameters.
Examples can be function-body fragments with typed surrounding values and helper
functions in scope. Library operations come from the prelude and imported modules.

## 1. Lexical Rules and File Structure

Source files are UTF-8. Identifiers use `[A-Za-z_][A-Za-z0-9_]*` and are
case-sensitive. `_` alone is a pattern wildcard. Whitespace separates tokens;
indentation and newlines have no syntactic meaning. Use `//` for line comments
and non-nesting `/* ... */` for block comments.

Reserved words:

```text
as break continue drop dyn else enum export extern false fn for gen if impl import in
interface let match move mut
requires return struct true unsafe vacant while with yield
```

`private` marks a struct field when it precedes the field name.
`no_park` and `no_affinity` modify external functions after the result type.
`owned` restricts who can implement an interface operation when it precedes
`interface`. These spellings can serve as identifiers elsewhere.
`law` and `prove` introduce proof declarations. A proof block recognizes
`given`, `holds` and `reach`. A named assertion recognizes `assert` after
the marker name. These words keep their usual use as identifiers elsewhere.

Primitive type names are also reserved:

```text
bool void never
i8 i16 i32 i64
u8 u16 u32 u64 usize
f32 f64
```

The lexer takes the longest operator token. The parser separates a closing
type bracket or a selector's `=` from adjacent punctuation. For example,
`Box<Box<T>>=x` ends two type lists before the assignment. In expressions,
explicit type arguments start with `::<`.

Integer literals use decimal, `0x` hexadecimal, or `0b` binary notation.
Underscores can separate digits. Decimal floating literals have a fraction or
exponent: `1.5`, `2e3`. A fraction needs digits on both sides of its dot, so
`0..4` is an integer range. A leading sign is an operator.

Double-quoted strings contain UTF-8 bytes and support `\n`, `\r`, `\t`, `\0`,
`\"`, and `\\`. Ordinary quoted strings occupy one line.
Raw strings start with `r`, zero or more `#` characters and a double quote.
A double quote followed by the same number of hashes closes the literal.
Raw strings preserve newlines and backslashes. For example, `r#"a"b"#` holds
the three bytes `a"b`. A string literal produces `&[u8]` backed by immutable
program-lifetime storage. Use `Array<u8>` for owned bytes. The standard module
[`/string`](../std/string/README.md) exports the owned UTF-8 type `String`.

A file contains imports and declarations for types, functions, generators,
destructors, interfaces, implementations, and external C bindings.
Declaration order does not matter. Use `export` to expose a declaration or
forward an import. Each file has access to the fixed prelude. Executable
statements belong inside a body. Execution starts at `fn main() -> void` in
the entry file. See [modules and visibility](../skills/some-lang/references/13-projects.md#131-modules-and-visibility).

An import path omits the `.lang` suffix. A path starting with `./` or `../`
selects a file relative to the importing module. A leading `/` selects an
exact SDK export. Every other path must match a package export. For example,
`import data/model;` requires the export `data/model` even when
`./data/model.lang` exists. Use `import ./data/model;` to select that file.
The same rules apply to `export import` and generated imports.

Braces delimit blocks. Simple statements end with `;`. Comma-separated lists
permit trailing commas. There is no automatic semicolon insertion. Redeclaration
in the same scope is an error; an inner scope can shadow an outer name.

The top-level form `drop(g: &mut Guard) { ... }` declares a destructor for
the module's `Guard` type. Each struct or enum can have one destructor. The
receiver is its only parameter. The result type is implicitly `void`.
The declaration has no callable source name and cannot take an `export` prefix.
A generic declaration such as `drop<T>(g: &mut Guard<T>) { ... }` must
use each declared generic parameter exactly once as a target type argument.
Destructors apply to all instances of the target type.

### Source transformation sites

One or more `@(expression)` headers precede a transformation input.
At module scope the input can be a complete declaration, including its
`export` modifier, or an import. At item, expression, type and pattern
positions an explicit input can use braces or a raw string. Braces nest
outside some-lang strings and comments. The interior text is preserved,
including whitespace, and may belong to another language.

An item replacement must parse as zero or more complete items or imports.
Other positions require one complete node in the corresponding grammar.
An expression replacement binds as a single operand including before
postfix operators. The spelling `@name` still denotes a mutable binding.
See [source transformations](meta.md) for stacking and expansion order.

## 2. Types and Ordinary Values

| Type | Meaning |
| --- | --- |
| `i8` through `i64`, `u8` through `u64` | Signed and unsigned integers of the stated width. |
| `usize` | An unsigned integer with the target's object-size width. |
| `f32`, `f64` | Binary32 and binary64 floating-point values. |
| `bool` | `true` or `false`, with no numeric conversion. |
| `void`, `never` | The unit type with value `()`, and the type with no returning value. |
| `(A, B)` | Tuple; `(x,)` is a one-element tuple. |
| `[T; N]` | An inline array with a literal nonnegative length. |
| `Array<T>`, `Box<T>` | Owners of growable array storage and a separate `T` allocation. |
| `&T`, `&mut T` | A shared reference or exclusive reference to a `T`. |
| `&[T]`, `&mut [T]` | A shared or exclusive sequence view. |
| `&dyn I<A>`, `&mut dyn I<A>` | A borrowed interface view. The receiver type is erased and the other type arguments are fixed. |
| `Box<dyn I<A>>` | An owned interface value. The box stores one concrete receiver and its dispatch tag. |
| `Option<T>`, `Result<T, E>` | Ordinary prelude enums. |
| `fn(A, B) -> R` | A callable shape whose concrete implementations retain their flow summaries. |

`[T]` describes a sequence of runtime length and cannot be a standalone owned
local in this PoC. References can carry metadata, such as a sequence length.
Sequence views initially describe contiguous elements; other layouts can use
ordinary view types with checked indexing contracts.

Annotations supply expected types. Without context, integer literals default
to `i64` and floating literals to `f64`. The compiler checks the range of an
integer literal after applying its sign, so `-128` can have type `i8`.
The compiler rounds a decimal floating literal directly to the nearest value
of its inferred type. Ties go to the value with an even significand.
The compiler rejects a literal that rounds to infinity.

There are no implicit numeric conversions. `value as Type` performs an explicit
numeric conversion under the rules in Section 4. Recoverable conversion failures
use library operations that return `Result`. Integer arithmetic aborts on overflow
or division by zero in every build mode; signed division truncates toward zero.
Floating operations use their stated precision, including infinities and NaNs.

`void` is an ordinary value. A block with no final value, a `void` call, or a
`void` `if` may initialize a `void` binding or be materialized and discarded; the
expression still runs, and the binding stores no payload.

`[1, 2, 3]` constructs an `Array<i64>` unless an expected inline-array type selects
`[T; N]`; that case requires exactly `N` elements. Empty literals need an element
type from context. `array::<T>()` constructs an empty owned array.

`&[a, b]` produces a shared slice backed by a temporary inline array.
The compiler evaluates the elements in source order. A direct call argument
keeps its temporary until the call returns. A local initialized with a
borrowed literal keeps the temporary in its enclosing scope.

Scalars, shared references, function items, and aggregates whose components are
all copyable can copy implicitly. Copying preserves reference dependencies.
Owned allocations and exclusive references are not implicitly copyable.
A closure follows the copy rules of its environment fields; copying an environment
does not introduce hidden shared mutable storage. Generator frames are not
implicitly copyable. All copies and transfers still undergo capability checks.

## 3. Bindings, Places, and References

```text
let limit: i64 = 16;
let scale = 0.5;
let @total: i64 = 0;
let @pending: Array<u8>;

let view = &mut total;
*view += 1;
drop view;
total += 1;
```

`let name` creates an immutable binding. `let @name` permits reassignment and
writes through any owned place: fields, tuple slots, indexes, and box payloads.
It is also required to take an exclusive borrow, to `push` into an owned array,
and to call a closure that mutates its environment. `@` belongs to the binding,
not its type. Only a mutable binding with an explicit type can omit its
initializer; it starts vacant. An immutable binding can still be consumed.
Initializers resolve names before introducing their new bindings.

Initialization may be componentwise for a mutable binding, as in `let @r: R;`
followed by assignments to `r.a` and `r.b`. Present components are tracked
separately, and partial cleanup skips the ones that were never initialized or
were moved.

A place is a binding, field, indexed element, or dereference. Parentheses can
group a place. `*reference` accesses its target, and `*box` accesses an owned
allocation. Field access uses explicit dereference, as in `(*reference).field`.
Index and slice bases are the one narrow exception: when the base of an index or
slice place is a reference to an indexable container, the compiler dereferences
that reference once automatically. Thus `view[1]` and `&view[1..3]` are accepted
for a sequence view `view`, and `(*view)[1]` remains an equivalent explicit
form. The same rule applies when the reference comes from a pattern binding, a
record or tuple field, or a function result. The extension is limited to one
reference level on an index or slice base; it does not make field access, calls,
or arbitrary projection chains implicit. Field and index access on owned
aggregates follows the owner's binding permissions.

Value construction uses the same rules in assignments, calls, returns, aggregate
fields, and closure captures:

- A fresh value transfers directly to its destination.
- Reading a copyable place produces a copy.
- `move place` transfers an existing value and leaves its source vacant. The
  operand of `move` must be a place; moving a literal or other non-place
  expression is not part of the language.
- `&place` creates a shared reference; `&mut place` creates an exclusive reference.
  Both require a valid place and compatible permissions.

A wildcard declaration is `let _ = expression;` or `let @_ = expression;`; an
uninitialized `let _;` or `let _: T;` is rejected. A non-place operand of `move`
is a source error. The same place requirement applies to `drop`.

A reference can be assigned, stored, returned, or captured as a value. Its lenders
must remain valid. Exclusive references are affine values, so transferring an
existing one requires `move`. `&*view` and `&mut *view` create child references
when the current permissions permit the corresponding reborrow.

```text
struct Window {
    samples: &mut [f32];
    weights: &[f32];
}

let window = Window {
    samples: &mut samples[start..end],
    weights: &weights[..],
};
```

A local immutable binding can own an exclusive reference and write through it
because the referent, not the descriptor, is mutated. This includes a reference
reached through an immutable field or box (`*q.r = 2`, `*(*c) = 8`) and an
exclusive slice half bound by a pattern (`l[1] = 9` after `split_at`). Changing
the reference descriptor itself, taking `&mut` of owned storage, writing through
an owned place, or `push` still requires a mutable binding. The loan still
suspends the lender, so the lender cannot be read, written, or moved while the
reference is live. A shared reference to a descriptor does not duplicate or grant
its exclusive authority.

`array[i]` selects an element place. `array[start..end]` selects a sequence place
for borrowing; omitted bounds mean zero and length. Bounds are checked and abort
on failure. A sequence reference may be indexed or sliced directly, as in
`view[i]` or `&view[start..end]`; the index/slice base rule supplies the one
implicit dereference, and `(*view)[i]` remains valid. The checker can prove that
two accesses select disjoint half-open ranges of the same sequence. It uses
the evaluated bounds at each access. The runtime still checks the bounds.
Use `split_at` to establish separation when the checker cannot infer it.

Moving an element out leaves a hole. Hole facts propagate through an exclusive
`&mut` helper and through a returned array, and a conditional repair yields a
may-be-vacant result rather than a full one. `len(&array[..])` observes only the
length and is allowed while a hole is present; reading or removing the vacant
element is rejected. `push`, clearing, or removing a different element is allowed
and resets stale per-element facts conservatively.

Assignment resolves its destination once, evaluates the incoming value, checks
cleanup of any old value, and stores the new value. The destination's storage
must remain valid during evaluation. A proved vacancy needs no old-value cleanup.
Compound assignment such as `+=` evaluates the destination once. Moving an indexed
element also requires valid selection and initialization facts; `remove` returns
an element while closing the container's gap.

`drop place;` destroys present components in place; it does not relocate the value
first. Scope exit cleans up remaining initialized components in a valid dependency
order. Temporary holes require state-aware cleanup. A local reference can end
at its last use on a control-flow path. An explicit drop counts as a use.
A move transfers the dependency. A copy can keep the dependency live through
a different holder. Last-use analysis preserves the cleanup of resources
and values with destructors.

A complete value with a declared destructor first runs its destructor with an
exclusive reference to its original storage. Normal return starts recursive
cleanup of the owned fields. A source abort terminates the process immediately.
Explicit drop, assignment over a live value, and normal scope exit use this
same sequence. The receiver must stay live and in place during its destructor.

A complete value with a destructor can move as a whole. It cannot copy
implicitly or lose a field through a partial move. To retrieve a field,
use [`mem::replace`](../std/mem/README.md#replace). The operation transfers
the old field to the caller and installs the new field before control returns.
A partially constructed value cleans its initialized fields without invoking
the outer destructor.

### Local assumptions on array access

An explicit `unsafe` block permits three special forms. Each form has the
type and value of its last operand.

| Form | Required operands |
| --- | --- |
| `unsafe { assume_disjoint(x, &mut a[j]) }` | Each leading name holds one live local borrow from the same sequence. The new access reads, moves, or borrows an element, or borrows a subslice. |
| `unsafe { assume_initialized(move a[j]) }` | The only operand reads, moves, or borrows one element of an owned array. The element must have no reference, callback, or protocol dependency. |
| `unsafe { assume_target(a, &mut s[j]) }` | `a` owns a candidate `Array<T>`. The new borrow selects an element or subslice of a slice of Boolean, integer, or floating-point values. |

Use `&` for a shared borrow. Write each leading operand as the name of
a local binding or parameter. `assume_disjoint` takes one or more distinct
names, as in `assume_disjoint(x, y, &mut a[k])`. `assume_target` takes
exactly one owner. Write the last operand as an indexed selection from
a local binding or parameter. Use `a[j]` for a copy and `move a[j]` for
a move. The ordinary copyability and move rules apply. Except in
`assume_initialized`, the sequence can have one implicit or explicit
dereference. Leading names add no use or capture. The claim applies
after evaluation of the indices and bounds.

You can nest `assume_disjoint` with `assume_initialized` or
`assume_target` in either order. In a nested call, the last argument
of the outer call is the inner call. Both claims apply to the same
access. A kind can occur only once. The two source requirements of
`assume_initialized` and `assume_target` are incompatible.

Use an unqualified call without type arguments in the same function or
closure as the `unsafe` block. Ordinary declarations of these names take
precedence. The block keeps the normal ownership checks. See
[local unsafe assumptions](unsafe-assumptions.md) for the obligations.

## 4. Expressions and Blocks

Precedence runs from tightest to loosest:

| Level | Operators |
| --- | --- |
| Postfix | Calls, field access, indexing, `?` |
| Prefix | `move`, `&`, `&mut`, `*`, `!`, `~`, unary `-`, unary `+` |
| Conversion | `as` |
| Product | `*`, `/`, `%` |
| Sum | `+`, `-` |
| Shift | `<<`, `>>` |
| Bitwise | `&`, then `^`, then `\|` |
| Range | `..` |
| Named infix call | A function path in backticks |
| Comparison | `==`, `!=`, `<`, `<=`, `>`, `>=` |
| Conjunction | `&&` |
| Disjunction | `\|\|` |

Arithmetic, bitwise and conversion operators associate to the left. Named
infix calls also associate to the left. Prefix operators associate to the
right. Comparisons and ranges cannot chain. Parenthesize a comparison
used inside a bitwise expression.
Conditions require `bool`. Boolean `&&` and `||` short-circuit. Overloaded
logical operators evaluate both operands from left to right.

Enclose a function path in backticks to call it with two operands. The path
can include module qualifiers and explicit type arguments. The usual call
rules for name resolution, moves and borrows apply. The call evaluates
each operand once, left to right. Spaces around the backticks are optional.

```text
x`combine`y                       // combine(x, y)
x `util::choose::<i64>` y         // util::choose::<i64>(x, y)
a `dot` b * scale > threshold     // dot(a, b * scale) > threshold
a `merge` b `merge` c             // merge(merge(a, b), c)
```

An explicit conversion has the form `expression as NumericType`. In the PoC,
`NumericType` is one concrete primitive integer or floating type name, including
`usize`. The parser consumes one type-name token after `as`; generic and composite
targets are outside this syntax. The operand must have a numeric type. Resolve
its type independently of the target, then evaluate the operand once and convert
its value. The target does not change the operand's literal inference.

```text
let rows: usize = 12;
let signed_rows = rows as i64;
let ratio = signed_rows as f64 / 5.0;
let truncated = 3.75 as i32;
```

| Conversion | Behavior |
| --- | --- |
| Same numeric type | Preserve the value. |
| Integer to integer | Preserve the mathematical value if it fits; otherwise abort. No wrapping or saturation. |
| Integer to floating | Round to the destination precision using nearest value, ties to even. Precision can be lost. |
| Floating to integer | Reject NaN and infinities by aborting. Truncate a finite value toward zero, then abort if the resulting integer is outside the destination range. |
| Floating to floating | Round to the destination precision using nearest value, ties to even. A finite value that rounds beyond the finite range becomes signed infinity. Preserve signed zero and infinities; NaNs remain NaNs, with no payload guarantee. |

Thus `-x as f64` means `(-x) as f64`, and `x as f64 / y` means
`(x as f64) / y`. Chained conversions apply in order and retain every intermediate
check and rounding step. All build modes use these rules. Recoverable conversion
operations return `Err` for the cases where the corresponding `as` would abort.

`as` does not convert Booleans, enums, references, owners, or view layouts. It
cannot reinterpret storage or create permission. Reference reborrowing and
checked view construction use their existing operations.

Use `bit_cast<From, To>(value: From) -> To` to reinterpret numeric bits.
At the call site, both types must resolve to concrete integer or floating-point
types of the same width. The result preserves every bit, including the sign of
zero and the payload of a NaN. The expected result type can supply `To`.

```text
let n: i32 = -1;
let unsigned: u32 = bit_cast(n);              // 4294967295
let negative_zero = bit_cast::<u32, f32>(0x80000000);
```

Built-in numeric binary operations require matching operand types after
literal inference. `%` and bitwise operations require integers. Shift counts
must be nonnegative and less than the operand width. Invalid counts abort.
Unsigned right shift is logical. Signed right shift is arithmetic. Built-in
equality supports matching scalar numeric or Boolean types. See
[operator selectors](#operator-selectors) for other operand types.

A block contains statements and an optional final expression. A final expression
without `;` supplies the block's value; otherwise the block produces `()`.
`return value;` exits the nearest function or closure. Its operand follows the
same value rules as a block result. A `void` function can use `return;` or finish
with a `void` block. A `never` function has no returning path.

`never` is bottom at value sinks. A `never` expression can initialize any
expected type, supply an aggregate field, argument, result, `return` operand,
closure body, or generator yield, and terminate the current block without
producing a continuing value. This includes a diverging initializer block such
as `let y = { let z = move x; abort(); };`: the right-hand side has type `never`,
no `let` store occurs on that path, and execution aborts. When branches join, a
`never` branch does not determine the common type of the continuing branches.

```text
fn magnitude(x: i64) -> i64 {
    if (x < 0) { -x } else { x }
}

let size = if (compact) { 16 } else { 64 };
```

An expression statement must produce `void` or diverge (`never`). A
semicolon ends a statement. It does not discard a value. Blocks and
control-flow statements can omit the semicolon. A final expression without
a semicolon supplies the value of the enclosing block.

Use `let _ = expression;` to discard a value explicitly. The program
evaluates the expression once and cleans up its result at the end of the
statement. Ownership rules still apply. For example, a `Task` requires
`join` before destruction.

```text
let _ = parse_i64(text);   // Ignore the entire Result.
let _ = parse_i64(text)?;  // Propagate an error and discard the integer.
```

Standalone `{ ... }` blocks create nested scopes. A block used as an initializer,
argument, or result follows the ordinary expression rules. No block placement
restriction depends on line breaks.

### Proof assertions

Name a position with `#name;` or a Boolean check with `#name assert expr;`.
Names must be unique within a function. An assertion evaluates the expression
once. A false result aborts execution. A [native build](cli.md#native-assertion-code)
without `-g` can omit the failure branch when Lean proves the condition for this executable.
A marker alone does not request a theorem. Use a module-level `prove` block
to select the obligations.

```text
fn successor(x: u8) -> u8 requires(x < 255) {
    let y = x + 1;
    #larger assert y > x;
    #done;
    y
}

prove successor {
    reach #done;
    holds #larger;
}

prove {
    holds successor#larger;
}
```

- `prove f { ... }` starts at `f` with independent inputs. Use `#name`
  inside the block.
- `prove { ... }` starts at the selected executable. Use `f#name` inside
  the block. Qualify imported functions with their module alias.
- `reach` requires a visit. `holds` requires each evaluation to finish
  with `true`. Both can select the same assertion. Its position is the
  start of evaluation. A bare marker accepts only `reach`.

A proof block can bind type and function parameters by name, as in
`prove check_sort[T = u8, less = asc] { holds #sorted; }`. Omitted type
and function parameters remain universally quantified. Ordinary value
parameters always range over the admitted inputs.

#### Laws and proof premises

```text
import law /algorithm/Order as ord;

law Ascending(T: type, less: fn(&T, &T) -> bool) =
    ord::AcceptsSmaller(T, less) + ord::RejectsEqualOrLarger(T, less);

prove Ascending(u8, asc);

prove check_sort {
    given Ascending(T, less);
    reach #sorted;
    holds #sorted;
}
```

`import law` imports explicitly exported Lean predicates. A some-lang
`law` combines them with `+` (conjunction). Each parameter denotes a type
or an operation. `T` and `T: type` both denote an unconstrained type.
A bound such as `T: Ord` selects the operations required by the predicate.
A callable parameter specifies the signature of the selected implementation.
Law arguments are names, including primitive types and module-qualified
names. They cannot be arbitrary runtime expressions.

`prove Ascending(u8, asc);` requires a theorem. Each `given` introduces a
premise of the independent block's goals. Put all premises before the first
goal. A program block accepts no premises. A premise has no runtime effect
and cannot satisfy an interface bound during compilation. Import
[`/algorithm/laws`](../std/algorithm/README.md#comparison-laws) to use
standard combinations. See
[law bindings and composition](../skills/some-lang/references/15-proofs.md#law-bindings-and-composition).

#### Visits, reachability and input storage

A marked assertion takes a Boolean expression. A `holds` goal requires
the expression to finish with `true` in the same invocation at each visit.
The expression can call functions, move values and update state. Normal
ownership rules and short-circuit evaluation apply. A program can return
before the assertion without violating `holds`.

A `reach` goal requires a visit on each fair execution. A program goal
accepts a visit in any invocation. An independent goal requires a visit
in the initial invocation for each input that passes its [preconditions](#function-preconditions).
An earlier abort, return or infinite loop can prevent that visit.

An independent invocation starts with one task. Each input reference gets
separate backing storage, including references inside aggregates. The
domain excludes references to the same location and slices of one shared
allocation. To model those calls, construct the references inside an entry
function. See [input storage and aliasing](../skills/some-lang/references/15-proofs.md#input-storage-and-aliasing).

For a program goal inside a closure, use the name of the enclosing
function. For a site in an `impl`, use the interface operation name. A
goal such as `holds level#ok;` checks each concrete implementation in the
graph that declares `#ok`. A declaration needs a concrete target.
An independent proof selects a named ordinary function.

Supply each [required proof](cli.md#select-proofs-for-an-entry) next to
the module that contains the `prove` declaration. A missing or invalid
required proof prevents execution and native code generation. Standalone
source files require proofs by default.

## 5. Functions, Calls, and Borrow Contracts

```text
import /fmt as fmt;

fn replace<T>(slot: &mut T, replacement: T) -> T {
    let old = move *slot;
    *slot = move replacement;
    move old
}

fn main() -> void {
    let @current: i64 = 1;
    let previous = replace(&mut current, 2);
    @(fmt::println) { previous };
}
```

Named functions declare parameter and result types. A parameter is `name: Type`;
`@name: Type` permits mutation of its owned local value. Parameters receive values.
Passing an existing noncopyable local value requires `move`. An ordinary
call uses an explicit borrow. A receiver selector can supply the borrow
on its designated parameter. An
exclusive-reference parameter is reborrowed when it is passed directly as an
exclusive-reference argument, including a reference parameter of a prelude
operation, so `set(slot, value)` does not need `move slot` inside a function
whose parameter is `slot: &mut T`. A local that merely holds an exclusive
reference still requires `move` or an explicit child borrow. The index/slice
base rule in Section 3 is the only implicit dereference. All argument permissions
must remain compatible when the call starts.

Type arguments can be inferred from arguments and the expected result. Otherwise
write `identity::<i64>(value)`. Types use `Array<i64>`, and declarations introduce
parameters with `fn identity<T>`. Expression parsing never treats `f<T>(x)` as a
generic call. Explicit specialization also applies to function values and record
constructors, such as `identity::<i64>` and `Pair::<i64, bool> { ... }`.

The compiler can use a later argument to infer the parameter types of
an earlier callback. Array elements and the result expressions of branches
can also supply a shared expected type. Each branch keeps its own local
bindings during inference. Expressions still execute in the specified
order. See the [inference tests](../tests/interface_expression_inference.rs).

References have the same dependency rules in parameters, results, and stored
fields. A completed flow summary records which input loans survive in the result
or updated environment. A call does not assume that all input loans end at return.
Cleanup and replacement effects also come from checked bodies and their summaries.
Imported or foreign operations require contracts that supply the same information.

An ordinary exclusive-reference parameter requires a fully initialized target at
entry and on every return, including `Err`. This is a boundary requirement, separate
from permission to keep the reference alive. A callee may temporarily move out of
its target, but must restore it before returning. Full initialization does not
promise the old value, rollback, or unrestricted post-call access.

Only an explicit `vacant` parameter can weaken the error-return initialization
contract. Ordinary loan restoration obligations cannot be erased by generic
wrappers, closure storage, or callable type annotations. Ending an ordinary loan
also requires its target to meet the loan's restoration contract.

Recursion and mutual recursion use the finite-schema and summary rules. Generic
bodies use only operations available from their declared types. A callable type
such as `fn(T) -> U` records argument and result shape; the checker retains the
associated implementation, environment state, and operation summary. It does not
infer repeatability or unrestricted environment access from that shape alone.

Callable variance follows the value order: parameters are contravariant, results
are covariant, and `never` is bottom. A function returning `never` can satisfy an
expected callable with any result type, and a function accepting an ordinary
value can satisfy an expected callable with a `never` parameter. The reverse
directions are rejected.

### Function preconditions

Write each `requires(expr)` after the result type and any receiver selector,
before the opening brace of a function or implementation. Omit the semicolon.

```text
fn check_division(n: usize, d: usize) -> void
    requires(d > 0)
    requires(n / d > 0)
{
    #valid assert n >= d;
}

prove check_division {
    reach #valid;
    holds #valid;
}
```

The function evaluates the Boolean conditions once in source order before
the first body statement. The first false result aborts the call. For example,
when `d` is zero the function stops before evaluating `n / d`.

Only the initial invocation of an independent entry can exclude an input
from its local obligations by returning `false` from a precondition.
Each condition that starts must produce a Boolean result. An abort or an
infinite loop in the condition cannot exclude an input. The body starts
with the effects of the successful checks. Every checked call from a caller,
including a recursive call, must satisfy the callee's preconditions.

### Interfaces, implementations, and receiver selectors

A bound `T: I` requires the type argument for `T` to satisfy interface
`I`. The constraint can name an operation, a marker, or an alias. For example,
with `import /fmt as fmt;`, `T: fmt::Format` requires an implementation
of `fmt::format` for `T`. Write `impl fmt::format` to supply the operation.
The bound leaves the type of each value intact. A parameter declared
`&dyn fmt::Format` instead accepts a borrowed interface view and selects
the implementation for that value at run time.

```text
interface<I -> Item> fn read(i: &I) -> Item = .read;
interface Reader<A> = read<A>;
impl read<i64>(i: &Counter) { (*i).value }
fn get<I: Reader<Item = _>>(i: &I) -> Item { i.read() }
```

The first interface type parameter denotes the receiver type. Written type
arguments in bounds, calls, and implementations fill subsequent type
parameters. An `impl` can declare generic parameters before the operation
name. It must match the operation's parameter and result types after
substitution. Omitting its result annotation uses the substituted result
type. Every use requires a unique applicable implementation in the program.

A marker declaration has the form `interface Name;` or `unsafe interface Name;`.
A marker contributes a compile-time requirement and has no callable member.
Write `impl Name for T;` to implement a safe marker on a nominal type in its
defining package. A positive implementation of an unsafe marker requires
`unsafe impl`. Write `impl !Name for T;` to exclude the marker. For a generic
receiver, introduce each receiver parameter exactly once with `impl<...>`.
The declaration covers all instantiations of the receiver.

The fixed prelude declares `Copy`, `Send`, and `Sync`. The compiler also
derives these markers structurally. An explicit negative implementation
disables structural derivation for its receiver. An explicit positive
`Copy` implementation requires a copyable representation. Use a positive
unsafe implementation of `Send` or `Sync` to certify an external contract.

An `owned interface` operation accepts implementations from its defining
package and the package that defines the receiver. The standard library defines
`clone` as an owned operation and `Clone` as its constraint alias.

An arrow in an interface parameter list declares a functional dependency.
In `<F, Input -> Output>` the same pair of `F` and `Input` always determines
the same `Output`. A positive bound can bind a determined type with
`Item = _`, including a nested bound such as `Item = _: format`. The name
is available throughout the declaration. It adds no argument to the
caller-visible generic parameter list.

The compiler checks functional dependencies after collecting all implementations.
It first unifies the input patterns of each pair of implementations. If the
outputs differ, it checks both sets of bounds under that same substitution.
The pair is valid if no reachable combination can give different outputs.
For example, a Boolean comparison for `T: partial_cmp` and a query comparison
for `Column<D, T>` can coexist while no applicable column type implements
`partial_cmp`. Adding such an implementation can introduce a conflict.
An incomplete proof cannot establish that the bounds are disjoint. Even
when the outputs agree, each call still needs a unique implementation.

`interface Name<A> = ...;` assigns a name to an expression of interface
constraints. Use `A + B` to require both, `A - B` to remove the requirements
of `B` from `A`, and `A + !B` to require `A` and exclude `B`. The
compiler must prove absence for each excluded operation or marker. An unknown
property or ambiguous implementation cannot establish absence. A positive
implementation of an `unsafe interface` must use `unsafe impl`.
Using the operation or a bound in safe code needs no `unsafe` block.

`= .name` attaches a selector to the first parameter of a generator, an ordinary function
or interface operation. Use `= parameter.name` to designate another parameter.
The receiver fills that parameter slot. Remaining arguments fill the other
slots from left to right. All expressions execute in the resulting ordinary
call order. A selector first accepts the receiver as written. If its parameter
expects `&T` or `&mut T`, the compiler can borrow an addressable `T` under
the ordinary borrow rules. This conversion applies only to the receiver.

An unqualified callable field takes precedence over a selector. Selectors
follow the import and export visibility of their declarations. Use
`value.alias::name(args)` through an import alias. Declarations in the same
module cannot share a selector for overlapping receiver types, including
reference variations. Across imports the compiler reports ambiguity at the
call. A selector alone does not denote a function value.

Functions and generators in one module can share a value name if they
declare the same dot selector and their receiver types do not overlap.
Use dot syntax to call an overload. Give each declaration a distinct value
name if you need to call it by name or pass it as a function value.

The receiver type selects the declaration. Once that choice is unique,
the other arguments and the expected result can determine missing type
arguments in the receiver expression. This inference also applies when
an interface operation produces the receiver.

Use `&dyn I<A>` or `&mut dyn I<A>` to borrow a receiver with a runtime
choice of implementation. Supply all non-receiver interface arguments. Each
operation in the view requires a first parameter of type `&T` or `&mut T`,
where `T` is the erased receiver type. The erased type may appear only in
that parameter. A view containing an exclusive receiver operation requires
`&mut dyn`. Converting a concrete borrow preserves its loan. A view can
include markers. For example, `interface Worker = get + Sync;` permits
transfer of an `&dyn Worker` across tasks. A conversion between views can
discard marker guarantees. Each guarantee in the destination must already
hold in the source view. See the
[dynamic dispatch examples](../skills/some-lang/references/06-interfaces.md#64-handling-heterogeneous-sequences-with-dynamic-dispatch).

To own a receiver, give `boxed(value)` an expected type of `Box<dyn I>`.
The compiler checks the concrete value against `I` before erasure. Use
`&*owner` to borrow the payload and `&mut *owner` for exclusive access.
The same receiver and marker rules apply to these views. Move the box
to transfer ownership. The concrete value may itself contain borrows.

An existing `Box<T>` has a different payload layout. To move its value
into a new interface box, write `let b: Box<dyn I> = boxed(unbox(move a));`.
The usual relocation checks apply to `unbox`. The erased payload can
only be borrowed. A bare `dyn I` and `unbox(move b)` are invalid.
See the [widget dispatch example](gui-core.md#owned-widget-dispatch).

### Checked receiver projections

Use `dyn_ref::<T>(view)` to borrow a dynamic receiver as `Option<&T>`.
Use `dyn_mut::<T>(view)` for `Option<&mut T>`. Supply one explicit
type argument. A type parameter from the enclosing function is valid.
The result is `Some` only when the receiver has exactly that type,
including all generic arguments. Otherwise the result is `None`.

Pass an existing `&dyn I` or `&mut dyn I` to `dyn_ref`. The mutable
projection requires `&mut dyn I`. For a `Box<dyn I>`, write
`dyn_ref::<T>(&*owner)` or `dyn_mut::<T>(&mut *owner)`. A direct
shared projection can inspect the box even if `I` contains mutable
operations. The projection only lends the receiver.

The compiler supplies both operations. Use them in direct calls.
See the [projection examples](../std/prelude/builtins/README.md#dynamic-receivers).

### Operator selectors

The [operator prelude](../std/prelude/ops.lang) assigns each symbol and
arity to one interface operation. The operator follows `=` in the prelude
declaration. Backticks around the symbol are optional in the declaration.

```text
interface<L, R -> O> fn add(a: L, b: R) -> O = +;
interface<T -> O> fn pos(a: T) -> O = +;
interface<L, R -> O> fn lt(a: &L, b: &R) -> O = <;
interface<L, R> fn add_assign(a: &mut L, b: R) -> void = +=;
```

Use `impl` to supply an operation for a combination of operand types. The
operator interfaces are open to implementations from any package. Each
symbol keeps its precedence from Section 4. A local function named `add`
does not change the meaning of `+`. Use `import /ops as ops;` to refer to
the prelude operation by its qualified name `ops::add`.

```text
struct Point { x: i64; }
struct Shift { distance: i64; }
impl add(a: Point, b: Shift) -> Point { Point { x: a.x + b.distance } }
fn offset(p: Point, d: Shift) -> Point { p + d }
```

This implementation handles `Point + Shift`. To support `Shift + Point`,
supply a separate implementation for that pair.

Arithmetic, bitwise and overloaded logical operators take values. Use
`move` to pass an existing noncopyable owner. Comparisons borrow both
operands. The compiler can store a computed operand in a temporary for
the duration of the comparison. The result must respect the lifetime of
that temporary. A comparison can produce a library value such as a SQL
predicate. Use a bound such as `L: lt<R, bool>` when the caller needs a
Boolean result.

A compound assignment such as `xs[index()] += y` evaluates the destination
once. Its overload receives an exclusive borrow of that place. The
assignment operation returns `void`. Plain assignment, borrowing, moves,
dereferencing, casts, ranges and `?` retain their language-defined behavior.

### C bindings

`extern "C" type Name;` declares a nominal opaque handle. A direct call to an
imported C function must occur inside an `unsafe` block. End the declaration
with a semicolon to use the default ownership model.

```text
extern "C" fn sample(dst: &mut [u8]) -> i32;
extern "C" fn once(f: fn() -> void) -> void no_park model { f(); }
```

The default model permits any result of the declared type. It permits writes
to each object or slice element borrowed exclusively. It also permits any
sequence of synchronous callbacks.
Replace the semicolon with `model { ... }` when the checker needs a tighter
description. In the second declaration, the shim must call `f` exactly once.
Models never execute. They cannot contain assertions or reach markers.
External declarations cannot have `requires` clauses. A model supplies
no facts to a Lean proof.

Insert `no_park` after the result type to promise that the foreign
implementation itself never parks the calling task. Otherwise the compiler
assumes that it can park. The compiler also checks calls and cleanup in
the model.

The root task makes ordinary external calls on the main thread. With
`some-lang run`, this is the main thread of the C host process.
An ordinary external call binds a child task to its current worker for
the rest of the task's life. Use `no_affinity` only if the implementation and
the state it creates can tolerate a different worker after a suspension.
For example, a function that returns a handle tied to the current thread
must keep the default. A function that reads only the supplied bytes and
returns a number can use `no_affinity`. The two modifiers can appear in
either order, once each. Both preserve root placement and the requirements
for `Send` and `Sync`.
Keeping a worker does not give the task exclusive access to thread-local
data. Other tasks can use that worker while the task waits.

The C symbol has the spelling of the source function name before module resolution.
An imported function has one declaration in the program. The compiler generates
a C prototype for the shim with the following parameter and result types.

| some-lang type | C type |
| --- | --- |
| `i8` through `i64`, `u8` through `u64` | Corresponding `intN_t` or `uintN_t` |
| `usize`, `bool`, `f32`, `f64` | `size_t`, `_Bool`, `float`, `double` respectively |
| Opaque handle | `void *` |
| `void` result | `void` |
| `extern "C" struct T` | Generated C typedef `T` passed or returned by value |
| `&T`, `&mut T` parameters | Pointer to a const or writable `T` |
| `&[T]`, `&mut [T]` parameters | Pointer to const or writable elements and a `size_t` element count |
| `fn(A, B) -> R` parameter | `R (*)(void *, A, B)` and `void *` context |

The shim receives each parameter in declaration order. A callback accepts
scalars, handles and C structs by value. It can return any of these types
or `void`. Pass the supplied
context as the callback's first argument. The binding model specifies how
often the shim can call the callback.

#### C structs and typed borrows

```text
extern "C" struct Point { x: f32; y: f32; }
extern "C" struct Line { ends: [Point; 2]; color: u32; }
extern "C" fn translate(lines: &mut [Line], delta: Point) -> void;
```

The compiler writes these definitions and the function prototype to
`some_lang_ffi.h`. The C signature is `void translate(Line *, size_t, Point)`.
The header checks each struct's size, alignment and field offsets against
the target C compiler. C typedefs and C functions share one namespace.
Use distinct, unqualified names across modules. Use field names that are
valid in the shim's source language.

A C struct must have at least one field. It cannot have type parameters or
a destructor. Fields may contain scalars, opaque handles, other C structs
and nonempty fixed arrays of those types. A fixed array keeps its dimensions
inside a struct. Borrow an array as `&[T; N]` to pass a pointer to the entire
array, or as a slice to pass its elements and length. To pass an array by
value, wrap it in a C struct. Ordinary structs have no public C layout.

Native calls borrow the original storage. The interpreter sends a copy to
the C host and writes back exclusive borrows on normal return. The shim must
access only initialized objects within the borrow. It must preserve valid
field values and the slice length. Padding has no language value. Do not
compare object addresses or padding to infer language-level identity.
Permission to use a borrowed pointer or callback context expires when the
call returns. See the [model rules](semantics.md#44-summaries-as-interfaces)
and the [C tutorial](../skills/some-lang/references/11-ffi.md#passing-structs).

[Lean shadows](lean-ffi.md#describe-c-structs-and-typed-borrows) use the
declared fields and array dimensions. They can supply results, request
callbacks and update exclusive borrows. The proof observes the values
independently of target padding.

## 6. Structs, Enums, and Patterns

```text
struct Pair<A, B> {
    left: A;
    right: B;
}

enum Option<T> {
    Some(T),
    None,
}

enum Result<T, E> {
    Ok(T),
    Err(E),
}

let pair = Pair { left: 1, right: true };
let Pair { left: number, right: flag } = move pair;
```

Fields have explicit types and no default initializers. A field is visible
wherever the struct is visible unless its declaration starts with `private`,
as in `private handle: Handle;`. Only the declaring module can name that
field in a projection, a struct literal, or a record pattern.

Record construction names its type and every field exactly once.
Initializers run in written order. Tuples
use `(a, b)` and numeric field projection such as `tuple.0`. Parentheses also group
types and expressions; one-element tuples require a trailing comma.

Enum variants use qualified names: `Option::Some(value)`, `Option::None`, and
`Result::Ok(value)`. Unit variants have no parentheses. Arguments and expected
types determine generic arguments. Ambiguous types require an annotation.

Patterns support bindings, `@` mutable bindings, `_`, Boolean and numeric
literals, tuples, named record fields, and qualified enum variants. The parser
recognizes string literals in patterns, but type checking rejects them because
byte slices have no pattern equality operation. Every record field appears explicitly;
an ignored field uses `_`. A declaration accepts only an irrefutable pattern.
Discarding an owned component invokes its checked cleanup.

An owned match operand follows ordinary value rules; `match (move result)` consumes
an existing noncopyable result, and a by-value `let` pattern uses `move` in the
same way. Patterns bind its transferred components. `match (&result)` instead
binds shared component references; `match (&mut result)` binds exclusive component
references. Their targets use explicit dereference. When matching by value, a
payload that is already a reference keeps its reference type. Every extraction
still checks movement, lenders, and cleanup.

## 7. Branches and Loops

```text
let value = match (move result) {
    Result::Ok(value) => value,
    Result::Err(error) => {
        report(move error);
        0
    },
};

let @total: i64 = 0;
for (index in 0..10) {
    if (index == 3) { continue; }
    total += index;
}
while (total < 100) {
    total += 1;
}
```

`if (condition) { ... } else { ... }` and `match (value) { ... }` are expressions.
All continuing branches must produce one common type. An `if` without `else`
produces `void` and requires a `void` continuing body. `else if` nests another
`if`. Parentheses make the condition's boundary explicit beside record literals.

A match evaluates its operand once. Arms use `pattern => expression`, separated
by commas. Matching must be exhaustive and has no fallthrough. Exhaustiveness is
structural and recursive: enum and Boolean variants, tuple components, and
literal subpatterns are considered together, and a payload literal such as
`Option::Some(5)` covers only that value. Enum and Boolean patterns can establish
exhaustiveness; integer cases require `_`, and a refutable payload pattern needs
a wildcard or the remaining finite cases. Unreachable arms are errors. There are
no pattern guards, alternative patterns, or range patterns in the PoC. A return
tag also selects its associated environment state; later mutations update that
state rather than preserving an old snapshot.

`while (condition)` checks a Boolean condition before each iteration.
`for (pattern in source)` evaluates its source once and requires an irrefutable
item pattern. A range `a..b` is half-open, with step one and matching integer bound
types; `a >= b` produces no items. There is no C-style or inclusive-range loop.

| Source | Iteration behavior |
| --- | --- |
| `a..b` | Produce integer values of the bound type. |
| A shared array or sequence reference | Lend shared element references. |
| An exclusive array or sequence reference | Lend exclusive element references. |
| An owned `Array<T>` | Transfer each element once; use `move` for an existing owner. |
| An exclusive generator or custom iterator reference | Call the prelude operation `next`, bind the payload of each `Some`, and stop at the first `None`. |

Borrowed iteration keeps its source storage valid. Each item loan must end before
the next iteration. Owned items can transfer outward. Use consuming partition
operations to accumulate independent exclusive views.

On early exit, a consuming loop must be able to drop the unvisited elements.
For example, a loop over `Array<Task<R>>` must account for each handle. A
`break`, `return` or `?` that could leave a handle unjoined fails the check.
To inspect errors after all children finish, call
[`join_all`](../std/task/README.md#join_all) and iterate over the results.

`break;` and `continue;` target the nearest loop. They have no labels or result
values. Each iteration is a scope, and every exit performs required cleanup.
Loops produce `void`. A generator loop's early exit ends its current yielded loan;
it does not imply generator completion or internal-loan cleanup.

## 8. Errors, Vacancies, and Early Return

```text
fn add_text(total: &mut i64, text: &[u8]) -> Result<void, ParseError> {
    let value = parse_i64(text)?;
    *total += value;
    Result::Ok(())
}

fn update_vacant<T, E>(
    vacant slot: &mut T,
    @transform: fn(T) -> Result<T, E>,
) -> Result<void, E> {
    let old = move *slot;
    match (transform(move old)) {
        Result::Ok(value) => {
            *slot = move value;
            Result::Ok(())
        },
        Result::Err(error) => Result::Err(move error),
    }
}
```

`?` evaluates a `Result<T, E>` once. It extracts `Ok` or returns `Err` from the
nearest function or closure after normal cleanup. The enclosing result must be
`Result<U, E>` with the same error type. There is no implicit error conversion
or `Option` propagation. Use `(move result)?` for an existing noncopyable result.

`vacant name: &mut T` is allowed only on a `Result`-returning callable. Entry and
`Ok` require a fully initialized target; `Err` may leave vacancies described by
the summary. The caller must opt in with `vacant reference_expression`:

```text
update_vacant(vacant &mut state.data, move transform)?;
```

`vacant` is parameter-contract metadata, not a reference constructor or a new
reference type. Callable types retain it, as in `fn(vacant &mut T) -> Result<void, E>`.
It cannot silently weaken an ordinary parameter contract.

If a function receives `self: &mut State`, forwarding
`vacant &mut (*self).data` does not permit that function to return with `self`
partly vacant. Its own outgoing contract still requires the whole active value
to be initialized. An explicit match can restore the field on `Err`; `?` performs
no repair. Ignoring the result of a vacancy-permitting call loses the associated
initialization guarantee.

Recoverable failures use `Result`. `abort() -> never` terminates the process
without language cleanup. There are no exceptions, panic, or stack unwinding.
Abort and divergence have no return obligation, but every executed prefix must
still pass the resource checks. Automatic cleanup cannot return a recoverable error.

## 9. Closures and Environment Initialization

A closure has parameters, environment initializers, and a body:

```text
|parameters| [with (capture_initializers)] body
```

The brackets above mean optional syntax. A zero-parameter closure starts with
`||`. The parameter list permits a trailing comma. The body is an expression or
block. Parameter types can be omitted when an expected callable type supplies
them. Otherwise they must be written. The result type comes from that context or
from the body's returns and final expression. This is local inference; named
function signatures remain explicit.

```text
let offset = 10;
let add = |value: i64| value + offset;

let callback = |value: i64| with (
    config = move config,
    total = &mut total,
    factor = factor,
) {
    inspect(&config);
    *total += value * factor;
};
drop callback;

visit_all(
    &values[..],
    |item: &i64| with (total = &mut total) {
        *total += *item;
    },
);
```

Each explicit capture is `name = expression`, optionally with a postfix type
annotation before `=`. It initializes one environment field using ordinary value
rules. The expression can construct a value, call a function, move an owner, or
create a reference. References require no intermediate binding or special capture
mode. A closure has no whole-environment `move` modifier.

Capture initialization follows these rules:

1. Resolve explicit initializer expressions in the enclosing scope and evaluate
   them once, from left to right, when the closure is created. Capture names are
   visible only in the body, not in other initializers.
2. For each remaining free local used by the body, add `name = name` in order of
   first resolved use. This is ordinary value initialization. A copyable source
   works; a noncopyable source needs an explicit initializer using move or borrow.
   An implicit capture is therefore a value snapshot (copy or move) taken at
   creation, not a hidden shared reference to the source local.
3. An explicit name overrides that body's implicit capture. Duplicate capture
   names or a collision with a parameter name are errors. Top-level declarations
   need no capture. Nested closures use the same lexical resolution rules.
4. Store the resulting values and dependencies in the environment. An explicitly
   initialized but unused field still exists and receives normal cleanup.

Thus `|value: i64| value + offset` has the same capture as
`|value: i64| with (offset = offset) value + offset`. A shared reference can be
captured by ordinary copying. An existing exclusive reference can be moved into
a field or reborrowed under its permissions.

Initializer effects belong to the enclosing computation. A `?` in an initializer
propagates from that computation; a `?` in the body propagates from the closure.
If initialization exits early, already initialized fields receive normal cleanup.
A body is not executed during closure creation.

```text
let consume_later = || with (resource = move resource) {
    consume(move resource)
};

let @next = || with (count = 0) {
    count += 1;
    count
};
```

The first move into `consume_later` happens at creation. The move in its body
happens at invocation. Each invocation applies the inferred environment transition;
a consumed capture can prevent a later call. Updating an owned environment field,
as in `next`, requires mutable control of the closure, so the binding that is
called must be mutable (`let @next`, not `let next`). Using a stored exclusive
reference requires control of that capability, even if the descriptor is unchanged.
Sharing the closure cannot manufacture or duplicate this authority.

A callable shape does not promise repeatability or infer a separate closure-kind
hierarchy. Calls, movement, copying, and destruction use the environment's ordinary
capability state. Capture initialization does not rebase references when another
capture moves their lender. Returning a closure also checks every captured lender.

The compiler lowers creation to an environment aggregate construction and keeps
a body reference. Captures, returned closures, and inline callback arguments use
that same representation and the same summary rules.

## 10. Lending Generators

```text
gen scratch_mut() -> &mut u8 {
    let @scratch: [u8; 4] = [0, 0, 0, 0];
    let saved = &mut scratch;
    for (index in 0..4) {
        yield &mut (*saved)[index];
    }
}

fn inspect_generator() -> void {
    let @g = scratch_mut();
    match (next(&mut g)) {
        Option::Some(item) => { *item = 7; },
        Option::None => { return; },
    }
    drop g;
}
```

`gen name(parameters) -> Y { ... }` declares a generator with yielded type `Y`.
Calling it constructs a distinct compiler-generated frame instance; execution
starts at resume. Resume and movement are refined per suspension state, and two
frames from the same generator body remain independent. `yield expression;` uses
ordinary value rules, including `yield move value;` and reference expressions.
`return;` or normal body completion ends the generator. There is no separate
completion payload in the PoC.

`Frame<name>` names the constructor's result type. Include the generator's
type arguments inside the frame argument, as in `Frame<once<i64>>`.
The prelude declares `next` with an exclusive receiver and the selector
`.next`. Each frame implements `Iterator<Y>` for its declared yield type.
An ordinary struct can implement the same operation. Only the frame
implementation lowers to MIR `GeneratorResume`.

`next(&mut frame)` and `frame.next()` return `Option<Y>`. The frame summary records retained loans and
variant-conditioned frame changes. A yielded loan must end before conflicting
re-entry. The state machine defines the active fields, initialization, internal
loans, and cleanup for each suspension position.

Ending the example's `Some` arm ends the outward loan. A saved reference into
frame storage is a self-borrow: it can prevent inline relocation while that
state is suspended, even after the yielded item ends. Loans that target only
caller-owned storage do not pin an inline frame, so such a frame may move
between yields even while its yielded item is still live. A yielded reference
into frame storage pins the frame only while that item survives. A `Box` handle
move relocates only the handle and leaves the payload address unchanged;
unboxing relocates the payload and follows the payload's address requirements.
Frames stored in arrays keep per-element state: resuming one element does not
advance a sibling, and pushing a sibling is allowed while it does not relocate a
suspended self-borrowing frame. Growing an array that would relocate such a frame
is rejected. `drop g;` runs in-place cleanup. Completion permits movement only
when the resulting state has no remaining address requirement. The frame can be
wrapped or passed through generic parameters like other values. A generator can
yield explicit `Result` values, but cannot use `?` in its body because it has no
error-return variant.

## 11. Prelude and a Resource Loop

The minimum prelude supplies array construction, length, insertion, removal,
clearing, checked access, boxing, unboxing, replacement, partition, and compatible
recombination. Section 12 also requires dense matrices, row views, and checked row
layout conversion. Prelude operations have checked bodies or explicit contracts;
`partition_rows` must have a checked ordinary body. These operations add no
statement forms. Calls refer to the operation by its declared function name.

Representative prelude signatures are:

```text
fn array<T>() -> Array<T>;
fn len<T>(view: &[T]) -> usize;
fn push<T>(array: &mut Array<T>, item: T) -> void;
fn split_at<T>(whole: &mut [T], index: usize) -> (&mut [T], &mut [T]);
fn parse_i64(text: &[u8]) -> Result<i64, ParseError>;
fn abort() -> never;
```

These signatures bind compiler operations. Import [`/fmt`](../std/fmt/README.md)
to write a line with `@(fmt::println)`. Use [`/fmt/raw`](../std/fmt/README.md#raw-standard-output)
when the output must contain exactly the supplied bytes. Its `write_bytes`
function takes a shared slice. Pass `&buffer[..]` for an array.

Allocation failure, invalid indices and invalid partition bounds abort the program.
Indices accept integer values and check sign and range. Explicit function
parameters require their declared numeric types. Fallible library alternatives
return `Option` or `Result`. `parse_i64` reads the supplied byte view, including a
shared `&[u8]`, an `Array<u8>`, an inline `[u8; N]` or a bounded subslice. `len` observes
only the sequence length, so `len(&array[..])` is allowed on an array with a
moved element hole. Split and recombination contracts retain lenders and
establish only justified separation, provenance, and coverage. The two
`split_at` outputs are disjoint, so a shared reborrow of each half (`&*left`,
`&*right`) can be used or printed independently; each shared reborrow ends with
its use or scope.

```text
fn single_bytes(input: &mut [u8]) -> Array<&mut [u8]> {
    let @remaining = move input;
    let @parts = array::<&mut [u8]>();
    while (len(&*remaining) != 0) {
        let (head, tail) = split_at(move remaining, 1);
        remaining = move tail;
        push(&mut parts, move head);
    }
    move parts
}
```

The checker must derive this loop's permissions and separation from the operation
summaries and family rules. Each iteration reuses the fixed abstract roles.

### Task operations

Use [`spawn` and `join`](../std/prelude/builtins/README.md#tasks-and-cancellation)
to collect one result per child. Move handles into an `Array<Task<R>>` to collect
results in batches. Each child can own a different set of captures.

Use [`task_group`](../std/prelude/builtins/README.md#task_group) for children
that return `void`. Pass an exclusive group borrow to `spawn_in` for each child.
Move the group to `join_group` to wait for the remaining children. The library
function [`scope`](../std/task/README.md#scope) pairs group creation with the
wait on every normal return path, including an error. See the
[completion and borrowing rules](semantics.md#611-task-operations).

## 12. Programmable Matrix Views

Programmable row routing is a required PoC acceptance case. It must exercise
ordinary function summaries, family separation, coverage, and access through
noncontiguous views. The resource contracts are defined in Sections 6.5-6.6 and
11.4 of [the semantic design](semantics.md).

### 12.1 Input and Routing

The initial input is a dense row-major `Matrix<T>` with runtime row and column
counts in one owned allocation. Construction checks dimensions and allocation
size. Rows have disjoint element footprints. `RowView<T>` holds a row permission
group and its layout. Both types are prelude types and require no new syntax.

For a mutable `matrix: Matrix<i64>` with at least two rows and one column:

```text
enum RowGroup {
    A,
    B,
}

let (@a, @b) = partition_rows(
    &mut matrix,
    |row: usize| {
        if (row % 2 == 0) { RowGroup::A } else { RowGroup::B }
    },
);

{
    let x = element_mut(&mut a, 0, 0);
    let y = element_mut(&mut b, 0, 0);
    *x = 1;
    *y = 2;
}
```

Implement `partition_rows` as ordinary library code. Enumerate rows in source
order, call the classifier once per row, and transfer each row permission into
exactly one output group. Record the decisions. Groups preserve source row order;
matrix elements stay in their original storage. Both outputs retain their source
dependencies. The compiler must derive the function summary from its body without
recognizing the function name or granting facts for particular classifier bodies.

The classifier has shape `fn(usize) -> RowGroup`. It can update captured state
when its inferred summary permits every required invocation. A callback that
consumes a required capture cannot be called again without restoring that state.
Abort or divergence produces no completed partition. Later indexing must not
rerun the classifier to reconstruct membership.

At each loop boundary, maintain the exact partition:

$$
I = A \uplus B \uplus R.
$$

`I` is the concrete source row domain, `A` and `B` are output groups, and `R` is
the remaining input. The union is disjoint. The row iterator's exhaustion result
establishes that `R` is empty. The checker uses fixed family roles and a selected
row role, independent of the runtime row count. It must retain separation and
coverage across both routing branches and the loop backedge.

### 12.2 Checked Layout Conversion

The PoC supports an explicit row-index table and a compact row-stride descriptor:

```text
struct RowLayout {
    first: usize;
    count: usize;
    step: usize;
}
```

Logical row `k` maps to source row `first + k * step`. Columns remain contiguous.
Require a positive step. For `m` source rows, the example groups can use
`(first, count, step)` values `(0, m / 2 + m % 2, 2)` and `(1, m / 2, 2)`.
An empty group maps no rows and cannot produce an element access.

A generic checked conversion consumes a view and validates a candidate layout
against the held permission group. Check source identity, bounds, arithmetic,
membership, absence of duplicate members, complete coverage, and row order.
Return `Result<RowView<T>, (RowView<T>, LayoutError)>`: success transfers the same
permission package to the new representation; failure returns the original view
with the error. Validation uses checked arithmetic and reports overflow as a
layout error. It does not use ordinary overflowing arithmetic that aborts.

Construction may use a temporary index table and linear-time validation. A
successful compact conversion must release the table once the validated descriptor
fully represents membership. Groups without a row-stride representation retain
their index tables. Changing the representation does not copy matrix elements.
Validated layout data stays bound to its source and permission package. A layout
change requires another validation before access can use the changed data.

The trusted contracts cover generic member selection, permission transfer, layout
validation, and checked projection. Define their behavior in the concrete resource
semantics. Each new classifier must work through those same contracts. An intrinsic
for each routing pattern does not satisfy this acceptance case.

### 12.3 Access and Recombination

`element_mut` checks logical bounds and projects only a member authorized by the
view. References from distinct output groups can coexist because the groups are
separate. Ordinary exclusive borrowing restricts further conflicting access
through the same view while a returned reference survives. Two different numeric
indices alone do not establish independent permissions; concurrent live element
loans within one group require a valid member extraction or partition operation.

Source storage must remain valid while a view or its child loans require it.
Recombination consumes both complete output groups after conflicting child loans
end. It checks source identity, coverage, compatible permissions, and layout, then
restores the original full view. It does not move the matrix owner or its elements.
The PoC only requires recombination of one partition's complete outputs.

### 12.4 Required Checks

| Case | Required result |
| --- | --- |
| Route even and odd rows in an ordinary function | Infer separation and coverage from its body. |
| Replace parity with a runtime lookup or stateful classifier | Use the same rules; retain decisions and use an index table when needed. |
| Convert both parity groups to row-stride views | Release their membership tables; retain source dependencies and permissions. |
| Hold and modify one element from each group | Accept; verify writes reach the expected source cells. |
| Access or destroy the source in conflict with surviving loans | Reject. |
| Transfer one row permission into both groups | Reject duplicate transfer. |
| Supply an out-of-range, overflowing, incomplete, or duplicate-member layout | Reject statically or return a layout error without losing the input view. |
| Use evidence from a different source instance, including the same allocation site | Reject or fail the checked operation; static origin equality is insufficient. |
| Recombine both complete outputs | Restore the original full view after checking permissions, coverage, source, and layout. |

Include empty groups, zero rows, zero columns, one row, and odd row counts. Run
accepted cases through the concrete resource semantics and check actual source
writes. Static acceptance alone does not validate the projection implementation.

## 13. Parser and PoC Boundaries

Declaration keywords identify items and bindings. Types occur after `:`, after
`->`, or inside explicitly delimited type arguments. Record expressions start
with a type path and `{`; control-flow inputs have parentheses. Closure parameter
pipes contain no initializer expressions; `with (...)` contains the capture
expressions. Prefix `||` starts an empty closure. Infix `||` denotes logical or.
These choices separate parsing from type and capability checking. Parsing accepts
a trailing comma in closure parameter lists and a semicolon after a block or
control-flow statement. Parsing uses a bounded recursion depth; exceeding it
produces a structured resource-limit diagnostic rather than a host stack failure.
Unknown constructor or record names are ordinary source unknown-name errors, and
user diagnostics use source names rather than compiler-internal identifiers.

The first implementation includes the syntax above, local inference, generic and
recursive summaries, first-class references, closures, and generated lending
frames. It also includes the matrix-routing acceptance case in Section 12. Every
function body is type-checked; the executable capability analysis is rooted at
`main`, so bodies unreachable from `main` do not receive capability summaries.
The implementation excludes inheritance, automatic interface derivation, raw
pointers, user-defined operator punctuation, token splicing, async syntax,
default arguments, variadics, and comprehensions. Receiver calls use the
explicit selector rules in Section 5. Callable annotations retain the known
body alternatives and their associated states in the checker.

Matrix support is limited to row routing, contiguous columns, index-table views,
and positive row-stride views. Arbitrary multidimensional layouts, automatic
compact representation of every classifier, and elimination of runtime checks are
outside this PoC. General merging of unrelated views is also outside its scope.

Parser tests should cover nested blocks, multiline lists, generic specialization
beside comparisons and shifts, record literals in conditions, pipe closures beside
Boolean operators, arbitrary capture initializers, and `as` beside prefix,
arithmetic, and shift operators. Numeric tests must cover integer range limits,
signed-to-unsigned failures, floating rounding, truncation, NaNs, infinities, and
intermediate checks in chained conversions. Reject nonnumeric conversion operands
and targets. Checker tests must cover
reference capture and escape, capture initialization versus invocation, ordinary
and vacancy-permitting error returns, recursive summaries, family loops, and
frame movement before suspension, during internal borrowing, and after cleanup.
Matrix checks must cover every case in Section 12.4.
