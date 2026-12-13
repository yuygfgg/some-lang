#define _POSIX_C_SOURCE 200809L
#include "calls.h"
#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

// Generated code owns cells. A vacant cell has no value to destroy.
// Growable aggregates keep stable child cells. Scalar arrays need only the
// low bits of each value. A projected scalar place is instruction-local, and
// a borrow copies its (backing, index) into the persistent reference.
enum kind {
    VACANT,
    SCALAR,
    ELEMENT,
    ELEMENT_REF,
    REFERENCE,
    SEQUENCE,
    SLICE,
    RANGE,
    MATRIX,
    ROWS,
    ATOMIC_CELL,
    SHARED,
    CLAIM,
    EXTERNAL,
    EMPTY_VARIANT
};
enum shape { TUPLE, INLINE, ARRAY, RECORD, VARIANT, BOX };
typedef struct chunk chunk;
typedef struct {
    size_t len, capacity;
    union {
        rt_cell **items;
        uint64_t *bits;
    };
    atomic_size_t refs;
    chunk *chunks;
    bool growable, packed;
} sequence;
typedef struct {
    sequence *seq;
    size_t start, len;
    // Literal views point directly into the module's constant data. They
    // have no sequence to retain and cannot be borrowed for writing.
    const unsigned char *literal;
} slice;
typedef struct {
    sequence *seq;
    size_t rows, cols;
} matrix;
typedef struct {
    matrix matrix;
    size_t len;
    size_t *indices;
} rowview;
typedef struct group group;
// Only slice loans need a runtime identity. Recombination observes whether a
// descendant still holds part of either input, even through an element borrow.
typedef struct loan {
    atomic_size_t refs, children;
    struct loan *parents[2];
    struct loan *release_next;
} loan;
struct rt_cell {
    enum kind kind;
    enum shape shape;
    int32_t tag;
    rt_hook hook;
    loan *provenance;
    union {
        uint64_t bits;
        struct {
            sequence *seq;
            size_t index;
            const unsigned char *literal;
        } element;
        rt_cell *ref;
        sequence *seq;
        slice slice;
        matrix matrix;
        rowview rows;
        _Atomic uint64_t *atomic;
        group *group;
        struct {
            void *ptr;
            const rt_ops *ops;
        } ext;
    } v;
};

struct chunk {
    chunk *next;
    rt_cell cells[];
};

struct group {
    atomic_size_t refs;
    atomic_bool claimed;
    rt_cell payload;
};

static int32_t opt_some, opt_none, result_ok, result_err, parse_invalid, layout_error,
    layout_incomplete;
static bool track_loans;
void rt_track_loans(void) { track_loans = true; }
void rt_variant_ids(int32_t some, int32_t none, int32_t ok, int32_t err, int32_t invalid,
                    int32_t mismatch, int32_t incomplete) {
    opt_some = some;
    opt_none = none;
    result_ok = ok;
    result_err = err;
    parse_invalid = invalid;
    layout_error = mismatch;
    layout_incomplete = incomplete;
}

static void *allocate(size_t n, size_t size) {
    if (size && n > SIZE_MAX / size)
        rt_abort("allocation size overflow");
    void *p = calloc(n ? n : 1, size);
    if (!p)
        rt_abort("allocation failed");
    return p;
}
rt_cell *rt_new(void) { return allocate(1, sizeof(rt_cell)); }
static loan *new_loan(loan *left, loan *right) {
    if (!track_loans)
        return NULL;
    loan *l = allocate(1, sizeof(*l));
    atomic_init(&l->refs, 1);
    atomic_init(&l->children, 0);
    l->parents[0] = left;
    l->parents[1] = right;
    for (size_t i = 0; i < 2; i++) {
        loan *p = l->parents[i];
        if (p) {
            atomic_fetch_add(&p->refs, 1);
            atomic_fetch_add(&p->children, 1);
        }
    }
    return l;
}
static loan *retain_loan(loan *l) {
    if (l)
        atomic_fetch_add(&l->refs, 1);
    return l;
}
static loan *merge_loans(loan *a, loan *b) {
    if (!a || !b || a == b)
        return retain_loan(a ? a : b);
    return new_loan(a, b);
}
static void release_loan(loan *l) {
    if (!l || atomic_fetch_sub(&l->refs, 1) != 1)
        return;
    // Repeated split and reborrow can produce a chain deeper than the C stack.
    while (l) {
        loan *next = l->release_next;
        for (size_t i = 0; i < 2; i++) {
            loan *p = l->parents[i];
            if (p) {
                atomic_fetch_sub(&p->children, 1);
                if (atomic_fetch_sub(&p->refs, 1) == 1) {
                    p->release_next = next;
                    next = p;
                }
            }
        }
        free(l);
        l = next;
    }
}
void rt_free(rt_cell *cell) {
    if (cell) {
        rt_drop(cell);
        free(cell);
    }
}
// Fixed slots share one allocation while each cell keeps a stable address.
static rt_cell **init_slots(void *storage, size_t count) {
    _Static_assert(_Alignof(rt_cell *) >= _Alignof(rt_cell), "misaligned slots");
    rt_cell **slots = storage;
    rt_cell *cells = (rt_cell *)(slots + count);
    for (size_t i = 0; i < count; ++i)
        slots[i] = &cells[i];
    return slots;
}
rt_cell **rt_new_slots(size_t count) {
    if (!count)
        return NULL;
    return init_slots(allocate(count, sizeof(rt_cell *) + sizeof(rt_cell)), count);
}
// Only the index moves on growth. Removed cells stay in the spare tail of
// the index, so a subsequent push can reuse them without allocating.
static void reserve(sequence *s, size_t n) {
    if (s->capacity >= n)
        return;
    size_t cap = s->capacity < SIZE_MAX / 2 ? s->capacity * 2 : n;
    if (cap < n)
        cap = n;
    size_t stride = s->packed ? sizeof(*s->bits) : sizeof(*s->items);
    if (cap > SIZE_MAX / stride)
        rt_abort("array capacity overflow");
    void *p = realloc(s->packed ? (void *)s->bits : (void *)s->items, cap * stride);
    if (!p)
        rt_abort("allocation failed");
    if (s->packed) {
        s->bits = p;
    } else {
        size_t added = cap - s->capacity;
        if (added > (SIZE_MAX - sizeof(chunk)) / sizeof(rt_cell))
            rt_abort("allocation size overflow");
        chunk *block = allocate(1, sizeof(chunk) + added * sizeof(rt_cell));
        block->next = s->chunks;
        s->chunks = block;
        s->items = p;
        for (size_t i = 0; i < added; ++i)
            s->items[s->capacity + i] = &block->cells[i];
    }
    s->capacity = cap;
}
static sequence *make_sequence(size_t n, bool growable, bool packed) {
    // Fixed values own the slot index and cells immediately after the header.
    size_t size = sizeof(sequence);
    if (!growable) {
        _Static_assert(_Alignof(sequence) >= _Alignof(rt_cell), "misaligned fixed fields");
        if (n > (SIZE_MAX - size) / (sizeof(rt_cell) + sizeof(rt_cell *)))
            rt_abort("allocation size overflow");
        size += n * (sizeof(rt_cell) + sizeof(rt_cell *));
    }
    sequence *s = allocate(1, size);
    atomic_init(&s->refs, 1);
    s->len = n;
    s->growable = growable;
    s->packed = packed;
    if (growable) {
        if (n)
            reserve(s, n);
    } else {
        s->capacity = n;
        s->items = init_slots(s + 1, n);
    }
    return s;
}
static void retain_sequence(sequence *s) {
    if (s)
        atomic_fetch_add(&s->refs, 1);
}
static void clean_cells(size_t count, rt_cell **cells, bool reverse);
static void release_sequence(sequence *s) {
    if (!s || atomic_fetch_sub(&s->refs, 1) != 1)
        return;
    if (s->packed) {
        free(s->bits);
    } else {
        clean_cells(s->len, s->items, false);
        if (s->growable)
            free(s->items);
        while (s->chunks) {
            chunk *block = s->chunks;
            s->chunks = block->next;
            free(block);
        }
    }
    free(s);
}
static bool full(const rt_cell *cell) {
    if (cell->kind == VACANT)
        return false;
    if (cell->kind == SEQUENCE && cell->shape != BOX && cell->shape != ARRAY)
        for (size_t i = 0; i < cell->v.seq->len; i++)
            if (!full(cell->v.seq->items[i]))
                return false;
    return true;
}
static void release_group(group *g) {
    if (atomic_fetch_sub(&g->refs, 1) == 1) {
        rt_drop(&g->payload);
        free(g);
    }
}
static __attribute__((noinline)) void drop_owned(rt_cell *c) {
    if (c->hook && full(c))
        c->hook(c);
    switch (c->kind) {
    case SEQUENCE:
        release_sequence(c->v.seq);
        break;
    case SLICE:
        release_sequence(c->v.slice.seq);
        break;
    case MATRIX:
        release_sequence(c->v.matrix.seq);
        break;
    case ROWS:
        release_sequence(c->v.rows.matrix.seq);
        free(c->v.rows.indices);
        break;
    case ATOMIC_CELL:
        free(c->v.atomic);
        break;
    case CLAIM:
        atomic_store(&c->v.group->claimed, false);
        release_group(c->v.group);
        break;
    case SHARED:
        release_group(c->v.group);
        break;
    case EXTERNAL:
        c->v.ext.ops->drop(c->v.ext.ptr);
        break;
    default:
        break;
    }
    release_loan(c->provenance);
    *c = (rt_cell){0};
}
void rt_drop(rt_cell *c) {
    // These cases cannot own a destructor, storage or a loan. Keep the
    // common check small enough to disappear on known-vacant stack slots.
    if (c->kind == VACANT || c->kind == ELEMENT)
        return;
    if (c->kind == SCALAR || c->kind == RANGE ||
        ((c->kind == REFERENCE || c->kind == ELEMENT_REF) && !c->provenance)) {
        c->kind = VACANT;
        return;
    }
    drop_owned(c);
}
// Fresh runtime values never target a projected scalar. Keep the vacant
// destination path visible to LLVM without pulling in general move logic.
static void install(rt_cell *dst, const rt_cell *value) {
    if (dst->kind != VACANT)
        rt_drop(dst);
    *dst = *value;
}
void rt_move(rt_cell *dst, rt_cell *src) {
    if (dst == src)
        return;
    if (src->kind == ELEMENT || dst->kind == ELEMENT) {
        rt_scalar(dst, rt_take_bits(src));
        return;
    }
    rt_cell incoming = *src;
    *src = (rt_cell){0};
    install(dst, &incoming);
}
void rt_copy(rt_cell *dst, rt_cell *src) {
    if (dst == src)
        return;
    if (src->kind == ELEMENT || dst->kind == ELEMENT) {
        rt_scalar(dst, rt_bits(src));
        return;
    }
    rt_cell copy = *src;
    retain_loan(copy.provenance);
    switch (src->kind) {
    case SCALAR:
    case REFERENCE:
    case ELEMENT_REF:
    case VACANT:
    case RANGE:
        break;
    case SLICE:
        retain_sequence(copy.v.slice.seq);
        break;
    case EXTERNAL:
        if (!src->v.ext.ops->clone)
            rt_abort("cannot copy an owned value");
        copy.v.ext.ptr = src->v.ext.ops->clone(src->v.ext.ptr);
        break;
    case EMPTY_VARIANT:
        if (src->hook)
            rt_abort("cannot copy an owned aggregate");
        break;
    case SEQUENCE:
        if (src->hook || src->shape == ARRAY || src->shape == BOX)
            rt_abort("cannot copy an owned aggregate");
        copy.v.seq = make_sequence(src->v.seq->len, false, false);
        for (size_t i = 0; i < copy.v.seq->len; i++)
            rt_copy(copy.v.seq->items[i], src->v.seq->items[i]);
        break;
    default:
        rt_abort("cannot copy an owned value");
    }
    install(dst, &copy);
}
void rt_ref(rt_cell *dst, rt_cell *target) {
    rt_cell value = {.kind = REFERENCE, .v.ref = target};
    install(dst, &value);
}
rt_cell *rt_unwrap_ref(rt_cell *cell) { return cell->kind == REFERENCE ? cell->v.ref : cell; }
rt_cell *rt_deref(rt_cell *cell, rt_cell *projection) {
    if (cell->kind == REFERENCE)
        return cell->v.ref;
    if (cell->kind == ELEMENT_REF) {
        *projection = (rt_cell){.kind = ELEMENT, .v.element = cell->v.element};
        return projection;
    }
    if (cell->kind == SLICE || cell->kind == RANGE)
        return cell;
    if (cell->kind == SEQUENCE && cell->shape == BOX)
        return cell->v.seq->items[0];
    rt_abort("invalid dereference");
}
void rt_agg(rt_cell *dst, int32_t kind, int32_t tag, uint64_t count, rt_hook hook) {
    rt_cell value = {
        .kind = SEQUENCE, .shape = kind, .tag = tag, .hook = hook};
    if (kind == VARIANT && !count)
        value.kind = EMPTY_VARIANT;
    else
        value.v.seq = make_sequence(count, kind == ARRAY, false);
    install(dst, &value);
}
uint64_t *rt_scalar_array(rt_cell *dst, uint64_t count) {
    sequence *s = make_sequence(count, true, true);
    rt_cell value = {.kind = SEQUENCE, .shape = ARRAY, .v.seq = s};
    install(dst, &value);
    return s->bits;
}
void rt_ensure(rt_cell *dst, int32_t kind, int32_t tag, uint64_t count, rt_hook hook) {
    if (dst->kind == VACANT)
        rt_agg(dst, kind, tag, count, hook);
}
rt_cell *rt_field(rt_cell *cell, uint64_t pos) {
    if (cell->kind != SEQUENCE || cell->v.seq->packed || pos >= cell->v.seq->len)
        rt_abort("invalid aggregate field");
    return cell->v.seq->items[pos];
}
int32_t rt_tag(rt_cell *cell) {
    if (cell->kind != EMPTY_VARIANT && (cell->kind != SEQUENCE || cell->shape != VARIANT))
        rt_abort("invalid enum tag");
    return cell->tag;
}
// The static type of a projected numeric place rules out owned payloads.
void rt_store_bits(rt_cell *dst, uint64_t bits) {
    if (dst->kind == ELEMENT || dst->kind == ELEMENT_REF) {
        if (!dst->v.element.seq)
            rt_abort("cannot modify a byte literal");
        dst->v.element.seq->bits[dst->v.element.index] = bits;
        return;
    }
    dst->kind = SCALAR;
    dst->v.bits = bits;
}
void rt_scalar(rt_cell *dst, uint64_t bits) {
    if (dst->kind != VACANT && dst->kind != SCALAR && dst->kind != ELEMENT)
        rt_drop(dst);
    rt_store_bits(dst, bits);
}
uint64_t rt_bits(rt_cell *cell) {
    if (cell->kind == ELEMENT || cell->kind == ELEMENT_REF) {
        size_t i = cell->v.element.index;
        return cell->v.element.seq ? cell->v.element.seq->bits[i] : cell->v.element.literal[i];
    }
    if (cell->kind != SCALAR)
        rt_abort("expected a scalar");
    return cell->v.bits;
}
void rt_clear_bits(rt_cell *cell) {
    // Array holes are statically checked. Packed elements own no resources
    // and, unlike inline fields, never participate in a parent's full() test.
    if (cell->kind != ELEMENT && cell->kind != ELEMENT_REF)
        cell->kind = VACANT;
}
uint64_t rt_take_bits(rt_cell *cell) {
    uint64_t bits = rt_bits(cell);
    rt_clear_bits(cell);
    return bits;
}
static slice view(rt_cell *c) {
    c = rt_unwrap_ref(c);
    if (c->kind == SLICE || c->kind == RANGE)
        return c->v.slice;
    if (c->kind == SEQUENCE && (c->shape == ARRAY || c->shape == INLINE))
        return (slice){c->v.seq, 0, c->v.seq->len, NULL};
    rt_abort("expected an array or slice");
}
static void put_slice(rt_cell *dst, const slice *s, loan *provenance) {
    rt_cell value = {.kind = SLICE, .provenance = provenance, .v.slice = *s};
    retain_sequence(s->seq);
    install(dst, &value);
}
static uint64_t slice_bits(const slice *s, size_t i) {
    if (!s->seq)
        return s->literal[s->start + i];
    return s->seq->packed ? s->seq->bits[s->start + i] : rt_bits(s->seq->items[s->start + i]);
}
uint8_t *rt_ffi_read_bytes(rt_cell *source, size_t *len) {
    slice s = view(source);
    *len = s.len;
    uint8_t *bytes = allocate(s.len ? s.len : 1, sizeof(*bytes));
    if (!s.seq) {
        memcpy(bytes, s.literal + s.start, s.len);
        return bytes;
    }
    for (size_t i = 0; i < s.len; ++i)
        bytes[i] = (uint8_t)slice_bits(&s, i);
    return bytes;
}
void rt_ffi_write_bytes(rt_cell *destination, const uint8_t *bytes) {
    slice s = view(destination);
    if (!s.seq)
        rt_abort("cannot modify a byte literal");
    for (size_t i = 0; i < s.len; ++i) {
        if (s.seq->packed)
            s.seq->bits[s.start + i] = bytes[i];
        else
            rt_scalar(s.seq->items[s.start + i], bytes[i]);
    }
}
uint64_t rt_ffi_callback(rt_cell *closure, size_t count, const uint64_t *bits, int has_result) {
    // The generated trampoline fixes count to its number of scalar parameters.
    enum { LOCAL_ARGS = 4 };
    rt_cell locals[LOCAL_ARGS];
    rt_cell *slots[LOCAL_ARGS];
    rt_cell **args = count <= LOCAL_ARGS ? slots : rt_new_slots(count);
    rt_cell result = {0};
    for (size_t i = 0; i < count; ++i) {
        if (args == slots) {
            locals[i] = (rt_cell){0};
            args[i] = &locals[i];
        }
        rt_scalar(args[i], bits[i]);
    }
    sl_call(&result, closure, args);
    uint64_t returned = has_result ? rt_bits(&result) : 0;
    rt_drop(&result);
    if (args != slots)
        free(args);
    return returned;
}
void prelude_ffi_is_null(rt_cell *dst, rt_cell *handle) {
    rt_scalar(dst, rt_bits(handle) == 0);
}
void rt_plain_ref(rt_cell *dst, rt_cell *target) {
    if (target->kind == ELEMENT)
        *dst = (rt_cell){.kind = ELEMENT_REF, .v.element = target->v.element};
    else
        *dst = (rt_cell){.kind = REFERENCE, .v.ref = target};
}
void rt_plain_slice(rt_cell *dst, rt_cell *target) {
    // The checker keeps the owner live during all accesses. With primitive
    // elements and no loan graph, ending the view has no observable effects.
    *dst = (rt_cell){.kind = RANGE, .v.slice = view(target)};
}
void rt_borrow(rt_cell *dst, rt_cell *target, rt_cell *parent, int32_t is_slice) {
    loan *p = parent ? parent->provenance : NULL;
    if (is_slice) {
        slice s = view(target);
        put_slice(dst, &s, new_loan(p, NULL));
    } else {
        rt_cell value;
        rt_plain_ref(&value, target);
        value.provenance = p ? new_loan(p, NULL) : NULL;
        install(dst, &value);
    }
}
rt_cell *rt_index(rt_cell *c, uint64_t i, rt_cell *projection) {
    slice s = view(c);
    if (i >= s.len)
        rt_abort("index out of bounds");
    if (s.seq && !s.seq->packed)
        return s.seq->items[s.start + i];
    *projection = (rt_cell){.kind = ELEMENT, .v.element = {s.seq, s.start + i, s.literal}};
    return projection;
}
void rt_slice(rt_cell *dst, rt_cell *source, uint64_t start, uint64_t end, int32_t end_present) {
    slice s = view(source);
    if (!end_present)
        end = s.len;
    if (start > end || end > s.len)
        rt_abort("slice out of bounds");
    // A projected place describes an address. Only Borrow acquires a loan.
    // This scratch slot only holds an unowned range during this instruction.
    *dst = (rt_cell){.kind = RANGE, .v.slice = {s.seq, s.start + start, end - start, s.literal}};
}
void rt_bytes(rt_cell *dst, const unsigned char *bytes, uint64_t len) {
    rt_cell value = {.kind = RANGE, .v.slice = {NULL, 0, len, bytes}};
    install(dst, &value);
}
void rt_external_set(rt_cell *dst, void *p, const rt_ops *ops) {
    rt_cell value = {.kind = EXTERNAL, .v.ext = {p, ops}};
    install(dst, &value);
}
void *rt_external_get(rt_cell *c, const rt_ops *ops) {
    if (c->kind != EXTERNAL || c->v.ext.ops != ops)
        rt_abort("invalid runtime handle");
    return c->v.ext.ptr;
}
void *rt_take_external(rt_cell *c, const rt_ops *ops) {
    void *p = rt_external_get(c, ops);
    *c = (rt_cell){0};
    return p;
}
void rt_opt(rt_cell *dst, rt_cell *item) {
    rt_agg(dst, VARIANT, item ? opt_some : opt_none, item ? 1 : 0, NULL);
    if (item)
        rt_move(rt_field(dst, 0), item);
}
static void result(rt_cell *dst, bool ok, rt_cell *payload) {
    rt_agg(dst, VARIANT, ok ? result_ok : result_err, 1, NULL);
    rt_move(rt_field(dst, 0), payload);
}

// A cleanup set must release the holder of a loan before the storage that it
// borrows. Traverse owned children only; a reference is a dependency edge.
typedef struct {
    const void **items;
    size_t len, capacity;
} addresses;
typedef struct {
    addresses owned, borrowed;
    bool scanning_groups;
} dependencies;
// A snapshot of an unclaimed payload excludes new claims until the walk ends.
// The lock never spans source code, and an existing claim skips the snapshot.
static pthread_mutex_t claim_gate = PTHREAD_MUTEX_INITIALIZER;
static bool contains(const addresses *set, const void *p) {
    for (size_t i = 0; i < set->len; i++)
        if (set->items[i] == p)
            return true;
    return false;
}
static void add_address(addresses *set, const void *p) {
    if (set->len == set->capacity) {
        size_t capacity = set->capacity ? 2 * set->capacity : 8;
        if (capacity < set->capacity || capacity > SIZE_MAX / sizeof(void *))
            rt_abort("cleanup capacity overflow");
        const void **items = realloc(set->items, capacity * sizeof(void *));
        if (!items)
            rt_abort("allocation failed");
        set->items = items;
        set->capacity = capacity;
    }
    set->items[set->len++] = p;
}
static void collect_dependencies(rt_cell *c, void *context) {
    dependencies *d = context;
    add_address(&d->owned, c);
    sequence *s = NULL;
    switch (c->kind) {
    case REFERENCE:
        add_address(&d->borrowed, c->v.ref);
        break;
    case ELEMENT_REF:
        if (c->v.element.seq)
            add_address(&d->borrowed, c->v.element.seq);
        break;
    case RANGE:
    case SLICE:
        if (c->v.slice.seq)
            add_address(&d->borrowed, c->v.slice.seq);
        break;
    case ROWS:
        add_address(&d->borrowed, c->v.rows.matrix.seq);
        break;
    case SEQUENCE:
        s = c->v.seq;
        break;
    case MATRIX:
        s = c->v.matrix.seq;
        break;
    case EXTERNAL:
        if (c->v.ext.ops->visit)
            c->v.ext.ops->visit(c->v.ext.ptr, collect_dependencies, d);
        break;
    case SHARED:
    case CLAIM: {
        group *g = c->v.group;
        if (contains(&d->owned, g))
            break;
        bool acquire = c->kind == SHARED && !d->scanning_groups;
        if (acquire) {
            pthread_mutex_lock(&claim_gate);
            d->scanning_groups = true;
        }
        if (c->kind == CLAIM || !atomic_load(&g->claimed)) {
            add_address(&d->owned, g);
            collect_dependencies(&g->payload, d);
        }
        if (acquire) {
            d->scanning_groups = false;
            pthread_mutex_unlock(&claim_gate);
        }
        break;
    }
    default:
        break;
    }
    if (s) {
        add_address(&d->owned, s);
        if (!s->packed)
            for (size_t i = 0; i < s->len; i++)
                collect_dependencies(s->items[i], d);
    }
}
static bool borrows(const dependencies *borrower, const dependencies *owner) {
    for (size_t i = 0; i < borrower->borrowed.len; i++)
        if (contains(&owner->owned, borrower->borrowed.items[i]))
            return true;
    return false;
}
// Dependency ordering can affect user code only when the cleanup region
// contains both observable destruction and a possible borrowing edge.
enum { OBSERVABLE = 1, BORROWED = 2, ORDERED = OBSERVABLE | BORROWED };
static unsigned cleanup_flags(rt_cell *c) {
    switch (c->kind) {
    case EXTERNAL:
    case SHARED:
    case CLAIM:
        return ORDERED; // Opaque or synchronized payloads require a snapshot.
    case REFERENCE:
    case ELEMENT_REF:
    case RANGE:
    case SLICE:
    case ROWS:
        return BORROWED;
    default:
        break;
    }
    unsigned flags = c->hook ? OBSERVABLE : 0;
    sequence *s = c->kind == SEQUENCE ? c->v.seq : c->kind == MATRIX ? c->v.matrix.seq : NULL;
    if (s && !s->packed) {
        for (size_t i = 0; i < s->len && flags != ORDERED; i++)
            flags |= cleanup_flags(s->items[i]);
    }
    return flags;
}
static void clean_cells(size_t count, rt_cell **cells, bool reverse) {
    if (count == 0)
        return;
    if (count == 1) {
        rt_drop(cells[0]);
        return;
    }
    unsigned flags = 0;
    for (size_t i = 0; i < count && flags != ORDERED; i++)
        flags |= cleanup_flags(cells[i]);
    if (flags != ORDERED) {
        for (size_t i = 0; i < count; i++)
            rt_drop(cells[reverse ? count - 1 - i : i]);
        return;
    }
    dependencies *deps = allocate(count, sizeof(*deps));
    bool *done = allocate(count, sizeof(*done));
    for (size_t i = 0; i < count; i++)
        collect_dependencies(cells[i], &deps[i]);
    for (size_t n = 0; n < count; n++) {
        size_t next = SIZE_MAX;
        for (size_t k = 0; k < count; k++) {
            size_t i = reverse ? count - k - 1 : k;
            if (done[i])
                continue;
            if (next == SIZE_MAX)
                next = i;
            bool borrowed = false;
            for (size_t j = 0; j < count && !borrowed; j++)
                borrowed = i != j && !done[j] && borrows(&deps[j], &deps[i]);
            if (!borrowed) {
                next = i;
                break;
            }
        }
        done[next] = true;
        rt_drop(cells[next]);
    }
    for (size_t i = 0; i < count; i++) {
        free(deps[i].owned.items);
        free(deps[i].borrowed.items);
    }
    free(done);
    free(deps);
}
void rt_cleanup(uint64_t count, rt_cell **cells) { clean_cells(count, cells, true); }
void rt_cleanup_components(uint64_t count, rt_cell **cells) { clean_cells(count, cells, false); }

static sequence *array_at(rt_cell *cell) {
    cell = rt_unwrap_ref(cell);
    if (cell->kind != SEQUENCE || cell->shape != ARRAY)
        rt_abort("expected an array");
    return cell->v.seq;
}
static group *group_at(rt_cell *cell, enum kind kind) {
    cell = rt_unwrap_ref(cell);
    if (cell->kind != kind)
        rt_abort("invalid shared package");
    return cell->v.group;
}
static rowview *rows_at(rt_cell *cell) {
    cell = rt_unwrap_ref(cell);
    if (cell->kind != ROWS)
        rt_abort("expected a row view");
    return &cell->v.rows;
}
static size_t *row_indices(size_t count, const size_t *indices) {
    size_t *list = allocate(count, sizeof(*list));
    if (indices)
        memcpy(list, indices, count * sizeof(*indices));
    else
        for (size_t i = 0; i < count; i++)
            list[i] = i;
    return list;
}
// The view owns one loan reference until its last derived view is released.
static void make_rows(rt_cell *dst, const matrix *m, const size_t *indices, size_t n, loan *source) {
    rt_cell value = {.kind = ROWS, .provenance = source, .v.rows = {*m, n, row_indices(n, indices)}};
    retain_sequence(m->seq);
    install(dst, &value);
}
static bool valid_stride(const rowview *v, uint64_t first, uint64_t count, uint64_t step,
                         int32_t *error) {
    *error = layout_error;
    uint64_t last, offset;
    if (!step ||
        (count && (__builtin_mul_overflow(count - 1, step, &offset) ||
                   __builtin_add_overflow(first, offset, &last) || last >= v->matrix.rows)))
        return false;
    if (count != v->len) {
        if (count < v->len)
            *error = layout_incomplete;
        return false;
    }
    for (size_t i = 0; i < count; i++) {
        if (first + i * step != v->indices[i])
            return false;
    }
    return true;
}
static void pair(rt_cell *dst, rt_cell *a, rt_cell *b) {
    rt_agg(dst, TUPLE, 0, 2, NULL);
    rt_move(rt_field(dst, 0), a);
    rt_move(rt_field(dst, 1), b);
}
void prelude_matrix_from_values(rt_cell *dst, rt_cell *row_count, rt_cell *column_count, rt_cell *values) {
    uint64_t rows = rt_bits(row_count), columns = rt_bits(column_count), size;
    sequence *s = array_at(values);
    if (__builtin_mul_overflow(rows, columns, &size) || size != s->len)
        rt_abort("matrix dimensions do not match the input length");
    retain_sequence(s);
    rt_cell value = {.kind = MATRIX, .v.matrix = {s, rows, columns}};
    install(dst, &value);
    rt_drop(values);
}

void prelude_matrix_rows(rt_cell *dst, rt_cell *source) {
    rt_cell *m = rt_unwrap_ref(source);
    if (m->kind != MATRIX)
        rt_abort("expected a matrix");
    make_rows(dst, &m->v.matrix, NULL, m->v.matrix.rows, retain_loan(source->provenance));
    rt_drop(source);
}

void prelude_row_count(rt_cell *dst, rt_cell *rows) {
    rt_scalar(dst, rows_at(rows)->len);
}

void prelude_column_count(rt_cell *dst, rt_cell *rows) {
    rt_scalar(dst, rows_at(rows)->matrix.cols);
}

void prelude_split_rows(rt_cell *dst, rt_cell *whole, rt_cell *index) {
    rowview *v = rows_at(whole);
    uint64_t at = rt_bits(index);
    if (at > v->len)
        rt_abort("row split out of bounds");
    rt_cell a = {0}, b = {0};
    make_rows(&a, &v->matrix, v->indices, at, retain_loan(whole->provenance));
    make_rows(&b, &v->matrix, v->indices + at, v->len - at, retain_loan(whole->provenance));
    pair(dst, &a, &b);
    rt_drop(whole);
}

void prelude_take_row(rt_cell *dst, rt_cell *remaining) {
    rowview *v = rows_at(remaining);
    if (!v->len) {
        rt_opt(dst, NULL);
        return;
    }
    rt_cell item = {0};
    make_rows(&item, &v->matrix, v->indices, 1, retain_loan(rt_unwrap_ref(remaining)->provenance));
    v->len--;
    memmove(v->indices, v->indices + 1, v->len * sizeof(*v->indices));
    rt_opt(dst, &item);
}

static void merge_rows(rt_cell *dst, rt_cell *first, rt_cell *second, bool append) {
    rowview *v = rows_at(first);
    rowview *w = rows_at(second);
    size_t n;
    if (w->matrix.seq != v->matrix.seq || __builtin_add_overflow(v->len, w->len, &n) ||
        n > v->matrix.rows)
        rt_abort("incompatible row views");
    bool *seen = allocate(v->matrix.rows, sizeof(*seen));
    size_t *ordered = allocate(n, sizeof(*ordered));
    for (size_t i = 0; i < n; i++) {
        size_t row = i < v->len ? v->indices[i] : w->indices[i - v->len];
        if (row >= v->matrix.rows || seen[row])
            rt_abort("overlapping row views");
        seen[row] = true;
        ordered[i] = row;
    }
    free(seen);
    rt_cell *target = rt_unwrap_ref(first);
    loan *source = merge_loans(target->provenance, second->provenance);
    if (append) {
        release_loan(target->provenance);
        target->provenance = source;
        free(v->indices);
        v->indices = ordered;
        v->len = n;
        rt_scalar(dst, 0);
    } else {
        free(ordered);
        if (n != v->matrix.rows)
            rt_abort("incomplete row coverage");
        make_rows(dst, &v->matrix, NULL, n, source);
        rt_drop(first);
    }
    rt_drop(second);
}

void prelude_append_rows(rt_cell *dst, rt_cell *target, rt_cell *rows) {
    merge_rows(dst, target, rows, true);
}

void prelude_recombine_rows(rt_cell *dst, rt_cell *left, rt_cell *right) {
    merge_rows(dst, left, right, false);
}

void prelude_try_row_layout(rt_cell *dst, rt_cell *rows, rt_cell *layout) {
    rowview *v = rows_at(rows);
    uint64_t first = rt_bits(rt_field(layout, 0));
    uint64_t count = rt_bits(rt_field(layout, 1));
    uint64_t step = rt_bits(rt_field(layout, 2));
    int32_t category;
    if (valid_stride(v, first, count, step, &category)) {
        result(dst, true, rows);
    } else {
        rt_cell error = {0}, restored = {0};
        rt_agg(&error, VARIANT, category, 0, NULL);
        pair(&restored, rows, &error);
        result(dst, false, &restored);
    }
}

void prelude_element_mut(rt_cell *dst, rt_cell *rows, rt_cell *row_index, rt_cell *column) {
    rowview *v = rows_at(rows);
    uint64_t row = rt_bits(row_index), col = rt_bits(column);
    if (row >= v->len || col >= v->matrix.cols)
        rt_abort("matrix index out of bounds");
    sequence *s = v->matrix.seq;
    size_t index = v->indices[row] * v->matrix.cols + col;
    if (s->packed) {
        rt_cell value = {.kind = ELEMENT_REF, .v.element = {s, index, NULL}};
        install(dst, &value);
    } else {
        rt_ref(dst, s->items[index]);
    }
    dst->provenance = merge_loans(rows->provenance, rt_unwrap_ref(rows)->provenance);
    rt_drop(rows);
}

static bool parse_integer(rt_cell *source, uint64_t *out) {
    slice text = view(source);
    size_t i = 0;
    bool negative = false;
    if (text.len) {
        uint64_t first = slice_bits(&text, 0);
        negative = first == '-';
        i = negative || first == '+';
    }
    if (i == text.len)
        return false;
    uint64_t value = 0, limit = (uint64_t)INT64_MAX + negative;
    for (; i < text.len; i++) {
        uint64_t digit = slice_bits(&text, i) - '0';
        if (digit > 9 || value > (limit - digit) / 10)
            return false;
        value = 10 * value + digit;
    }
    *out = negative ? 0 - value : value;
    return true;
}
void prelude_atomic(rt_cell *dst, rt_cell *initial) {
    rt_cell value = {.kind = ATOMIC_CELL, .v.atomic = allocate(1, sizeof(_Atomic uint64_t))};
    atomic_init(value.v.atomic, rt_bits(initial));
    install(dst, &value);
}

static _Atomic uint64_t *atomic_bits(rt_cell *source) {
    rt_cell *cell = rt_unwrap_ref(source);
    if (cell->kind != ATOMIC_CELL)
        rt_abort("expected an atomic cell");
    return cell->v.atomic;
}

void prelude_atomic_load(rt_cell *dst, rt_cell *cell) {
    _Atomic uint64_t *bits = atomic_bits(cell);
    rt_scalar(dst, atomic_load(bits));
}

void prelude_atomic_store(rt_cell *dst, rt_cell *cell, rt_cell *value) {
    _Atomic uint64_t *bits = atomic_bits(cell);
    atomic_store(bits, rt_bits(value));
    rt_scalar(dst, 0);
}

void prelude_atomic_exchange(rt_cell *dst, rt_cell *cell, rt_cell *value) {
    _Atomic uint64_t *bits = atomic_bits(cell);
    rt_scalar(dst, atomic_exchange(bits, rt_bits(value)));
}

void prelude_atomic_compare_exchange(rt_cell *dst, rt_cell *cell, rt_cell *expected, rt_cell *desired) {
    _Atomic uint64_t *bits = atomic_bits(cell);
    uint64_t prev = rt_bits(expected);
    bool matched = atomic_compare_exchange_strong(bits, &prev, rt_bits(desired));
    rt_cell value = {.kind = SCALAR, .v.bits = prev};
    result(dst, matched, &value);
}

static void atomic_update(rt_cell *dst, rt_cell *cell, rt_cell *amount, int32_t width, int32_t sign, bool add) {
    _Atomic uint64_t *bits = atomic_bits(cell);
    if (width == 0 || width > 64)
        rt_abort("invalid atomic integer width");
    uint64_t mask = UINT64_MAX >> (64 - width);
    uint64_t high = (uint64_t)1 << (width - 1);
    uint64_t delta = rt_bits(amount) & mask, old = atomic_load(bits);
    for (;;) {
        uint64_t lhs = old & mask;
        uint64_t next = (add ? lhs + delta : lhs - delta) & mask;
        bool overflow = sign ? (add ? (~(lhs ^ delta) & (lhs ^ next) & high) != 0
                                    : ((lhs ^ delta) & (lhs ^ next) & high) != 0)
                             : (add ? next < lhs : lhs < delta);
        if (overflow)
            rt_abort("atomic integer overflow");
        if (atomic_compare_exchange_weak(bits, &old, next))
            break;
    }
    rt_scalar(dst, old);
}

void prelude_atomic_fetch_add(rt_cell *dst, rt_cell *cell, rt_cell *amount, int32_t width, int32_t sign) {
    atomic_update(dst, cell, amount, width, sign, true);
}

void prelude_atomic_fetch_sub(rt_cell *dst, rt_cell *cell, rt_cell *amount, int32_t width, int32_t sign) {
    atomic_update(dst, cell, amount, width, sign, false);
}

void prelude_shared(rt_cell *dst, rt_cell *item) {
    group *g = allocate(1, sizeof(*g));
    atomic_init(&g->refs, 1);
    atomic_init(&g->claimed, false);
    rt_move(&g->payload, item);
    rt_cell value = {.kind = SHARED, .v.group = g};
    install(dst, &value);
}

void prelude_retain(rt_cell *dst, rt_cell *handle) {
    group *g = group_at(handle, SHARED);
    atomic_fetch_add(&g->refs, 1);
    rt_cell value = {.kind = SHARED, .v.group = g};
    install(dst, &value);
}

void prelude_try_claim(rt_cell *dst, rt_cell *handle) {
    group *g = group_at(handle, SHARED);
    bool expected = false;
    pthread_mutex_lock(&claim_gate);
    bool acquired = atomic_compare_exchange_strong(&g->claimed, &expected, true);
    pthread_mutex_unlock(&claim_gate);
    if (!acquired) {
        rt_opt(dst, NULL);
    } else {
        atomic_fetch_add(&g->refs, 1);
        rt_cell claim = {.kind = CLAIM, .v.group = g};
        rt_opt(dst, &claim);
    }
}

void prelude_claim_mut(rt_cell *dst, rt_cell *claim) {
    rt_ref(dst, &group_at(claim, CLAIM)->payload);
}

void prelude_release(rt_cell *dst, rt_cell *owner) {
    rt_drop(owner);
    rt_scalar(dst, 0);
}

void prelude_publish(rt_cell *dst, rt_cell *owner) {
    prelude_release(dst, owner);
}

void prelude_parse_i64(rt_cell *dst, rt_cell *text) {
    rt_cell value = {0};
    uint64_t number;
    bool ok = parse_integer(text, &number);
    if (ok)
        rt_scalar(&value, number);
    else
        rt_agg(&value, VARIANT, parse_invalid, 0, NULL);
    result(dst, ok, &value);
}

void prelude_array(rt_cell *dst) {
    rt_agg(dst, ARRAY, 0, 0, NULL);
}

uint64_t rt_len(rt_cell *source) { return view(source).len; }

static sequence *append_slot(rt_cell *array) {
    sequence *s = array_at(array);
    if (s->len == s->capacity) {
        if (s->len == SIZE_MAX)
            rt_abort("array capacity overflow");
        reserve(s, s->len + 1);
    }
    return s;
}
void rt_push_bits(rt_cell *array, uint64_t bits) {
    sequence *s = append_slot(array);
    if (s->packed)
        s->bits[s->len++] = bits;
    else
        rt_scalar(s->items[s->len++], bits);
}
void prelude_push(rt_cell *dst, rt_cell *array, rt_cell *item_value) {
    sequence *s = append_slot(array);
    if (s->packed)
        s->bits[s->len++] = rt_take_bits(item_value);
    else
        rt_move(s->items[s->len++], item_value);
    rt_scalar(dst, 0);
}

void prelude_remove(rt_cell *dst, rt_cell *array, rt_cell *index) {
    sequence *s = array_at(array);
    uint64_t i = rt_bits(index);
    if (i >= s->len)
        rt_abort("array index out of bounds");
    if (s->packed) {
        rt_scalar(dst, s->bits[i]);
        memmove(s->bits + i, s->bits + i + 1, (--s->len - i) * sizeof(*s->bits));
    } else {
        rt_cell *item = s->items[i];
        rt_move(dst, item);
        memmove(s->items + i, s->items + i + 1, (--s->len - i) * sizeof(*s->items));
        s->items[s->len] = item;
    }
}

void prelude_clear(rt_cell *dst, rt_cell *array) {
    sequence *s = array_at(array);
    if (!s->packed)
        clean_cells(s->len, s->items, false);
    s->len = 0;
    rt_scalar(dst, 0);
}

void prelude_boxed(rt_cell *dst, rt_cell *payload) {
    rt_agg(dst, BOX, 0, 1, NULL);
    rt_move(rt_field(dst, 0), payload);
}

void prelude_unbox(rt_cell *dst, rt_cell *owner) {
    rt_move(dst, rt_field(owner, 0));
    rt_drop(owner);
}

void prelude_split_at(rt_cell *dst, rt_cell *whole, rt_cell *index) {
    slice s = view(whole);
    uint64_t i = rt_bits(index);
    if (i > s.len)
        rt_abort("slice split out of bounds");
    rt_cell a = {0}, b = {0};
    loan *parent = whole->provenance, *other = NULL;
    // Consuming the last holder makes this intermediate loan unobservable.
    if (parent && atomic_load(&parent->refs) == 1) {
        other = parent->parents[1];
        parent = parent->parents[0];
    }
    slice head = {s.seq, s.start, i, s.literal};
    slice tail = {s.seq, s.start + i, s.len - i, s.literal};
    if (whole->kind == RANGE && !track_loans) {
        a = (rt_cell){.kind = RANGE, .v.slice = head};
        b = (rt_cell){.kind = RANGE, .v.slice = tail};
    } else {
        put_slice(&a, &head, new_loan(parent, other));
        put_slice(&b, &tail, new_loan(parent, other));
    }
    pair(dst, &a, &b);
    rt_drop(whole);
}

void prelude_recombine_slices(rt_cell *dst, rt_cell *first, rt_cell *second) {
    slice a = view(first), b = view(second);
    loan *left = first->provenance, *right = second->provenance;
    bool ok = a.seq && a.seq == b.seq && a.start + a.len == b.start && left && right && left != right &&
              !atomic_load(&left->children) && !atomic_load(&right->children);
    rt_cell value = {0};
    if (ok) {
        if (atomic_load(&left->refs) == 1 && atomic_load(&right->refs) == 1 &&
            left->parents[0] == right->parents[0] && left->parents[1] == right->parents[1]) {
            right = left->parents[1];
            left = left->parents[0];
        }
        put_slice(&value, &(slice){a.seq, a.start, a.len + b.len, NULL}, new_loan(left, right));
        rt_drop(first);
        rt_drop(second);
    } else {
        pair(&value, first, second);
    }
    result(dst, ok, &value);
}
