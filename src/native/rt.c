#define _POSIX_C_SOURCE 200809L
#include "rt.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

// Layouts emitted by the compiler use the data model shared by the native targets.
_Static_assert(sizeof(void *) == 8 && sizeof(size_t) == 8, "unsupported native word size");
_Static_assert(sizeof(sl_type) == 32 && sizeof(sl_field) == 24, "invalid type descriptor");
_Static_assert(sizeof(sl_ref) == 16 && sizeof(sl_slice) == 32 && sizeof(sl_array) == 24,
               "invalid native view layout");
_Static_assert(sizeof(sl_strided) == 40 && sizeof(sl_lanes) == 48, "invalid strided view layout");

static uint32_t opt_some, opt_none, result_ok, result_err, parse_invalid, layout_error,
    layout_incomplete;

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

static void *with_payload(size_t header, size_t size) {
    if (size > SIZE_MAX - header)
        rt_abort("allocation size overflow");
    return allocate(1, header + size);
}

static void *at(void *base, size_t offset) {
    // A zero-length array need not have an allocation.
    return offset ? (unsigned char *)base + offset : base;
}

static void *referent(void *arg) { return ((sl_ref *)arg)->data; }

static void *handle(void *slot) {
    void *p;
    memcpy(&p, slot, sizeof(p));
    return p;
}

static void set_handle(void *slot, void *p) { memcpy(slot, &p, sizeof(p)); }

// Only programs that can observe slice recombination request loan identities.
// Each edge keeps the parent alive, even if its original owner was consumed.
typedef struct loan {
    atomic_size_t refs, children;
    struct loan *parents[2];
    struct loan *release_next;
} loan;

static loan *new_loan(loan *left, loan *right) {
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

void *rt_borrow_loan(void *parent, int32_t is_slice) {
    return (parent || is_slice) ? new_loan(parent, NULL) : NULL;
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

// Allocations behind opaque handles hold their concrete payload descriptor.
// In particular Box<T> and Box<Box<T>> can share generic code.
typedef struct {
    const sl_type *type;
    unsigned char payload[];
} box;

// Each Shared owns two units. The exclusive Claim owns the low bit.
// Acquiring or publishing a claim changes access and lifetime atomically.
enum { CLAIM_UNIT = 1, SHARED_UNIT = 2 };
typedef struct {
    atomic_size_t owners;
    const sl_type *type;
    unsigned char payload[];
} group;

typedef struct {
    sl_array values;
    size_t rows, cols;
} matrix;

typedef struct {
    size_t capacity;
    // Ordered tables prove separation from their endpoints. An unordered
    // table builds its membership bitmap on the first merge.
    uint8_t *members;
    bool ordered;
    size_t rows[];
} row_table;

// Without a table, start and step describe physical rows. With a table,
// start is the first live entry and step is one.
typedef struct {
    size_t start, len, step;
    row_table *table;
} row_layout;

typedef struct {
    matrix *owner;
    loan *source;
    row_layout layout;
} rowview;

_Static_assert(offsetof(box, payload) % 8 == 0 && offsetof(group, payload) % 8 == 0,
               "misaligned opaque payload");

void *rt_box_data(void *slot) {
    box *owner = handle(slot);
    if (!owner)
        rt_abort("invalid dereference");
    return owner->payload;
}

void rt_move(void *dst, void *src, const sl_type *type) {
    if (dst == src)
        return;
    memcpy(dst, src, type->size);
    memset(src, 0, type->size);
}

static uint32_t discriminant(void *addr) {
    uint32_t tag;
    memcpy(&tag, addr, sizeof(tag));
    return tag;
}

// One layout pointer per buffer, preceding the contiguous elements. Building
// an array descriptor must stop at the handle: e.g. Branch<T> may contain
// Array<Branch<Array<T>>> without requiring infinitely many layouts.
typedef struct {
    const sl_type *element;
    _Alignas(8) unsigned char data[];
} buffer;

static buffer *backing(void *data) {
    return data ? (buffer *)((unsigned char *)data - offsetof(buffer, data)) : NULL;
}

void rt_free_buffer(void *data) {
    if (data) free(backing(data));
}

static const sl_type *element_type(const sl_array *a) {
    return a->data ? backing(a->data)->element : NULL;
}

// Shared traversal of records, active enum fields, contiguous elements, and
// heterogeneous cleanup roots. No temporary array is needed for aggregates.
typedef struct {
    size_t count;
    void *base;
    const sl_type *element;
    const sl_field *fields;
    uint32_t tag;
    void **roots;
    const sl_type **types;
} components;

static void describe(components *parts, void *addr, const sl_type *type) {
    *parts = (components){.count = type->count, .base = addr};
    switch (type->kind) {
    case SL_ARRAY: {
        sl_array *a = addr;
        parts->base = a->data;
        parts->count = a->len;
        parts->element = element_type(a);
        break;
    }
    case SL_INLINE:
        if (type->count)
            parts->element = type->fields[0].type;
        break;
    case SL_RECORD:
    case SL_INLINE_FRAME:
        parts->fields = type->fields;
        break;
    case SL_ENUM:
        parts->tag = discriminant(addr);
        parts->fields = type->fields;
        if (!parts->tag)
            parts->count = 0;
        break;
    }
}

static void *component(const components *parts, size_t i, const sl_type **type) {
    if (parts->element) {
        *type = parts->element;
        return at(parts->base, i * (*type)->size);
    }
    if (parts->roots) {
        *type = parts->types[i];
        return parts->roots[i];
    }
    const sl_field *field = &parts->fields[i];
    if (field->tag != parts->tag)
        return NULL;
    *type = field->type;
    return at(parts->base, field->offset);
}

static void copy_owned_fields(void *dst, void *src, const sl_type *type) {
    switch (type->kind) {
    case SL_SCALAR:
        break;
    case SL_REF:
        retain_loan(((sl_ref *)src)->loan);
        break;
    case SL_SLICE:
        retain_loan(((sl_slice *)src)->loan);
        break;
    case SL_CLOSURE:
        if (handle(src)) {
            set_handle(dst, NULL);
            sl_handle_copy(dst, src, type->kind);
        }
        break;
    case SL_RECORD:
    case SL_ENUM:
    case SL_INLINE: {
        if (type->hook)
            rt_abort("cannot copy an owned aggregate");
        components parts;
        describe(&parts, src, type);
        if (parts.element && parts.element->trivial)
            break;
        for (size_t i = 0; i < parts.count; i++) {
            const sl_type *child;
            void *field = component(&parts, i, &child);
            if (field && !child->trivial) {
                size_t offset = (unsigned char *)field - (unsigned char *)src;
                copy_owned_fields(at(dst, offset), field, child);
            }
        }
        break;
    }
    default:
        rt_abort("cannot copy an owned value");
    }
}

void rt_copy(void *dst, void *src, const sl_type *type) {
    if (dst == src)
        return;
    memcpy(dst, src, type->size);
    copy_owned_fields(dst, src, type);
}

// Observable destruction must end a holder before the region it borrows.
// A single range describes an entire contiguous aggregate allocation.
typedef struct {
    uintptr_t start;
    size_t size;
} region;

typedef struct {
    region *items;
    size_t len, capacity;
} regions;

typedef struct {
    regions owned, borrowed;
    bool scanning_groups, done;
} dependencies;

static bool contains(const regions *set, uintptr_t addr) {
    for (size_t i = 0; i < set->len; i++) {
        const region *r = &set->items[i];
        if (addr - r->start < r->size)
            return true;
    }
    return false;
}

static void add_region(regions *set, const void *start, size_t size) {
    if (!start || !size)
        return;
    if (set->len == set->capacity) {
        size_t cap = set->capacity ? 2 * set->capacity : 4;
        if (cap < set->capacity || cap > SIZE_MAX / sizeof(region))
            rt_abort("cleanup capacity overflow");
        region *items = realloc(set->items, cap * sizeof(region));
        if (!items)
            rt_abort("allocation failed");
        set->items = items;
        set->capacity = cap;
    }
    set->items[set->len++] = (region){(uintptr_t)start, size};
}

// A snapshot of an unclaimed payload excludes new claims until the walk ends.
// The lock never spans source code, and an existing claim skips the snapshot.
static pthread_mutex_t claim_gate = PTHREAD_MUTEX_INITIALIZER;

static void collect_children(void *addr, const sl_type *type, dependencies *d);

static void collect_dependencies(void *addr, const sl_type *type, void *context) {
    dependencies *d = context;
    add_region(&d->owned, addr, type->size);
    collect_children(addr, type, d);
}

static void collect_parts(const components *parts, dependencies *d) {
    if (parts->element && parts->element->trivial)
        return;
    for (size_t i = 0; i < parts->count; i++) {
        const sl_type *child;
        void *field = component(parts, i, &child);
        if (field && !child->trivial)
            collect_children(field, child, d);
    }
}

static void collect_children(void *addr, const sl_type *type, dependencies *d) {
    switch (type->kind) {
    case SL_REF:
        add_region(&d->borrowed, referent(addr), 1);
        break;
    case SL_SLICE:
        add_region(&d->borrowed, ((sl_slice *)addr)->origin, 1);
        break;
    case SL_ROWS: {
        rowview *v = handle(addr);
        if (v)
            add_region(&d->borrowed, v->owner, 1);
        break;
    }
    case SL_RECORD:
    case SL_INLINE_FRAME:
    case SL_ENUM:
    case SL_INLINE:
    case SL_ARRAY: {
        components parts;
        describe(&parts, addr, type);
        if (type->kind == SL_ARRAY && parts.count)
            add_region(&d->owned, parts.base, parts.count * parts.element->size);
        collect_parts(&parts, d);
        break;
    }
    case SL_MATRIX: {
        matrix *m = handle(addr);
        if (m) {
            add_region(&d->owned, m, sizeof(*m));
            if (!m->values.len) break;
            components parts = {.count = m->values.len, .base = m->values.data,
                                .element = element_type(&m->values)};
            add_region(&d->owned, parts.base, parts.count * parts.element->size);
            collect_parts(&parts, d);
        }
        break;
    }
    case SL_BOX: {
        box *b = handle(addr);
        if (b)
            collect_dependencies(b->payload, b->type, d);
        break;
    }
    case SL_CLOSURE:
    case SL_GENERATOR:
    case SL_TASK:
        if (handle(addr))
            sl_handle_visit(addr, type->kind, collect_dependencies, d);
        break;
    case SL_SHARED:
    case SL_CLAIM: {
        group *g = handle(addr);
        // Only a claim can lend the payload. A shared handle with no
        // outgoing loans or hooks adds no cleanup edges.
        if (!g || (type->kind == SL_SHARED && g->type->independent)
            || contains(&d->owned, (uintptr_t)g))
            break;
        bool acquire = type->kind == SL_SHARED && !d->scanning_groups;
        if (acquire) {
            pthread_mutex_lock(&claim_gate);
            d->scanning_groups = true;
        }
        if (type->kind == SL_CLAIM || !(atomic_load(&g->owners) & CLAIM_UNIT)) {
            add_region(&d->owned, g, sizeof(*g));
            collect_dependencies(g->payload, g->type, d);
        }
        if (acquire) {
            d->scanning_groups = false;
            pthread_mutex_unlock(&claim_gate);
        }
        break;
    }
    }
}

static bool borrows(const dependencies *borrower, const dependencies *owner) {
    for (size_t i = 0; i < borrower->borrowed.len; i++)
        if (contains(&owner->owned, borrower->borrowed.items[i].start))
            return true;
    return false;
}

// Only a region with both a possible borrowing edge and an observable
// destructor can need the dependency graph.
enum { OBSERVABLE = 1, BORROWED = 2, ORDERED = OBSERVABLE | BORROWED };
static unsigned cleanup_flags(void *addr, const sl_type *type);

static unsigned component_flags(const components *parts) {
    if (parts->element && parts->element->trivial)
        return 0;
    unsigned flags = 0;
    for (size_t i = 0; i < parts->count && flags != ORDERED; i++) {
        const sl_type *child;
        void *field = component(parts, i, &child);
        if (field && !child->trivial)
            flags |= cleanup_flags(field, child);
    }
    return flags;
}

static unsigned cleanup_flags(void *addr, const sl_type *type) {
    if (type->independent)
        return 0;
    switch (type->kind) {
    case SL_CLOSURE:
    case SL_GENERATOR:
    case SL_TASK:
    case SL_SHARED:
    case SL_CLAIM:
        return handle(addr) ? ORDERED : 0;
    case SL_REF:
    case SL_SLICE:
    case SL_ROWS:
        return BORROWED;
    case SL_RECORD:
    case SL_INLINE_FRAME:
    case SL_ENUM:
    case SL_INLINE:
    case SL_ARRAY: {
        components parts;
        describe(&parts, addr, type);
        return (type->hook ? OBSERVABLE : 0) | component_flags(&parts);
    }
    case SL_MATRIX: {
        matrix *m = handle(addr);
        if (!m)
            return 0;
        components parts = {.count = m->values.len, .base = m->values.data,
                            .element = element_type(&m->values)};
        return component_flags(&parts);
    }
    case SL_BOX: {
        box *b = handle(addr);
        return b ? cleanup_flags(b->payload, b->type) : 0;
    }
    default:
        return 0;
    }
}

static void drop_live(void *addr, const sl_type *type);
static void destroy_group(group *g);

// Publication releases the payload to the next claim. Only the last
// owner needs to acquire all prior releases before running cleanup.
static __attribute__((always_inline)) void release_group(group *g, size_t units) {
    if (atomic_fetch_sub_explicit(&g->owners, units, memory_order_release) == units) {
        atomic_thread_fence(memory_order_acquire);
        destroy_group(g);
    }
}

// Keep the vacancy test at the call site. After a move LLVM can remove
// both the cleanup and its stack gate. A first field write sets the live
// byte of every enclosing record with a hook, even for partial values.
__attribute__((always_inline)) void rt_drop(void *addr, const sl_type *type) {
    switch (type->kind) {
    case SL_INLINE_FRAME:
        return; // Inline frames cannot own cleanup work.
    case SL_RECORD:
        if (type->hook && !*(uint8_t *)addr) return;
        break;
    case SL_ENUM: {
        uint32_t tag = discriminant(addr);
        if (!tag) return;
        // With one field across all variants, only its tag owns a payload.
        // A user destructor must still run for a fieldless variant.
        if (!type->hook && type->count == 1 && type->fields[0].tag != tag) {
            memset(addr, 0, type->size);
            return;
        }
        break;
    }
    case SL_SCALAR:
    case SL_REF:
    case SL_SLICE:
    case SL_INLINE:
        break;
    case SL_SHARED:
    case SL_CLAIM: {
        group *g = handle(addr);
        if (g) {
            release_group(g, type->kind == SL_CLAIM ? CLAIM_UNIT : SHARED_UNIT);
            set_handle(addr, NULL);
        }
        return;
    }
    default:
        // Arrays start with their allocation pointer. Other handles are
        // one pointer wide. An empty array can still own its capacity.
        if (!handle(addr)) return;
    }
    drop_live(addr, type);
}

static void drop_component(const components *parts, size_t i) {
    const sl_type *child;
    void *field = component(parts, i, &child);
    if (field && !child->trivial)
        rt_drop(field, child);
}

static void drop_components(const components *parts, bool reverse) {
    size_t n = parts->count;
    if (!n || (parts->element && parts->element->trivial))
        return;
    if (n == 1 || component_flags(parts) != ORDERED) {
        for (size_t i = 0; i < n; i++)
            drop_component(parts, reverse ? n - 1 - i : i);
        return;
    }
    dependencies *deps = allocate(n, sizeof(*deps));
    bool has_borrows = false;
    for (size_t i = 0; i < n; i++) {
        const sl_type *child;
        void *field = component(parts, i, &child);
        if (field)
            collect_dependencies(field, child, &deps[i]);
        has_borrows |= deps[i].borrowed.len != 0;
    }
    for (size_t k = 0; k < n; k++) {
        size_t next = reverse ? n - 1 - k : k;
        if (has_borrows) {
            next = SIZE_MAX;
            for (size_t p = 0; p < n; p++) {
                size_t i = reverse ? n - 1 - p : p;
                if (deps[i].done)
                    continue;
                if (next == SIZE_MAX)
                    next = i;
                bool borrowed = false;
                for (size_t j = 0; j < n && !borrowed; j++)
                    borrowed = i != j && !deps[j].done && borrows(&deps[j], &deps[i]);
                if (!borrowed) {
                    next = i;
                    break;
                }
            }
        }
        deps[next].done = true;
        drop_component(parts, next);
    }
    for (size_t i = 0; i < n; i++) {
        free(deps[i].owned.items);
        free(deps[i].borrowed.items);
    }
    free(deps);
}

void rt_cleanup(size_t count, void **roots, const sl_type **types, int32_t reverse) {
    components parts = {.count = count, .roots = roots, .types = types};
    drop_components(&parts, reverse != 0);
}

static __attribute__((noinline)) void destroy_group(group *g) {
    rt_drop(g->payload, g->type);
    free(g);
}

static void free_row_table(row_table *table) {
    if (table) {
        free(table->members);
        free(table);
    }
}

static void release_rows(rowview *v) {
    release_loan(v->source);
    free_row_table(v->layout.table);
    free(v);
}

// Match the compiler's header calculation. Other types, including nested
// records with their own hooks and empty aggregates, occupy one flag.
static size_t leaf_count(const sl_type *type) {
    if (type->kind == SL_INLINE && type->count) {
        size_t count;
        if (__builtin_mul_overflow(leaf_count(type->fields[0].type), type->count, &count))
            rt_abort("initialization size overflow");
        return count;
    }
    if (type->kind == SL_RECORD && !type->hook && type->count) {
        size_t count = 0;
        for (size_t i = 0; i < type->count; i++)
            if (__builtin_add_overflow(count, leaf_count(type->fields[i].type), &count))
                rt_abort("initialization size overflow");
        return count;
    }
    return 1;
}

static bool record_initialized(const uint8_t *addr, const sl_type *type) {
    if (!addr[0])
        return false;
    if (type->count) {
        const sl_field *last = &type->fields[type->count - 1];
        size_t end;
        if (__builtin_add_overflow(last->flag, leaf_count(last->type), &end) || end > type->size)
            rt_abort("invalid initialization header");
        // All flag spans are adjacent. The first field might need padding
        // after them, so its payload offset is not a valid end marker.
        for (size_t i = 1; i < end; i++)
            if (!addr[i])
                return false;
    }
    return true;
}

static bool complete(void *addr, const sl_type *type) {
    switch (type->kind) {
    case SL_RECORD:
        if (type->hook && !record_initialized(addr, type))
            return false;
        break;
    case SL_ENUM:
        if (!discriminant(addr))
            return false;
        break;
    case SL_INLINE:
        break;
    case SL_SCALAR:
    case SL_ARRAY:
    case SL_SLICE:
    case SL_INLINE_FRAME:
        return true;
    default:
        return handle(addr) != NULL;
    }
    components parts;
    describe(&parts, addr, type);
    if (parts.element && parts.element->kind == SL_SCALAR)
        return true;
    for (size_t i = 0; i < parts.count; i++) {
        const sl_type *child;
        void *field = component(&parts, i, &child);
        if (!field)
            continue;
        if (child->kind != SL_SCALAR && !complete(field, child))
            return false;
    }
    return true;
}

static void clear_array(sl_array *array, const sl_type *element) {
    components parts = {.count = array->len, .base = array->data, .element = element};
    drop_components(&parts, false);
    array->len = 0;
}

static void drop_live(void *addr, const sl_type *type) {
    if (type->hook && complete(addr, type))
        type->hook(addr);
    switch (type->kind) {
    case SL_REF:
        release_loan(((sl_ref *)addr)->loan);
        break;
    case SL_SLICE:
        release_loan(((sl_slice *)addr)->loan);
        break;
    case SL_RECORD:
    case SL_ENUM:
    case SL_INLINE: {
        components parts;
        describe(&parts, addr, type);
        drop_components(&parts, false);
        break;
    }
    case SL_ARRAY: {
        sl_array *a = addr;
        clear_array(a, element_type(a));
        rt_free_buffer(a->data);
        break;
    }
    case SL_BOX: {
        box *b = handle(addr);
        rt_drop(b->payload, b->type);
        free(b);
        break;
    }
    case SL_CLOSURE:
    case SL_GENERATOR:
    case SL_TASK:
        sl_handle_drop(addr, type->kind);
        break;
    case SL_ATOMIC:
        free(handle(addr));
        break;
    case SL_MATRIX: {
        matrix *m = handle(addr);
        clear_array(&m->values, element_type(&m->values));
        rt_free_buffer(m->values.data);
        free(m);
        break;
    }
    case SL_ROWS:
        release_rows(handle(addr));
        break;
    }
    memset(addr, 0, type->size);
}

// Prelude variants carry either no payload or a single payload (which can
// itself be an aggregate). Their offsets depend on the concrete instantiation.
static const sl_field *variant_field(const sl_type *type, uint32_t tag) {
    for (uint32_t i = 0; i < type->count; ++i)
        if (type->fields[i].tag == tag)
            return &type->fields[i];
    rt_abort("invalid enum tag");
}

static void start_variant(void *dst, const sl_type *type, uint32_t tag) {
    memset(dst, 0, type->size);
    memcpy(dst, &tag, sizeof(tag));
}

static void *payload(void *dst, const sl_type *type, uint32_t tag) {
    start_variant(dst, type, tag);
    return at(dst, variant_field(type, tag)->offset);
}

void rt_opt(void *out, const sl_type *type, void *item) {
    if (item) {
        const sl_field *field = variant_field(type, opt_some);
        start_variant(out, type, opt_some);
        rt_move(at(out, field->offset), item, field->type);
    } else {
        start_variant(out, type, opt_none);
    }
}

static void reserve(sl_array *array, size_t capacity, const sl_type *element) {
    if (capacity > (SIZE_MAX - sizeof(buffer)) / element->size)
        rt_abort("array capacity overflow");
    buffer *p = realloc(backing(array->data), sizeof(buffer) + capacity * element->size);
    if (!p)
        rt_abort("allocation failed");
    p->element = element;
    array->data = p->data;
    array->capacity = capacity;
}

void rt_array_init(sl_array *dst, size_t len, const sl_type *element) {
    *dst = (sl_array){.len = len};
    if (len)
        reserve(dst, len, element);
}

// Keep allocation out of the loop that fills the available capacity.
static __attribute__((noinline)) void grow_array(sl_array *array, const sl_type *element,
                                                 size_t required) {
    // Match the capacity of repeated pushes with a single allocation.
    size_t cap = array->capacity ? array->capacity : 1;
    while (cap < required) {
        if (__builtin_mul_overflow(cap, 2, &cap))
            rt_abort("array capacity overflow");
    }
    reserve(array, cap, element);
}

void *rt_array_append(sl_array *array, const sl_type *element) {
    if (array->len == array->capacity)
        grow_array(array, element, array->len + 1);
    return at(array->data, element->size * array->len++);
}

void rt_append_bytes(sl_array *array, const sl_type *element, const uint8_t *src, size_t count) {
    if (!count) return;
    size_t len;
    if (__builtin_add_overflow(array->len, count, &len))
        rt_abort("array length overflow");
    if (len > array->capacity)
        grow_array(array, element, len);
    // The exclusive array borrow excludes a source view into its storage.
    memcpy(at(array->data, array->len), src, count);
    array->len = len;
}

// Keep a single register-only calling convention for all typed prelude calls.
#define INTRINSIC(name)                                                                          \
    void prelude_##name(void *dst, const sl_type *dst_ty __attribute__((unused)),                 \
                        const sl_type *item_ty __attribute__((unused)), void **args)

INTRINSIC(remove) {
    sl_array *a = referent(args[0]);
    size_t i = *(size_t *)args[1], stride = item_ty->size;
    if (i >= a->len)
        rt_abort("array index out of bounds");
    void *item = at(a->data, stride * i);
    memcpy(dst, item, stride);
    memmove(item, at(item, stride), (--a->len - i) * stride);
}

INTRINSIC(clear) {
    clear_array(referent(args[0]), item_ty);
    *(uint8_t *)dst = 0;
}

INTRINSIC(boxed) {
    box *b = with_payload(sizeof(*b), item_ty->size);
    b->type = item_ty;
    rt_move(b->payload, args[0], item_ty);
    set_handle(dst, b);
}

INTRINSIC(unbox) {
    box *b = handle(args[0]);
    memcpy(dst, b->payload, b->type->size);
    set_handle(args[0], NULL);
    free(b);
}

// The emitter calls this for tracked splits before releasing the source.
// Slices, strided views and lane sets share the sl_slice prefix.
void rt_split_loans(const sl_slice *source, void *dst, const sl_type *pair) {
    loan *parent = source->loan;
    if (!parent)
        return;
    sl_slice *left = at(dst, pair->fields[0].offset);
    sl_slice *right = at(dst, pair->fields[1].offset);
    loan *other = NULL;
    // Consuming the last holder makes this intermediate loan unobservable.
    if (atomic_load(&parent->refs) == 1) {
        other = parent->parents[1];
        parent = parent->parents[0];
    }
    left->loan = new_loan(parent, other);
    right->loan = new_loan(parent, other);
}

INTRINSIC(split_at) {
    sl_slice *s = args[0];
    size_t i = *(size_t *)args[1];
    if (i > s->len)
        rt_abort("slice split out of bounds");
    sl_slice *head = at(dst, dst_ty->fields[0].offset);
    sl_slice *tail = at(dst, dst_ty->fields[1].offset);
    *head = (sl_slice){s->data, i, s->origin, NULL};
    *tail = (sl_slice){at(s->data, i * item_ty->size), s->len - i, s->origin, NULL};
}

// A projection transfers the loan. Clear it before the caller drops the input.
static sl_slice take_slice(sl_slice *source) {
    sl_slice result = *source;
    source->loan = NULL;
    return result;
}

static size_t strided_count(size_t length, size_t step) {
    return length ? 1 + (length - 1) / step : 0;
}

// A valid logical element always lies in the original allocation. For an
// empty suffix use one past the last physical element. Multiplying the
// logical length by the stride could overflow or pass the allocation end.
static void *strided_at(const sl_strided *s, size_t index, size_t elem_size) {
    size_t offset = index && index == s->view.len ? (index - 1) * s->stride + 1
                                                   : index * s->stride;
    return at(s->view.data, offset * elem_size);
}

INTRINSIC(__strided) {
    size_t offset = *(size_t *)args[1], step = *(size_t *)args[2];
    sl_slice view = take_slice(args[0]);
    if (!step || offset > view.len)
        rt_abort("invalid strided view offset or step");
    view.data = at(view.data, offset * item_ty->size);
    view.len = strided_count(view.len - offset, step);
    *(sl_strided *)dst = (sl_strided){view, step};
}

INTRINSIC(__strided_mut) {
    prelude___strided(dst, dst_ty, item_ty, args);
}

INTRINSIC(__strided_len) {
    *(size_t *)dst = ((sl_strided *)args[0])->view.len;
}

INTRINSIC(__strided_stride) {
    *(size_t *)dst = ((sl_strided *)args[0])->stride;
}

INTRINSIC(__strided_select) {
    sl_strided *s = args[0];
    size_t start = *(size_t *)args[1], end = *(size_t *)args[2], step = *(size_t *)args[3];
    if (!step || start > end || end > s->view.len)
        rt_abort("invalid strided selection");
    size_t stride;
    if (__builtin_mul_overflow(s->stride, step, &stride))
        rt_abort("strided view stride overflow");
    sl_slice view = take_slice(&s->view);
    view.data = strided_at(s, start, item_ty->size);
    view.len = strided_count(end - start, step);
    *(sl_strided *)dst = (sl_strided){view, stride};
}

INTRINSIC(__strided_select_mut) {
    prelude___strided_select(dst, dst_ty, item_ty, args);
}

INTRINSIC(__strided_slice) {
    sl_strided *s = args[0];
    size_t start = *(size_t *)args[1], count = *(size_t *)args[2];
    if (start > s->view.len || count > s->view.len - start || (count > 1 && s->stride != 1))
        rt_abort("invalid contiguous projection of strided view");
    sl_slice view = take_slice(&s->view);
    view.data = strided_at(s, start, item_ty->size);
    view.len = count;
    *(sl_slice *)dst = view;
}

INTRINSIC(__strided_slice_mut) {
    prelude___strided_slice(dst, dst_ty, item_ty, args);
}

INTRINSIC(__split_strided) {
    sl_strided *s = args[0];
    size_t i = *(size_t *)args[1];
    if (i > s->view.len)
        rt_abort("strided split out of bounds");
    sl_strided *head = at(dst, dst_ty->fields[0].offset);
    sl_strided *tail = at(dst, dst_ty->fields[1].offset);
    *head = *tail = *s;
    head->view.loan = tail->view.loan = NULL;
    head->view.len = i;
    tail->view.data = strided_at(s, i, item_ty->size);
    tail->view.len -= i;
}

INTRINSIC(__lanes_mut) {
    size_t width = *(size_t *)args[1];
    if (!width)
        rt_abort("lane count must be positive");
    *(sl_lanes *)dst = (sl_lanes){take_slice(args[0]), width, 0};
}

INTRINSIC(__lane_count) {
    sl_lanes *lanes = args[0];
    *(size_t *)dst = lanes->width - lanes->next;
}

INTRINSIC(__split_lane) {
    sl_lanes *lanes = args[0];
    if (lanes->next >= lanes->width)
        rt_abort("no remaining lanes");
    sl_strided *head = at(dst, dst_ty->fields[0].offset);
    sl_lanes *tail = at(dst, dst_ty->fields[1].offset);
    // A partial final frame can leave trailing lanes empty.
    sl_slice view = lanes->source;
    size_t start = lanes->next < view.len ? lanes->next : view.len;
    view.data = at(view.data, start * item_ty->size);
    view.len = strided_count(view.len - start, lanes->width);
    *head = (sl_strided){view, lanes->width};
    *tail = *lanes;
    head->view.loan = tail->source.loan = NULL;
    tail->next++;
}

INTRINSIC(recombine_slices) {
    sl_slice *a = args[0], *b = args[1];
    loan *left = a->loan, *right = b->loan;
    bool ok = a->origin == b->origin && at(a->data, a->len * item_ty->size) == b->data &&
              left && right && left != right && !atomic_load(&left->children) &&
              !atomic_load(&right->children);
    if (ok) {
        if (atomic_load(&left->refs) == 1 && atomic_load(&right->refs) == 1 &&
            left->parents[0] == right->parents[0] && left->parents[1] == right->parents[1]) {
            right = left->parents[1];
            left = left->parents[0];
        }
        sl_slice *joined = payload(dst, dst_ty, result_ok);
        *joined = (sl_slice){a->data, a->len + b->len, a->origin, new_loan(left, right)};
    } else {
        void *pair = payload(dst, dst_ty, result_err);
        const sl_field *fields = variant_field(dst_ty, result_err)->type->fields;
        rt_move(at(pair, fields[0].offset), a, fields[0].type);
        rt_move(at(pair, fields[1].offset), b, fields[1].type);
    }
}

static bool parse_integer(const sl_slice *text, uint64_t *out) {
    const uint8_t *bytes = text->data;
    size_t i = 0;
    bool negative = false;
    if (text->len) {
        negative = bytes[0] == '-';
        i = negative || bytes[0] == '+';
    }
    if (i == text->len)
        return false;
    uint64_t value = 0, limit = (uint64_t)INT64_MAX + negative;
    for (; i < text->len; i++) {
        uint64_t digit = bytes[i] - '0';
        if (digit > 9 || value > (limit - digit) / 10)
            return false;
        value = 10 * value + digit;
    }
    *out = negative ? 0 - value : value;
    return true;
}

INTRINSIC(parse_i64) {
    uint64_t value;
    if (parse_integer(args[0], &value)) {
        memcpy(payload(dst, dst_ty, result_ok), &value, sizeof(value));
    } else {
        void *error = payload(dst, dst_ty, result_err);
        memcpy(error, &parse_invalid, sizeof(parse_invalid));
    }
}

INTRINSIC(ffi_is_null) {
    *(uint8_t *)dst = handle(args[0]) == NULL;
}

// Atomic handles own stable storage. Argument and result addresses use the
// actual scalar width, including single-byte booleans.
typedef _Atomic uint64_t atomic_bits;
static uint64_t read_bits(const void *src, size_t size) {
    _Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "unexpected target byte order");
    uint64_t bits = 0;
    memcpy(&bits, src, size);
    return bits;
}

INTRINSIC(atomic) {
    atomic_bits *a = allocate(1, sizeof(*a));
    atomic_init(a, read_bits(args[0], item_ty->size));
    set_handle(dst, a);
}

INTRINSIC(atomic_load) {
    atomic_bits *a = handle(referent(args[0]));
    uint64_t result = atomic_load(a);
    memcpy(dst, &result, item_ty->size);
}

INTRINSIC(atomic_store) {
    atomic_bits *a = handle(referent(args[0]));
    atomic_store(a, read_bits(args[1], item_ty->size));
    *(uint8_t *)dst = 0;
}

INTRINSIC(atomic_exchange) {
    atomic_bits *a = handle(referent(args[0]));
    uint64_t old = atomic_exchange(a, read_bits(args[1], item_ty->size));
    memcpy(dst, &old, item_ty->size);
}

INTRINSIC(atomic_compare_exchange) {
    atomic_bits *a = handle(referent(args[0]));
    uint64_t prev = read_bits(args[1], item_ty->size);
    bool ok = atomic_compare_exchange_strong(a, &prev, read_bits(args[2], item_ty->size));
    memcpy(payload(dst, dst_ty, ok ? result_ok : result_err), &prev, item_ty->size);
}

static void atomic_update(void *dst, const sl_type *type, void **args, int32_t sign, bool add) {
    atomic_bits *a = handle(referent(args[0]));
    size_t width = type->size * 8;
    uint64_t mask = UINT64_MAX >> (64 - width);
    uint64_t high = (uint64_t)1 << (width - 1);
    uint64_t delta = read_bits(args[1], type->size), old = atomic_load(a);
    for (;;) {
        uint64_t next = (add ? old + delta : old - delta) & mask;
        bool overflow = sign ? (add ? (~(old ^ delta) & (old ^ next) & high) != 0
                                    : ((old ^ delta) & (old ^ next) & high) != 0)
                             : (add ? next < old : old < delta);
        if (overflow)
            rt_abort("atomic integer overflow");
        if (atomic_compare_exchange_weak(a, &old, next))
            break;
    }
    memcpy(dst, &old, type->size);
}

void prelude_atomic_fetch_add(void *dst, const sl_type *dst_ty, const sl_type *item_ty,
                              void **args, int32_t sign) {
    (void)dst_ty;
    atomic_update(dst, item_ty, args, sign, true);
}

void prelude_atomic_fetch_sub(void *dst, const sl_type *dst_ty, const sl_type *item_ty,
                              void **args, int32_t sign) {
    (void)dst_ty;
    atomic_update(dst, item_ty, args, sign, false);
}

INTRINSIC(shared) {
    group *g = with_payload(sizeof(*g), item_ty->size);
    atomic_init(&g->owners, SHARED_UNIT);
    g->type = item_ty;
    rt_move(g->payload, args[0], item_ty);
    set_handle(dst, g);
}

INTRINSIC(retain) {
    group *g = handle(referent(args[0]));
    // The incoming handle already keeps the allocation alive.
    atomic_fetch_add_explicit(&g->owners, SHARED_UNIT, memory_order_relaxed);
    set_handle(dst, g);
}

INTRINSIC(try_claim) {
    group *g = handle(referent(args[0]));
    // Independent payloads never participate in a shared snapshot.
    bool snapshot = !item_ty->independent;
    if (snapshot)
        pthread_mutex_lock(&claim_gate);
    size_t previous = atomic_fetch_or_explicit(&g->owners, CLAIM_UNIT, memory_order_acquire);
    if (snapshot)
        pthread_mutex_unlock(&claim_gate);
    if (previous & CLAIM_UNIT) {
        rt_opt(dst, dst_ty, NULL);
    } else {
        set_handle(payload(dst, dst_ty, opt_some), g);
    }
}

INTRINSIC(claim_mut) {
    group *g = handle(referent(args[0]));
    *(sl_ref *)dst = (sl_ref){g->payload, NULL};
}

INTRINSIC(release) {
    release_group(handle(args[0]), SHARED_UNIT);
    set_handle(args[0], NULL);
    *(uint8_t *)dst = 0;
}

INTRINSIC(publish) {
    release_group(handle(args[0]), CLAIM_UNIT);
    set_handle(args[0], NULL);
    *(uint8_t *)dst = 0;
}

static size_t physical_row(const row_layout *rows, size_t i) {
    return rows->table ? rows->table->rows[rows->start + i] : rows->start + i * rows->step;
}

// A pointer keeps the layout argument in a register across stacklet gates.
static rowview *make_rows(matrix *m, const row_layout *layout, loan *source) {
    rowview *v = allocate(1, sizeof(*v));
    *v = (rowview){m, source, *layout};
    return v;
}

static row_table *new_row_table(size_t capacity, bool ordered) {
    size_t bytes;
    if (__builtin_mul_overflow(capacity, sizeof(size_t), &bytes))
        rt_abort("row table capacity overflow");
    row_table *table = with_payload(sizeof(*table), bytes);
    table->capacity = capacity;
    table->ordered = ordered;
    return table;
}

static void record_members(uint8_t *members, size_t domain, const row_layout *rows) {
    for (size_t i = 0; i < rows->len; i++) {
        size_t row = physical_row(rows, i);
        uint8_t bit = 1u << (row % 8);
        if (row >= domain || (members[row / 8] & bit))
            rt_abort("overlapping row views");
        members[row / 8] |= bit;
    }
}

// Detach the smaller end. The larger end keeps the original allocation.
static row_layout detach_rows(row_layout *rows, size_t offset, size_t len) {
    if (!len)
        return (row_layout){.step = 1};
    row_layout part = {.len = len, .step = rows->step};
    row_table *table = rows->table;
    if (table && len > 1) {
        part.table = new_row_table(len, table->ordered);
        memcpy(part.table->rows, table->rows + rows->start + offset, len * sizeof(size_t));
    } else {
        part.start = physical_row(rows, offset);
    }
    if (table && table->members) {
        for (size_t i = 0; i < len; i++) {
            size_t row = physical_row(&part, i);
            table->members[row / 8] &= ~(1u << (row % 8));
        }
    }
    // At least one row remains, so the new start never runs past the stride.
    if (!offset)
        rows->start += len * rows->step;
    rows->len -= len;
    if (table && rows->len == 1) {
        *rows = (row_layout){.start = physical_row(rows, 0), .len = 1, .step = 1};
        free_row_table(table);
    }
    return part;
}

static rowview *take_prefix(rowview *v, size_t len) {
    size_t remaining = v->layout.len - len;
    row_layout part;
    if (len <= remaining) {
        part = detach_rows(&v->layout, 0, len);
    } else {
        part = v->layout;
        v->layout = detach_rows(&part, len, remaining);
    }
    return make_rows(v->owner, &part, retain_loan(v->source));
}

static uint32_t try_stride(rowview *v, const size_t *layout) {
    size_t first = layout[0], count = layout[1], step = layout[2];
    size_t last, offset;
    if (!step ||
        (count && (__builtin_mul_overflow(count - 1, step, &offset) ||
                   __builtin_add_overflow(first, offset, &last) || last >= v->owner->rows)))
        return layout_error;
    row_layout *held = &v->layout;
    if (count != held->len)
        return count < held->len ? layout_incomplete : layout_error;
    if (held->table) {
        for (size_t i = 0; i < count; i++)
            if (first + i * step != physical_row(held, i))
                return layout_error;
        free_row_table(held->table);
    } else if ((count && first != held->start) || (count > 1 && step != held->step)) {
        return layout_error;
    }
    *held = (row_layout){first, count, step, NULL};
    return 0;
}

INTRINSIC(matrix_from_values) {
    size_t rows = *(size_t *)args[0], cols = *(size_t *)args[1], count;
    sl_array *values = args[2];
    if (__builtin_mul_overflow(rows, cols, &count) || count != values->len)
        rt_abort("matrix dimensions do not match the input length");
    matrix *m = allocate(1, sizeof(*m));
    *m = (matrix){*values, rows, cols};
    *values = (sl_array){0};
    set_handle(dst, m);
}

INTRINSIC(matrix_rows) {
    sl_ref *r = args[0];
    matrix *m = handle(r->data);
    row_layout all = {.len = m->rows, .step = 1};
    set_handle(dst, make_rows(m, &all, retain_loan(r->loan)));
}

INTRINSIC(row_count) {
    rowview *v = handle(referent(args[0]));
    *(size_t *)dst = v->layout.len;
}

INTRINSIC(column_count) {
    rowview *v = handle(referent(args[0]));
    *(size_t *)dst = v->owner->cols;
}

INTRINSIC(split_rows) {
    rowview *v = handle(args[0]);
    size_t i = *(size_t *)args[1];
    if (i > v->layout.len)
        rt_abort("row split out of bounds");
    set_handle(at(dst, dst_ty->fields[0].offset), take_prefix(v, i));
    rt_move(at(dst, dst_ty->fields[1].offset), args[0], dst_ty->fields[1].type);
}

INTRINSIC(take_row) {
    rowview *v = handle(referent(args[0]));
    if (!v->layout.len) {
        rt_opt(dst, dst_ty, NULL);
        return;
    }
    set_handle(payload(dst, dst_ty, opt_some), take_prefix(v, 1));
}

static size_t combined_count(const rowview *v, const rowview *w) {
    size_t n;
    if (w->owner != v->owner || __builtin_add_overflow(v->layout.len, w->layout.len, &n) ||
        n > v->owner->rows)
        rt_abort("incompatible row views");
    return n;
}

static bool ordered_rows(const row_layout *rows) {
    return !rows->table || rows->table->ordered;
}

static bool rows_before(const row_layout *a, const row_layout *b) {
    return physical_row(a, a->len - 1) < physical_row(b, 0);
}

// A split can leave an unordered table without a bitmap. Build it on the
// first append and retain it across growth so each row is recorded once.
static void extend_membership(row_layout *a, const row_layout *b, size_t domain) {
    row_table *table = a->table;
    if (!table->members) {
        table->members = allocate(domain / 8 + (domain % 8 != 0), 1);
        record_members(table->members, domain, a);
    }
    record_members(table->members, domain, b);
    table->ordered = false;
}

// Both views are consumed. Check the union without building a third row table.
static void check_disjoint(row_layout *a, row_layout *b, size_t domain) {
    if (!a->len || !b->len)
        return;
    if (!ordered_rows(a)) {
        extend_membership(a, b, domain);
        return;
    }
    if (!ordered_rows(b)) {
        extend_membership(b, a, domain);
        return;
    }
    if (rows_before(a, b) || rows_before(b, a))
        return;
    // Walk interleaved groups in source order.
    size_t i = 0, j = 0;
    while (i < a->len && j < b->len) {
        size_t x = physical_row(a, i), y = physical_row(b, j);
        if (x == y)
            rt_abort("overlapping row views");
        if (x < y)
            i++;
        else
            j++;
    }
}

static void copy_indices(size_t *dst, const row_layout *rows) {
    if (rows->table) {
        memcpy(dst, rows->table->rows + rows->start, rows->len * sizeof(size_t));
    } else {
        for (size_t i = 0; i < rows->len; i++)
            dst[i] = physical_row(rows, i);
    }
}

// Grow geometrically and discard the prefix consumed by take_row.
static void reserve_indices(row_layout *rows, size_t n) {
    row_table *old = rows->table;
    if (old && n <= old->capacity - rows->start)
        return;
    size_t capacity = n <= SIZE_MAX / 2 ? 2 * n : n;
    row_table *table = new_row_table(capacity, ordered_rows(rows));
    copy_indices(table->rows, rows);
    if (old) {
        table->members = old->members;
        free(old);
    }
    *rows = (row_layout){.len = rows->len, .step = 1, .table = table};
}

static void append_layout(rowview *target, rowview *incoming) {
    size_t n = combined_count(target, incoming);
    row_layout *a = &target->layout, *b = &incoming->layout;
    if (!b->len)
        return;
    if (!a->len) {
        *a = *b;
        *b = (row_layout){.step = 1};
        return;
    }
    // Routing visits source rows in order. Two endpoints prove separation.
    bool ordered = ordered_rows(a) && ordered_rows(b) && rows_before(a, b);
    if (ordered && !a->table && !b->table) {
        size_t gap = b->start - physical_row(a, a->len - 1);
        if ((a->len == 1 || a->step == gap) && (b->len == 1 || b->step == gap)) {
            a->step = gap;
            a->len = n;
            return;
        }
    }
    reserve_indices(a, n);
    if (!ordered)
        extend_membership(a, b, target->owner->rows);
    copy_indices(a->table->rows + a->start + a->len, b);
    a->len = n;
}

INTRINSIC(append_rows) {
    rowview *v = handle(referent(args[0])), *w = handle(args[1]);
    append_layout(v, w);
    if (v->source != w->source) {
        loan *source = merge_loans(v->source, w->source);
        release_loan(v->source);
        v->source = source;
    }
    *(uint8_t *)dst = 0;
}

INTRINSIC(recombine_rows) {
    rowview *v = handle(args[0]), *w = handle(args[1]);
    size_t n = combined_count(v, w);
    if (n != v->owner->rows)
        rt_abort("incomplete row coverage");
    check_disjoint(&v->layout, &w->layout, n);
    row_layout all = {.len = n, .step = 1};
    set_handle(dst, make_rows(v->owner, &all, merge_loans(v->source, w->source)));
}

INTRINSIC(try_row_layout) {
    uint32_t code = try_stride(handle(args[0]), args[1]);
    if (!code) {
        void *rows = payload(dst, dst_ty, result_ok);
        rt_move(rows, args[0], variant_field(dst_ty, result_ok)->type);
    } else {
        void *pair = payload(dst, dst_ty, result_err);
        const sl_field *fields = variant_field(dst_ty, result_err)->type->fields;
        rt_move(at(pair, fields[0].offset), args[0], fields[0].type);
        memcpy(at(pair, fields[1].offset), &code, sizeof(code));
    }
}

INTRINSIC(element_mut) {
    sl_ref *rows = args[0];
    rowview *v = handle(rows->data);
    size_t row = *(size_t *)args[1], col = *(size_t *)args[2];
    if (row >= v->layout.len || col >= v->owner->cols)
        rt_abort("matrix index out of bounds");
    size_t index = physical_row(&v->layout, row) * v->owner->cols + col;
    void *element = at(v->owner->values.data, index * item_ty->size);
    *(sl_ref *)dst = (sl_ref){element, merge_loans(rows->loan, v->source)};
}
