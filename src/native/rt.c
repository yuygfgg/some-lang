#define _POSIX_C_SOURCE 200809L
#include "rt.h"
#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Generated code owns cells. A vacant cell has no value to destroy.
// Independently allocated child cells keep their addresses as arrays grow.
enum kind {
    VACANT,
    SCALAR,
    REFERENCE,
    SEQUENCE,
    SLICE,
    RANGE,
    MATRIX,
    ROWS,
    ATOMIC_CELL,
    SHARED,
    CLAIM,
    EXTERNAL
};
enum shape { TUPLE, INLINE, ARRAY, RECORD, VARIANT, BOX };
typedef struct {
    size_t len, capacity;
    rt_cell **items;
    atomic_size_t refs;
} sequence;
typedef struct {
    sequence *seq;
    size_t start, len;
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
typedef struct {
    atomic_size_t refs;
    atomic_bool claimed;
    rt_cell *payload;
} group;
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

static int32_t opt_some, opt_none, result_ok, result_err, parse_invalid, layout_error,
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

_Noreturn void rt_abort(const char *reason) {
    fflush(stdout);
    fprintf(stderr, "program aborted: %s\n", reason);
    exit(3);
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
static sequence *make_sequence(size_t n) {
    sequence *s = allocate(1, sizeof(*s));
    atomic_init(&s->refs, 1);
    s->items = allocate(n, sizeof(*s->items));
    s->len = s->capacity = n;
    for (size_t i = 0; i < n; i++)
        s->items[i] = rt_new();
    return s;
}
static void retain_sequence(sequence *s) { atomic_fetch_add(&s->refs, 1); }
static void clean_cells(size_t count, rt_cell **cells, bool reverse);
static void release_sequence(sequence *s) {
    if (atomic_fetch_sub(&s->refs, 1) != 1)
        return;
    clean_cells(s->len, s->items, false);
    for (size_t i = 0; i < s->len; i++)
        free(s->items[i]);
    free(s->items);
    free(s);
}
static void reserve(sequence *s, size_t n) {
    if (s->capacity >= n)
        return;
    size_t cap = s->capacity < SIZE_MAX / 2 ? s->capacity * 2 : n;
    if (cap < n)
        cap = n;
    if (cap > SIZE_MAX / sizeof(*s->items))
        rt_abort("array capacity overflow");
    void *p = realloc(s->items, cap * sizeof(*s->items));
    if (!p)
        rt_abort("allocation failed");
    s->items = p;
    s->capacity = cap;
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
        rt_free(g->payload);
        free(g);
    }
}
void rt_drop(rt_cell *c) {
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
void rt_move(rt_cell *dst, rt_cell *src) {
    if (dst == src)
        return;
    rt_cell incoming = *src;
    *src = (rt_cell){0};
    rt_drop(dst);
    *dst = incoming;
}
void rt_copy(rt_cell *dst, rt_cell *src) {
    if (dst == src)
        return;
    rt_cell copy = *src;
    if (copy.provenance)
        atomic_fetch_add(&copy.provenance->refs, 1);
    switch (src->kind) {
    case SCALAR:
    case REFERENCE:
    case VACANT:
        break;
    case SLICE:
        retain_sequence(copy.v.slice.seq);
        break;
    case EXTERNAL:
        if (!src->v.ext.ops->clone)
            rt_abort("cannot copy an owned value");
        copy.v.ext.ptr = src->v.ext.ops->clone(src->v.ext.ptr);
        break;
    case SEQUENCE:
        if (src->hook || src->shape == ARRAY || src->shape == BOX)
            rt_abort("cannot copy an owned aggregate");
        copy.v.seq = make_sequence(src->v.seq->len);
        for (size_t i = 0; i < copy.v.seq->len; i++)
            rt_copy(copy.v.seq->items[i], src->v.seq->items[i]);
        break;
    default:
        rt_abort("cannot copy an owned value");
    }
    rt_move(dst, &copy);
}
void rt_ref(rt_cell *dst, rt_cell *target) {
    rt_cell value = {.kind = REFERENCE, .v.ref = target};
    rt_move(dst, &value);
}
rt_cell *rt_unwrap_ref(rt_cell *cell) { return cell->kind == REFERENCE ? cell->v.ref : cell; }
rt_cell *rt_deref(rt_cell *cell) {
    if (cell->kind == REFERENCE)
        return cell->v.ref;
    if (cell->kind == SLICE)
        return cell;
    if (cell->kind == SEQUENCE && cell->shape == BOX)
        return cell->v.seq->items[0];
    rt_abort("invalid dereference");
}
void rt_agg(rt_cell *dst, int32_t kind, int32_t tag, uint64_t count, rt_hook hook) {
    rt_cell value = {
        .kind = SEQUENCE, .shape = kind, .tag = tag, .hook = hook, .v.seq = make_sequence(count)};
    rt_move(dst, &value);
}
void rt_ensure(rt_cell *dst, int32_t kind, int32_t tag, uint64_t count, rt_hook hook) {
    if (dst->kind == VACANT)
        rt_agg(dst, kind, tag, count, hook);
}
rt_cell *rt_field(rt_cell *cell, uint64_t pos) {
    if (cell->kind != SEQUENCE || pos >= cell->v.seq->len)
        rt_abort("invalid aggregate field");
    return cell->v.seq->items[pos];
}
int32_t rt_tag(rt_cell *cell) {
    if (cell->kind != SEQUENCE || cell->shape != VARIANT)
        rt_abort("invalid enum tag");
    return cell->tag;
}
void rt_scalar(rt_cell *dst, uint64_t bits) {
    rt_cell value = {.kind = SCALAR, .v.bits = bits};
    rt_move(dst, &value);
}
uint64_t rt_bits(rt_cell *cell) {
    if (cell->kind != SCALAR)
        rt_abort("expected a scalar");
    return cell->v.bits;
}
static slice view(rt_cell *c) {
    c = rt_unwrap_ref(c);
    if (c->kind == SLICE || c->kind == RANGE)
        return c->v.slice;
    if (c->kind == SEQUENCE && (c->shape == ARRAY || c->shape == INLINE))
        return (slice){c->v.seq, 0, c->v.seq->len};
    rt_abort("expected an array or slice");
}
static void put_slice(rt_cell *dst, slice s, loan *provenance) {
    rt_cell value = {.kind = SLICE, .provenance = provenance, .v.slice = s};
    retain_sequence(s.seq);
    rt_move(dst, &value);
}
void rt_borrow(rt_cell *dst, rt_cell *target, rt_cell *parent, int32_t is_slice) {
    loan *p = parent ? parent->provenance : NULL;
    if (is_slice) {
        put_slice(dst, view(target), new_loan(p, NULL));
    } else {
        rt_cell value = {
            .kind = REFERENCE, .provenance = p ? new_loan(p, NULL) : NULL, .v.ref = target};
        rt_move(dst, &value);
    }
}
rt_cell *rt_index(rt_cell *c, uint64_t i) {
    slice s = view(c);
    if (i >= s.len)
        rt_abort("index out of bounds");
    return s.seq->items[s.start + i];
}
void rt_slice(rt_cell *dst, rt_cell *source, uint64_t start, uint64_t end, int32_t end_present) {
    slice s = view(source);
    if (!end_present)
        end = s.len;
    if (start > end || end > s.len)
        rt_abort("slice out of bounds");
    // A projected place describes an address. Only Borrow acquires a loan.
    rt_cell range = {.kind = RANGE, .v.slice = {s.seq, s.start + start, end - start}};
    rt_move(dst, &range);
}
void rt_bytes(rt_cell *dst, const unsigned char *bytes, uint64_t len) {
    sequence *s = make_sequence(len);
    for (size_t i = 0; i < len; i++)
        rt_scalar(s->items[i], bytes[i]);
    rt_cell value = {.kind = SLICE, .v.slice = {s, 0, len}};
    rt_move(dst, &value);
}
void rt_external_set(rt_cell *dst, void *p, const rt_ops *ops) {
    rt_cell value = {.kind = EXTERNAL, .v.ext = {p, ops}};
    rt_move(dst, &value);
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
    case SLICE:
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
            collect_dependencies(g->payload, d);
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
static bool observable_cleanup(rt_cell *c) {
    if (c->hook || c->kind == EXTERNAL || c->kind == SHARED || c->kind == CLAIM)
        return true;
    sequence *s = c->kind == SEQUENCE ? c->v.seq : c->kind == MATRIX ? c->v.matrix.seq : NULL;
    if (s) {
        for (size_t i = 0; i < s->len; i++)
            if (observable_cleanup(s->items[i]))
                return true;
    }
    return false;
}
static void clean_cells(size_t count, rt_cell **cells, bool reverse) {
    if (count == 0)
        return;
    if (count == 1) {
        rt_drop(cells[0]);
        return;
    }
    bool observable = false;
    for (size_t i = 0; i < count && !observable; i++)
        observable = observable_cleanup(cells[i]);
    if (!observable) {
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
static void make_rows(rt_cell *dst, matrix m, const size_t *indices, size_t n) {
    rt_cell value = {.kind = ROWS, .v.rows = {m, n, row_indices(n, indices)}};
    retain_sequence(m.seq);
    rt_move(dst, &value);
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
static void do_matrix(const char *name, rt_cell *dst, rt_cell **args) {
    if (!strcmp(name, "matrix_from_values")) {
        uint64_t rows = rt_bits(args[0]), columns = rt_bits(args[1]), size;
        sequence *s = array_at(args[2]);
        if (__builtin_mul_overflow(rows, columns, &size) || size != s->len)
            rt_abort("matrix dimensions do not match the input length");
        retain_sequence(s);
        rt_cell value = {.kind = MATRIX, .v.matrix = {s, rows, columns}};
        rt_move(dst, &value);
        rt_drop(args[2]);
        return;
    }
    if (!strcmp(name, "matrix_rows")) {
        rt_cell *m = rt_unwrap_ref(args[0]);
        if (m->kind != MATRIX)
            rt_abort("expected a matrix");
        make_rows(dst, m->v.matrix, NULL, m->v.matrix.rows);
        return;
    }
    rowview *v = rows_at(args[0]);
    if (!strcmp(name, "row_count")) {
        rt_scalar(dst, v->len);
    } else if (!strcmp(name, "column_count")) {
        rt_scalar(dst, v->matrix.cols);
    } else if (!strcmp(name, "split_rows")) {
        uint64_t at = rt_bits(args[1]);
        if (at > v->len)
            rt_abort("row split out of bounds");
        rt_cell a = {0}, b = {0};
        make_rows(&a, v->matrix, v->indices, at);
        make_rows(&b, v->matrix, v->indices + at, v->len - at);
        pair(dst, &a, &b);
        rt_drop(args[0]);
    } else if (!strcmp(name, "take_row")) {
        if (!v->len) {
            rt_opt(dst, NULL);
            return;
        }
        rt_cell item = {0};
        make_rows(&item, v->matrix, v->indices, 1);
        v->len--;
        memmove(v->indices, v->indices + 1, v->len * sizeof(*v->indices));
        rt_opt(dst, &item);
    } else if (!strcmp(name, "append_rows") || !strcmp(name, "recombine_rows")) {
        rowview *w = rows_at(args[1]);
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
        if (!strcmp(name, "append_rows")) {
            free(v->indices);
            v->indices = ordered;
            v->len = n;
            rt_scalar(dst, 0);
        } else {
            free(ordered);
            if (n != v->matrix.rows)
                rt_abort("incomplete row coverage");
            make_rows(dst, v->matrix, NULL, n);
            rt_drop(args[0]);
        }
        rt_drop(args[1]);
    } else if (!strcmp(name, "try_row_layout")) {
        uint64_t first = rt_bits(rt_field(args[1], 0));
        uint64_t count = rt_bits(rt_field(args[1], 1));
        uint64_t step = rt_bits(rt_field(args[1], 2));
        int32_t category;
        if (valid_stride(v, first, count, step, &category)) {
            result(dst, true, args[0]);
        } else {
            rt_cell error = {0}, restored = {0};
            rt_agg(&error, VARIANT, category, 0, NULL);
            pair(&restored, args[0], &error);
            result(dst, false, &restored);
        }
    } else if (!strcmp(name, "element_mut")) {
        uint64_t row = rt_bits(args[1]), col = rt_bits(args[2]);
        if (row >= v->len || col >= v->matrix.cols)
            rt_abort("matrix index out of bounds");
        rt_ref(dst, v->matrix.seq->items[v->indices[row] * v->matrix.cols + col]);
    } else {
        rt_abort("unknown matrix operation");
    }
}

static bool parse_integer(slice text, uint64_t *out) {
    size_t i = 0;
    bool negative = false;
    if (text.len) {
        uint64_t first = rt_bits(text.seq->items[text.start]);
        negative = first == '-';
        i = negative || first == '+';
    }
    if (i == text.len)
        return false;
    uint64_t value = 0, limit = (uint64_t)INT64_MAX + negative;
    for (; i < text.len; i++) {
        uint64_t digit = rt_bits(text.seq->items[text.start + i]) - '0';
        if (digit > 9 || value > (limit - digit) / 10)
            return false;
        value = 10 * value + digit;
    }
    *out = negative ? 0 - value : value;
    return true;
}
static void do_atomic(const char *name, rt_cell *dst, rt_cell **args, uint32_t width, bool sign) {
    if (!strcmp(name, "atomic")) {
        rt_cell value = {.kind = ATOMIC_CELL, .v.atomic = allocate(1, sizeof(_Atomic uint64_t))};
        atomic_init(value.v.atomic, rt_bits(args[0]));
        rt_move(dst, &value);
        return;
    }
    rt_cell *cell = rt_unwrap_ref(args[0]);
    if (cell->kind != ATOMIC_CELL)
        rt_abort("expected an atomic cell");
    _Atomic uint64_t *bits = cell->v.atomic;
    if (!strcmp(name, "atomic_load")) {
        rt_scalar(dst, atomic_load(bits));
    } else if (!strcmp(name, "atomic_store")) {
        atomic_store(bits, rt_bits(args[1]));
        rt_scalar(dst, 0);
    } else if (!strcmp(name, "atomic_exchange")) {
        rt_scalar(dst, atomic_exchange(bits, rt_bits(args[1])));
    } else if (!strcmp(name, "atomic_compare_exchange")) {
        uint64_t prev = rt_bits(args[1]);
        bool matched = atomic_compare_exchange_strong(bits, &prev, rt_bits(args[2]));
        rt_cell value = {.kind = SCALAR, .v.bits = prev};
        result(dst, matched, &value);
    } else {
        if (width == 0 || width > 64)
            rt_abort("invalid atomic integer width");
        bool add = !strcmp(name, "atomic_fetch_add");
        if (!add && strcmp(name, "atomic_fetch_sub"))
            rt_abort("unknown atomic operation");
        uint64_t mask = UINT64_MAX >> (64 - width);
        uint64_t high = (uint64_t)1 << (width - 1);
        uint64_t delta = rt_bits(args[1]) & mask, old = atomic_load(bits);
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
}
static void do_shared(const char *name, rt_cell *dst, rt_cell **args) {
    if (!strcmp(name, "shared")) {
        group *g = allocate(1, sizeof(*g));
        atomic_init(&g->refs, 1);
        atomic_init(&g->claimed, false);
        g->payload = rt_new();
        rt_move(g->payload, args[0]);
        rt_cell value = {.kind = SHARED, .v.group = g};
        rt_move(dst, &value);
    } else if (!strcmp(name, "retain")) {
        group *g = group_at(args[0], SHARED);
        atomic_fetch_add(&g->refs, 1);
        rt_cell value = {.kind = SHARED, .v.group = g};
        rt_move(dst, &value);
    } else if (!strcmp(name, "try_claim")) {
        group *g = group_at(args[0], SHARED);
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
    } else if (!strcmp(name, "claim_mut")) {
        rt_ref(dst, group_at(args[0], CLAIM)->payload);
    } else {
        rt_drop(args[0]);
        rt_scalar(dst, 0);
    }
}
void rt_prim(const char *name, rt_cell *dst, rt_cell **args, uint64_t count, int32_t width,
             int32_t sign) {
    (void)count; // Argument counts are verified before code generation.
    if (!strcmp(name, "abort")) {
        rt_abort("explicit abort");
    } else if (!strcmp(name, "print_i64")) {
        printf("%" PRId64, (int64_t)rt_bits(args[0]));
        rt_scalar(dst, 0);
    } else if (!strcmp(name, "print")) {
        slice s = view(args[0]);
        flockfile(stdout);
        for (size_t i = 0; i < s.len; i++)
            putc_unlocked((int)rt_bits(s.seq->items[s.start + i]), stdout);
        funlockfile(stdout);
        rt_scalar(dst, 0);
    } else if (!strcmp(name, "parse_i64")) {
        rt_cell value = {0};
        uint64_t number;
        bool ok = parse_integer(view(args[0]), &number);
        if (ok)
            rt_scalar(&value, number);
        else
            rt_agg(&value, VARIANT, parse_invalid, 0, NULL);
        result(dst, ok, &value);
    } else if (!strcmp(name, "array")) {
        rt_agg(dst, ARRAY, 0, 0, NULL);
    } else if (!strcmp(name, "len")) {
        rt_scalar(dst, view(args[0]).len);
    } else if (!strcmp(name, "push")) {
        sequence *s = array_at(args[0]);
        if (s->len == SIZE_MAX)
            rt_abort("array capacity overflow");
        reserve(s, s->len + 1);
        rt_cell *item = rt_new();
        rt_move(item, args[1]);
        s->items[s->len++] = item;
        rt_scalar(dst, 0);
    } else if (!strcmp(name, "remove")) {
        sequence *s = array_at(args[0]);
        uint64_t i = rt_bits(args[1]);
        if (i >= s->len)
            rt_abort("array index out of bounds");
        rt_move(dst, s->items[i]);
        rt_free(s->items[i]);
        memmove(s->items + i, s->items + i + 1, (--s->len - i) * sizeof(*s->items));
    } else if (!strcmp(name, "clear")) {
        sequence *s = array_at(args[0]);
        clean_cells(s->len, s->items, false);
        for (size_t i = 0; i < s->len; i++)
            rt_free(s->items[i]);
        s->len = 0;
        rt_scalar(dst, 0);
    } else if (!strcmp(name, "boxed")) {
        rt_agg(dst, BOX, 0, 1, NULL);
        rt_move(rt_field(dst, 0), args[0]);
    } else if (!strcmp(name, "unbox")) {
        rt_move(dst, rt_deref(args[0]));
        rt_drop(args[0]);
    } else if (!strcmp(name, "split_at")) {
        slice s = view(args[0]);
        uint64_t i = rt_bits(args[1]);
        if (i > s.len)
            rt_abort("slice split out of bounds");
        rt_cell a = {0}, b = {0};
        loan *parent = args[0]->provenance, *other = NULL;
        // Consuming the last holder makes this intermediate loan unobservable.
        if (parent && atomic_load(&parent->refs) == 1) {
            other = parent->parents[1];
            parent = parent->parents[0];
        }
        put_slice(&a, (slice){s.seq, s.start, i}, new_loan(parent, other));
        put_slice(&b, (slice){s.seq, s.start + i, s.len - i}, new_loan(parent, other));
        pair(dst, &a, &b);
        rt_drop(args[0]);
    } else if (!strcmp(name, "recombine_slices")) {
        slice a = view(args[0]), b = view(args[1]);
        loan *left = args[0]->provenance, *right = args[1]->provenance;
        bool ok = a.seq == b.seq && a.start + a.len == b.start && left && right && left != right &&
                  !atomic_load(&left->children) && !atomic_load(&right->children);
        rt_cell value = {0};
        if (ok) {
            if (atomic_load(&left->refs) == 1 && atomic_load(&right->refs) == 1 &&
                left->parents[0] == right->parents[0] && left->parents[1] == right->parents[1]) {
                right = left->parents[1];
                left = left->parents[0];
            }
            put_slice(&value, (slice){a.seq, a.start, a.len + b.len}, new_loan(left, right));
            rt_drop(args[0]);
            rt_drop(args[1]);
        } else {
            pair(&value, args[0], args[1]);
        }
        result(dst, ok, &value);
    } else if (!strncmp(name, "atomic", 6)) {
        do_atomic(name, dst, args, (uint32_t)width, sign != 0);
    } else if (!strcmp(name, "shared") || !strcmp(name, "retain") || !strcmp(name, "try_claim") ||
               !strcmp(name, "claim_mut") || !strcmp(name, "publish") || !strcmp(name, "release")) {
        do_shared(name, dst, args);
    } else {
        do_matrix(name, dst, args);
    }
}
