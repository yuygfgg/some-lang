// Count allocations in the runtime itself. A program cannot observe whether
// a row group still owns an index table after a successful conversion.
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static size_t allocations, live;

static void *counted_calloc(size_t n, size_t size) {
    allocations++;
    live++;
    return calloc(n, size);
}

static void counted_free(void *p) {
    if (p) {
        assert(live);
        live--;
    }
    free(p);
}

#define calloc counted_calloc
#define free counted_free
#include "rt.c"
#undef free
#undef calloc

_Noreturn void rt_abort(const char *reason) {
    fprintf(stderr, "%s\n", reason);
    exit(3);
}

void sl_handle_drop(void *slot, uint32_t kind) {
    (void)slot;
    (void)kind;
    abort();
}

void sl_handle_copy(void *dst, void *src, uint32_t kind) {
    (void)dst;
    (void)src;
    (void)kind;
    abort();
}

void sl_handle_visit(void *slot, uint32_t kind, sl_visit visit, void *ctx) {
    (void)slot;
    (void)kind;
    (void)visit;
    (void)ctx;
    abort();
}

static void append_one(rowview *v, size_t row) {
    rowview one = {.owner = v->owner, .layout = {.start = row, .len = 1, .step = 1}};
    append_layout(v, &one);
}

static void compact_suffix(void) {
    matrix m = {.rows = 10};
    rowview v = {.owner = &m, .layout.step = 1};
    append_one(&v, 9);
    append_one(&v, 1);
    append_one(&v, 4);
    append_one(&v, 7);
    release_rows(take_prefix(&v, 1));
    row_table *table = v.layout.table;
    assert(table && table->members && live == 2);
    assert(try_stride(&v, (size_t[]){1, 3, 2}) == layout_error);
    assert(try_stride(&v, (size_t[]){1, 3, SIZE_MAX}) == layout_error);
    assert(try_stride(&v, (size_t[]){1, 2, 3}) == layout_incomplete);
    assert(v.layout.table == table && live == 2);
    assert(try_stride(&v, (size_t[]){1, 3, 3}) == 0);
    assert(!v.layout.table && !live);
    assert(physical_row(&v.layout, 2) == 7);
    rowview *first = take_prefix(&v, 1);
    assert(try_stride(first, (size_t[]){1, 1, SIZE_MAX}) == 0);
    release_rows(first);
    assert(v.layout.start == 4 && v.layout.step == 3);
    release_rows(take_prefix(&v, 2));
    assert(try_stride(&v, (size_t[]){SIZE_MAX, 0, SIZE_MAX}) == 0);
    assert(!live);
}

static void route_in_order(void) {
    matrix m = {.rows = 65536};
    rowview a = {.owner = &m, .layout.step = 1};
    rowview b = {.owner = &m, .layout.step = 1};
    allocations = 0;
    for (size_t i = 0; i < m.rows; i++)
        append_one(i % 3 == 0 ? &a : &b, i);
    assert(!a.layout.table && a.layout.step == 3);
    assert(b.layout.table && b.layout.len == m.rows - a.layout.len);
    check_disjoint(&a.layout, &b.layout, m.rows);
    // Only the irregular group needs storage. Its capacity grows geometrically.
    assert(allocations <= 16 && live == 1);
    free_row_table(b.layout.table);
}

static void append_in_reverse(void) {
    matrix m = {.rows = 65536};
    rowview v = {.owner = &m, .layout.step = 1};
    allocations = 0;
    for (size_t i = m.rows; i > 0; i--)
        append_one(&v, i - 1);
    assert(allocations <= 18);
    // Both the table and its bitmap must give up the detached rows.
    rowview *head = take_prefix(&v, 2);
    append_layout(&v, head);
    release_rows(head);
    assert(physical_row(&v.layout, 0) == m.rows - 3);
    assert(physical_row(&v.layout, m.rows - 1) == m.rows - 2);
    free_row_table(v.layout.table);
}

// Exercise invalid transfers that the source checker rejects.
static void invalid_join(const char *mode) {
    matrix m = {.rows = 5};
    matrix other = m;
    rowview a = {.owner = &m, .layout = {.len = 3, .step = 2}};
    rowview b = {.owner = &m, .layout = {.start = 1, .len = 2, .step = 1}};
    if (!strcmp(mode, "append")) {
        append_one(&a, 3);
        append_one(&a, 2);
    } else if (!strcmp(mode, "source")) {
        b.owner = &other;
        b.layout.len = 0;
        append_layout(&a, &b);
    } else {
        if (!strcmp(mode, "incomplete"))
            b.layout.len = 1;
        rowview *left = &a, *right = &b, *whole;
        prelude_recombine_rows(&whole, NULL, NULL, (void *[]){&left, &right});
    }
}

int main(int argc, char **argv) {
    rt_variant_ids(1, 2, 1, 2, 1, 2, 3);
    if (argc == 2) {
        invalid_join(argv[1]);
        return 1;
    }
    compact_suffix();
    route_in_order();
    append_in_reverse();
    assert(!live);
    return 0;
}
