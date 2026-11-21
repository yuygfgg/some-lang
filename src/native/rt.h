#ifndef SOME_LANG_RT_H
#define SOME_LANG_RT_H
#include <stdint.h>
#include <stddef.h>

typedef struct rt_cell rt_cell;
typedef void (*rt_hook)(rt_cell *);
typedef void (*rt_visitor)(rt_cell *, void *);
typedef struct {
    void (*drop)(void *);
    void *(*clone)(void *);
    void (*visit)(void *, rt_visitor, void *);
} rt_ops;

rt_cell *rt_new(void);
void rt_free(rt_cell *);
void rt_drop(rt_cell *);
void rt_cleanup(uint64_t count, rt_cell **cells);
void rt_cleanup_components(uint64_t count, rt_cell **cells);
void rt_copy(rt_cell *dst, rt_cell *src);
void rt_move(rt_cell *dst, rt_cell *src);
void rt_ref(rt_cell *dst, rt_cell *target);
void rt_borrow(rt_cell *dst, rt_cell *target, rt_cell *parent, int32_t is_slice);
rt_cell *rt_deref(rt_cell *);
rt_cell *rt_unwrap_ref(rt_cell *);
rt_cell *rt_field(rt_cell *, uint64_t position);
rt_cell *rt_index(rt_cell *, uint64_t index);
void rt_slice(rt_cell *dst, rt_cell *source, uint64_t start, uint64_t end, int32_t end_present);
void rt_agg(rt_cell *dst, int32_t kind, int32_t tag, uint64_t count, rt_hook);
void rt_ensure(rt_cell *dst, int32_t kind, int32_t tag, uint64_t count, rt_hook);
int32_t rt_tag(rt_cell *);
void rt_scalar(rt_cell *, uint64_t bits);
uint64_t rt_bits(rt_cell *);
uint8_t *rt_ffi_read_bytes(rt_cell *view, size_t *len);
void rt_ffi_write_bytes(rt_cell *view, const uint8_t *bytes);
uint64_t rt_ffi_callback(rt_cell *closure, size_t count, const uint64_t *bits, int has_result);
void rt_bytes(rt_cell *, const unsigned char *, uint64_t len);
void rt_external_set(rt_cell *, void *, const rt_ops *);
void *rt_external_get(rt_cell *, const rt_ops *);
void *rt_take_external(rt_cell *, const rt_ops *);
void rt_opt(rt_cell *dst, rt_cell *item);
void rt_variant_ids(int32_t some, int32_t none, int32_t ok, int32_t err, int32_t invalid,
                    int32_t layout_mismatch, int32_t incomplete_coverage);
void prelude_matrix_from_values(rt_cell *dst, rt_cell *row_count, rt_cell *column_count, rt_cell *values);
void prelude_matrix_rows(rt_cell *dst, rt_cell *source);
void prelude_row_count(rt_cell *dst, rt_cell *rows);
void prelude_column_count(rt_cell *dst, rt_cell *rows);
void prelude_split_rows(rt_cell *dst, rt_cell *whole, rt_cell *index);
void prelude_take_row(rt_cell *dst, rt_cell *remaining);
void prelude_append_rows(rt_cell *dst, rt_cell *target, rt_cell *rows);
void prelude_recombine_rows(rt_cell *dst, rt_cell *left, rt_cell *right);
void prelude_try_row_layout(rt_cell *dst, rt_cell *rows, rt_cell *layout);
void prelude_element_mut(rt_cell *dst, rt_cell *rows, rt_cell *row_index, rt_cell *column);
void prelude_atomic(rt_cell *dst, rt_cell *initial);
void prelude_atomic_load(rt_cell *dst, rt_cell *cell);
void prelude_atomic_store(rt_cell *dst, rt_cell *cell, rt_cell *value);
void prelude_atomic_exchange(rt_cell *dst, rt_cell *cell, rt_cell *value);
void prelude_atomic_compare_exchange(rt_cell *dst, rt_cell *cell, rt_cell *expected, rt_cell *desired);
void prelude_atomic_fetch_add(rt_cell *dst, rt_cell *cell, rt_cell *amount, int32_t width, int32_t sign);
void prelude_atomic_fetch_sub(rt_cell *dst, rt_cell *cell, rt_cell *amount, int32_t width, int32_t sign);
void prelude_shared(rt_cell *dst, rt_cell *item);
void prelude_retain(rt_cell *dst, rt_cell *handle);
void prelude_try_claim(rt_cell *dst, rt_cell *handle);
void prelude_claim_mut(rt_cell *dst, rt_cell *claim);
void prelude_release(rt_cell *dst, rt_cell *owner);
void prelude_publish(rt_cell *dst, rt_cell *owner);
void prelude_abort(rt_cell *dst);
void rt_print_i64(int64_t value);
void prelude_print_i64(rt_cell *dst, rt_cell *value);
void prelude_print(rt_cell *dst, rt_cell *text);
void prelude_parse_i64(rt_cell *dst, rt_cell *text);
void prelude_array(rt_cell *dst);
void prelude_len(rt_cell *dst, rt_cell *source);
void prelude_push(rt_cell *dst, rt_cell *array, rt_cell *item_value);
void prelude_remove(rt_cell *dst, rt_cell *array, rt_cell *index);
void prelude_clear(rt_cell *dst, rt_cell *array);
void prelude_boxed(rt_cell *dst, rt_cell *payload);
void prelude_unbox(rt_cell *dst, rt_cell *owner);
void prelude_split_at(rt_cell *dst, rt_cell *whole, rt_cell *index);
void prelude_recombine_slices(rt_cell *dst, rt_cell *first, rt_cell *second);
_Noreturn void rt_abort(const char *reason);
uint64_t rt_unary(int op, int kind, uint64_t bits);
uint64_t rt_binary(int op, int kind, uint64_t left, uint64_t right);
uint64_t rt_cast(int from, int to, uint64_t bits);
#endif
