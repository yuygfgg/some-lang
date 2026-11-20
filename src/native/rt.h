#ifndef SOME_LANG_RT_H
#define SOME_LANG_RT_H
#include <stdint.h>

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
void rt_bytes(rt_cell *, const unsigned char *, uint64_t len);
void rt_external_set(rt_cell *, void *, const rt_ops *);
void *rt_external_get(rt_cell *, const rt_ops *);
void *rt_take_external(rt_cell *, const rt_ops *);
void rt_opt(rt_cell *dst, rt_cell *item);
void rt_variant_ids(int32_t some, int32_t none, int32_t ok, int32_t err, int32_t invalid,
                    int32_t layout_mismatch, int32_t incomplete_coverage);
void rt_prim(const char *name, rt_cell *dst, rt_cell **args, uint64_t count, int32_t scalar_width,
             int32_t scalar_signed);
_Noreturn void rt_abort(const char *reason);
uint64_t rt_unary(int op, int kind, uint64_t bits);
uint64_t rt_binary(int op, int kind, uint64_t left, uint64_t right);
uint64_t rt_cast(int from, int to, uint64_t bits);
#endif
