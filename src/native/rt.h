#pragma once
#include "foreign.h"
#include <stddef.h>
#include <stdint.h>

// Immutable, per-type metadata emitted by the compiler. Values never carry a
// dynamic type tag. Only an enum's own discriminant selects its live payload.
typedef struct sl_type sl_type;
typedef struct {
    const sl_type *type;
    size_t offset;
    uint32_t tag;  // Variant index + 1 for enum payloads, zero for records.
    uint32_t flag; // Offset of the field's initialization flags, or zero.
} sl_field;

// A record with a destructor starts with a live byte followed by one flag
// per independently initializable leaf. Plain nested records and inline
// arrays share the parent's flags. A nested destructor has its own header.
struct sl_type {
    size_t size;
    uint8_t kind;
    uint8_t trivial; // No loans, owned handles, or hooks in any inline component.
    uint8_t independent; // No loans or user hooks reachable through owned storage.
    uint32_t count;
    const sl_field *fields;
    void (*hook)(void *);
};

enum sl_kind {
    SL_SCALAR = 0, SL_REF = 1, SL_SLICE = 2, SL_RECORD = 3, SL_ENUM = 4,
    SL_INLINE = 5, SL_ARRAY = 6, SL_BOX = 7, SL_CLOSURE = 8, SL_GENERATOR = 9,
    SL_TASK = 10, SL_ATOMIC = 11, SL_SHARED = 12, SL_CLAIM = 13, SL_MATRIX = 14,
    SL_ROWS = 15, SL_INLINE_FRAME = 16
};

typedef struct {
    void *data;
    void *loan;
} sl_ref;

typedef struct {
    void *data;
    size_t len;
    void *origin;
    void *loan;
} sl_slice;

// The runtime visits the common prefix for loan tracking and cleanup.
// Only a checked contiguous projection can expose an ordinary sl_slice.
typedef struct {
    sl_slice view;
    size_t stride;
} sl_strided;

typedef struct {
    sl_slice source;
    size_t width, next;
} sl_lanes;

typedef struct {
    void *data;
    size_t len, capacity;
} sl_array;

typedef void (*sl_visit)(void *, const sl_type *, void *);
void sl_handle_drop(void *slot, uint32_t kind);
void sl_handle_copy(void *dst, void *src, uint32_t kind);
void sl_handle_visit(void *slot, uint32_t kind, sl_visit visit, void *context);
void sl_call(void *out, void *closure_slot, void **args);
// Foreign adapters call this before the first thread-affine operation.
void sl_scheduler_pin(void);

// Move and copy initialize vacant storage. Drop vacates the value in place.
void rt_drop(void *addr, const sl_type *type);
void rt_move(void *dst, void *src, const sl_type *type);
void rt_copy(void *dst, void *src, const sl_type *type);
void rt_cleanup(size_t count, void **roots, const sl_type **types, int32_t reverse);
void rt_opt(void *out, const sl_type *type, void *item);
void rt_variant_ids(int32_t some, int32_t none, int32_t ok, int32_t err, int32_t invalid,
                    int32_t mismatch, int32_t incomplete);

_Noreturn void rt_abort(const char *reason);
uint64_t rt_unary(int op, int kind, uint64_t bits);
uint64_t rt_binary(int op, int kind, uint64_t left, uint64_t right);
uint64_t rt_cast(int from, int to, uint64_t bits);

void rt_free_buffer(void *data);
void rt_array_init(sl_array *dst, size_t len, const sl_type *element);
void *rt_array_append(sl_array *array, const sl_type *element);
void rt_append_bytes(sl_array *array, const sl_type *element, const uint8_t *src, size_t count);
void *rt_box_data(void *slot);
void *rt_borrow_loan(void *parent, int32_t is_slice);
void rt_split_loans(const sl_slice *source, void *dst, const sl_type *pair);

// Each argument points to storage with its source type's concrete layout.
// The caller drops the arguments after the call, including temporary borrows.
typedef void sl_intrinsic(void *dst, const sl_type *dst_ty, const sl_type *item_ty, void **args);
sl_intrinsic prelude_remove, prelude_clear, prelude_boxed, prelude_unbox;
sl_intrinsic prelude_split_at, prelude_recombine_slices, prelude_parse_i64;
sl_intrinsic prelude___strided, prelude___strided_mut;
sl_intrinsic prelude___strided_len, prelude___strided_stride;
sl_intrinsic prelude___strided_select, prelude___strided_select_mut;
sl_intrinsic prelude___strided_slice, prelude___strided_slice_mut;
sl_intrinsic prelude___split_strided, prelude___lanes_mut, prelude___lane_count, prelude___split_lane;
sl_intrinsic prelude_matrix_from_values, prelude_matrix_rows;
sl_intrinsic prelude_row_count, prelude_column_count, prelude_split_rows;
sl_intrinsic prelude_take_row, prelude_append_rows, prelude_recombine_rows;
sl_intrinsic prelude_try_row_layout, prelude_element_mut;
sl_intrinsic prelude_atomic, prelude_atomic_load, prelude_atomic_store;
sl_intrinsic prelude_atomic_exchange, prelude_atomic_compare_exchange;
sl_intrinsic prelude_shared, prelude_retain, prelude_try_claim;
sl_intrinsic prelude_claim_mut, prelude_publish, prelude_release;
sl_intrinsic prelude_ffi_is_null;
void prelude_atomic_fetch_add(void *dst, const sl_type *dst_ty, const sl_type *item_ty,
                              void **args, int32_t sign);
void prelude_atomic_fetch_sub(void *dst, const sl_type *dst_ty, const sl_type *item_ty,
                              void **args, int32_t sign);
