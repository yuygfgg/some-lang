#pragma once
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

// The generated adapters use only this subset of the native cell API.
typedef struct {
    uint64_t bits, call, parameter;
    size_t size;
    uint8_t *bytes;
    int written;
} rt_cell;

static inline uint64_t rt_bits(rt_cell *cell) { return cell->bits; }
static inline void rt_scalar(rt_cell *cell, uint64_t bits) { cell->bits = bits; }
static inline void rt_cleanup(size_t count, rt_cell **cells) {
    (void)count;
    (void)cells;
}
static inline uint8_t *rt_ffi_read_bytes(rt_cell *cell, size_t *size) {
    *size = cell->size;
    uint8_t *copy = malloc(*size ? *size : 1);
    if (!copy)
        abort();
    if (*size)
        memcpy(copy, cell->bytes, *size);
    return copy;
}
static inline void rt_ffi_write_bytes(rt_cell *cell, const uint8_t *copy) {
    if (cell->size)
        memcpy(cell->bytes, copy, cell->size);
    cell->written = 1;
}
uint64_t rt_ffi_callback(rt_cell *, size_t, const uint64_t *, int);
void sl_host_invoke(uint64_t body, rt_cell *out, rt_cell **args);
