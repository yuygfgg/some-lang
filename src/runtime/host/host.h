#pragma once
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

// Private to a host command. The C shim only sees typed arguments.
typedef struct {
    uint64_t bits, call, parameter;
    size_t size;
    uint8_t *bytes;
    int written;
    uint8_t empty;
} sl_host_arg;

uint64_t sl_host_callback(sl_host_arg *, size_t, const uint64_t *);
uint64_t sl_host_invoke(uint64_t body, sl_host_arg *args);
