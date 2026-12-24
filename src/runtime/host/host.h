#pragma once
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

// Private to a host command. The C shim only sees typed arguments.
typedef struct {
    void *bytes;
    size_t size;
    uint64_t call, parameter;
    int written;
} sl_host_arg;

void sl_host_callback(sl_host_arg *, size_t, const sl_host_arg *, void *, size_t);
void sl_host_invoke(uint64_t body, sl_host_arg *args, sl_host_arg *out);
void sl_host_result(sl_host_arg *out, const void *data, size_t size);
