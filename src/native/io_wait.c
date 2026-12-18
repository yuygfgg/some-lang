// This module is part of the checked task bitcode. The byte buffers belong
// to the caller's FFI adapter until the operation signals completion.
#include <stdbool.h>
#ifndef SL_INTERPRETER_HOST
#include "scheduler.h"
#endif
#include "some_event.h"
#include "io.h"

#ifdef SL_INTERPRETER_HOST
void sl_std_event_wait(void *event);
#else
void sl_std_event_wait(void *event) {
    sl_task_stack *task = sl_scheduler_wait_event(event);
    if (task) sl_stack_suspend(task);
}

int64_t sl_std_selector_wait(void *selector) {
    int64_t winner;
    sl_task_stack *task = sl_scheduler_select(selector, &winner);
    if (task) sl_stack_suspend(task);
    return winner;
}

#endif

static int64_t perform(enum sl_io_kind kind, int fd, void *bytes, size_t size, uint64_t deadline) {
    sl_io_request request = {
        .done = some_event_new(), .kind = kind, .fd = fd, .bytes = bytes, .size = size,
        .deadline = deadline
    };
    sl_io_submit(&request);
    sl_std_event_wait(request.done);
    some_event_release(request.done);
    return request.result;
}

int64_t sl_std_fd_read(int32_t fd, uint8_t *bytes, size_t size, uint64_t deadline) {
    return perform(SL_IO_READ, fd, bytes, size, deadline);
}

int64_t sl_std_fd_write(int32_t fd, const uint8_t *bytes, size_t size, uint64_t deadline) {
    return perform(SL_IO_WRITE, fd, (void *)bytes, size, deadline);
}

int32_t sl_std_fd_open(const uint8_t *path, size_t size, int32_t mode) {
    return (int32_t)perform(SL_IO_OPEN, mode, (void *)path, size, 0);
}

int32_t sl_std_fd_close(int32_t fd) {
    return (int32_t)perform(SL_IO_CLOSE, fd, NULL, 0, 0);
}

int32_t sl_std_fd_wait(int32_t fd, bool writable, uint64_t deadline) {
    return (int32_t)perform(writable ? SL_IO_WRITABLE : SL_IO_READABLE, fd, NULL, 0, deadline);
}
