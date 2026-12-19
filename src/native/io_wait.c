// This module is part of the checked task bitcode. The byte buffers belong
// to the caller's FFI adapter until the operation signals completion.
#include <stdbool.h>
#include <unistd.h>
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

static int64_t perform(sl_io_request *request) {
    request->done = some_event_new();
    sl_io_submit(request);
    sl_std_event_wait(request->done);
    some_event_release(request->done);
    return request->result;
}

int64_t sl_std_fd_read(int32_t fd, uint8_t *bytes, size_t size, uint64_t deadline) {
    return perform(&(sl_io_request){
        .kind = SL_IO_READ, .fd = fd, .bytes = bytes, .size = size, .deadline = deadline
    });
}

int64_t sl_std_fd_write(int32_t fd, const uint8_t *bytes, size_t size, uint64_t deadline) {
    return perform(&(sl_io_request){
        .kind = SL_IO_WRITE, .fd = fd, .bytes = (void *)bytes, .size = size, .deadline = deadline
    });
}

int32_t sl_std_fd_open(const uint8_t *path, size_t size, int32_t mode) {
    return (int32_t)perform(&(sl_io_request){
        .kind = SL_IO_OPEN, .fd = mode, .bytes = (void *)path, .size = size
    });
}

int32_t sl_std_fd_close(int32_t fd) {
    return (int32_t)perform(&(sl_io_request){ .kind = SL_IO_CLOSE, .fd = fd });
}

int32_t sl_std_fd_wait(int32_t fd, bool writable, uint64_t deadline) {
    return (int32_t)perform(&(sl_io_request){
        .kind = writable ? SL_IO_WRITABLE : SL_IO_READABLE, .fd = fd, .deadline = deadline
    });
}

int64_t sl_std_fd_seek(int32_t fd, int64_t offset, int32_t from) {
    int whence = from == 0 ? SEEK_SET : from == 1 ? SEEK_CUR : SEEK_END;
    return perform(&(sl_io_request){
        .kind = SL_IO_SEEK, .fd = fd, .offset = offset, .whence = whence
    });
}

int64_t sl_std_fd_length(int32_t fd) {
    return perform(&(sl_io_request){ .kind = SL_IO_LENGTH, .fd = fd });
}

int32_t sl_std_fd_set_len(int32_t fd, int64_t length) {
    return (int32_t)perform(&(sl_io_request){ .kind = SL_IO_TRUNCATE, .fd = fd, .offset = length });
}

int32_t sl_std_fd_sync_all(int32_t fd) {
    return (int32_t)perform(&(sl_io_request){ .kind = SL_IO_SYNC, .fd = fd });
}
