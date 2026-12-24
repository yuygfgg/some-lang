#ifndef SOME_LANG_IO_H
#define SOME_LANG_IO_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum sl_io_kind {
    SL_IO_READ, SL_IO_WRITE, SL_IO_OPEN, SL_IO_CLOSE, SL_IO_READABLE, SL_IO_WRITABLE,
    SL_IO_SEEK, SL_IO_LENGTH, SL_IO_TRUNCATE, SL_IO_SYNC
};

// Distinct from a negative OS errno, including ETIMEDOUT from the peer.
#define SL_IO_TIMED_OUT INT32_MIN

uint64_t sl_std_deadline_after_ms(uint32_t delay);
bool sl_std_deadline_expired(uint64_t deadline);
uint64_t sl_io_remaining_ns(uint64_t deadline);

typedef struct sl_io_request {
    void *done; /* Single-use native task ticket or retained host event. */
    enum sl_io_kind kind;
    int fd;
    void *bytes;
    size_t size;
    int64_t offset;
    int whence;
    bool socket;
    uint64_t deadline; /* Absolute monotonic nanoseconds, zero for no deadline. */
    int64_t result;
    struct sl_io_request *next;
} sl_io_request;

// True returns the final result in request->result. False requires submission.
bool sl_io_try_socket(sl_io_request *request);
int64_t sl_io_try_stream(sl_io_request *request, bool *retry);
void sl_io_complete(sl_io_request *request, int64_t result);
void sl_io_file_operation(void *context);

// The reactor owns each watch until it removes the kernel registration.
typedef struct sl_io_watch {
    sl_io_request *request;
    size_t heap_index;
#ifdef __linux__
    int fd;
    void *timer;
#endif
} sl_io_watch;

sl_io_watch *sl_io_watch_new(sl_io_request *request);
void sl_io_watch_free(sl_io_watch *watch);
// Only the reactor collects completions. Flush before the next kernel wait.
void sl_io_finish_watch(sl_io_watch *watch, int64_t result);
void sl_io_flush(void);
sl_io_watch *sl_io_earliest(void);

void sl_io_submit(sl_io_request *request);
void sl_io_drain(void);
void sl_io_start_peer(sl_io_request *request);

// Platform hooks for reactor notification, registration and file workers.
void sl_io_notify(void);
void sl_io_watch_stream(sl_io_request *request);
void sl_io_queue_file(sl_io_request *request);

int64_t some_fd_read(int32_t fd, uint8_t *dst, size_t size);
int64_t some_fd_write(int32_t fd, const uint8_t *src, size_t size);
int32_t some_fd_open(const uint8_t *path, size_t size, int32_t mode);
int32_t some_fd_close(int32_t fd);
#endif
