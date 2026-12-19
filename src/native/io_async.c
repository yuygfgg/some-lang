#define _POSIX_C_SOURCE 200809L
#define _DARWIN_C_SOURCE
#include "io.h"
#include "some_event.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <stdbool.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

static struct timespec read_clock(clockid_t clock) {
    struct timespec value;
    if (clock_gettime(clock, &value) != 0) abort();
    return value;
}

int64_t some_time_unix_ms(void) {
    struct timespec now = read_clock(CLOCK_REALTIME);
    return (int64_t)now.tv_sec * 1000 + now.tv_nsec / 1000000;
}

uint64_t some_time_monotonic_ns(void) {
#ifdef __APPLE__
    // Use the same clock as dispatch_time(DISPATCH_TIME_NOW, ...).
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
    struct timespec now = read_clock(CLOCK_MONOTONIC);
    return (uint64_t)now.tv_sec * 1000000000 + now.tv_nsec;
#endif
}

uint64_t sl_std_deadline_after_ms(uint32_t delay) {
    uint64_t deadline = some_time_monotonic_ns() + (uint64_t)delay * 1000000;
    return deadline ? deadline : 1;
}

uint64_t sl_io_remaining_ns(uint64_t deadline) {
    uint64_t now = some_time_monotonic_ns();
    return deadline > now ? deadline - now : 0;
}

bool sl_std_deadline_expired(uint64_t deadline) {
    return deadline && sl_io_remaining_ns(deadline) == 0;
}

void sl_io_complete(sl_io_request *request, int64_t result) {
    void *done = request->done;
    request->result = result;
    // The waiter can release its request while signal is still running.
    some_event_signal(done);
    some_event_release(done);
}

void sl_io_file_operation(void *context) {
    sl_io_request *r = context;
    int64_t result;
    switch (r->kind) {
    case SL_IO_OPEN:  result = some_fd_open(r->bytes, r->size, r->fd); break;
    case SL_IO_CLOSE: result = some_fd_close(r->fd); break;
    case SL_IO_READ:  result = some_fd_read(r->fd, r->bytes, r->size); break;
    case SL_IO_WRITE: result = some_fd_write(r->fd, r->bytes, r->size); break;
    case SL_IO_SEEK: {
        off_t pos = lseek(r->fd, r->offset, r->whence);
        result = pos == (off_t)-1 ? -errno : pos;
        break;
    }
    case SL_IO_LENGTH: {
        struct stat st;
        result = fstat(r->fd, &st) < 0 ? -errno : st.st_size;
        break;
    }
    case SL_IO_TRUNCATE:
    case SL_IO_SYNC: {
        int rc;
        do {
            rc = r->kind == SL_IO_SYNC ? fsync(r->fd) : ftruncate(r->fd, r->offset);
        } while (rc < 0 && errno == EINTR);
        result = rc < 0 ? -errno : 0;
        break;
    }
    case SL_IO_READABLE:
    case SL_IO_WRITABLE: {
        struct pollfd fd = { .fd = r->fd, .events = r->kind == SL_IO_READABLE ? POLLIN : POLLOUT };
        int n;
        do { n = poll(&fd, 1, -1); } while (n < 0 && errno == EINTR);
        result = n < 0 ? -errno : (fd.revents & POLLNVAL) ? -EBADF : 0;
        break;
    }
    default:          result = -EINVAL;
    }
    sl_io_complete(r, result);
}

// XNU's sosendcheck uses MSG_DONTWAIT for the send lock and MSG_NBIO
// for buffer space. The latter is in bsd/sys/socket_private.h only.
// Set both per call so a concurrent user of a dup keeps its blocking mode.
#ifdef __APPLE__
#define SL_MSG_NBIO 0x20000
#else
#define SL_MSG_NBIO 0
#endif

int64_t sl_io_try_stream(sl_io_request *r, bool socket, bool *would_wait) {
    if (sl_std_deadline_expired(r->deadline)) return SL_IO_TIMED_OUT;
    if (r->kind == SL_IO_READABLE || r->kind == SL_IO_WRITABLE) return 0;
    int flags = fcntl(r->fd, F_GETFL);
    if (flags < 0) return -errno;
    bool blocking = !(flags & O_NONBLOCK);
    int64_t result;
    if (socket) {
        size_t size = r->size > SSIZE_MAX ? SSIZE_MAX : r->size;
        ssize_t n;
        do {
            n = r->kind == SL_IO_READ
                ? recv(r->fd, r->bytes, size, MSG_DONTWAIT)
                : send(r->fd, r->bytes, size, MSG_DONTWAIT | SL_MSG_NBIO | MSG_NOSIGNAL);
        } while (n < 0 && errno == EINTR);
        result = n < 0 ? -errno : n;
    } else {
        // Only pipes need a temporary change to the file status flags.
        if (blocking && fcntl(r->fd, F_SETFL, flags | O_NONBLOCK) < 0) return -errno;
        result = r->kind == SL_IO_READ
            ? some_fd_read(r->fd, r->bytes, r->size)
            : some_fd_write(r->fd, r->bytes, r->size);
        if (blocking && fcntl(r->fd, F_SETFL, flags) < 0) return -errno;
    }
    *would_wait = blocking && result == -EAGAIN;
    return result;
}

enum sl_io_dispatch sl_io_begin(sl_io_request *r, bool *socket) {
    if (sl_std_deadline_expired(r->deadline)) {
        sl_io_complete(r, SL_IO_TIMED_OUT);
        return SL_IO_DONE;
    }
    // A blocking open may need a FIFO peer still in the submission queue.
    if (r->kind == SL_IO_OPEN) return SL_IO_PEER;
    switch (r->kind) {
    case SL_IO_CLOSE:
    case SL_IO_SEEK:
    case SL_IO_LENGTH:
    case SL_IO_TRUNCATE:
    case SL_IO_SYNC:
        return SL_IO_FILE;
    default:
        break;
    }
    struct stat st;
    if (fstat(r->fd, &st) < 0) {
        sl_io_complete(r, -errno);
        return SL_IO_DONE;
    }
    *socket = S_ISSOCK(st.st_mode);
    // Blocking file operations cannot give the caller its buffer back safely
    // until the kernel returns. Only offer deadlines for reactor-managed I/O.
    if (r->deadline && !*socket && !S_ISFIFO(st.st_mode)) {
        sl_io_complete(r, -ENOTSUP);
        return SL_IO_DONE;
    }
    if (r->kind == SL_IO_READABLE || r->kind == SL_IO_WRITABLE) return SL_IO_WATCH;
    if (*socket || S_ISFIFO(st.st_mode)) {
        bool retry = false;
        int64_t result = sl_io_try_stream(r, *socket, &retry);
        if (retry) return SL_IO_WATCH;
        sl_io_complete(r, result);
        return SL_IO_DONE;
    }
    // Let the kernel enforce terminal VMIN/VTIME on the original descriptor.
    return S_ISCHR(st.st_mode) && isatty(r->fd) ? SL_IO_PEER : SL_IO_FILE;
}
