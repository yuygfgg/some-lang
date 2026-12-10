#define _POSIX_C_SOURCE 200809L
#define _DARWIN_C_SOURCE
#include "io.h"
#include "some_event.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <stdbool.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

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

// Socket options are per operation. Pipe flags belong to the open file
// description. Both reactors serialize probes and restore the original
// flags before publishing the result.
int64_t sl_io_try_stream(sl_io_request *r, bool socket, bool *would_wait) {
    int flags = fcntl(r->fd, F_GETFL);
    if (flags < 0) return -errno;
    int64_t result;
    if (socket) {
        size_t size = r->size > SSIZE_MAX ? SSIZE_MAX : r->size;
        ssize_t n;
        do {
            n = r->kind == SL_IO_READ
                ? recv(r->fd, r->bytes, size, MSG_DONTWAIT)
                : send(r->fd, r->bytes, size, MSG_DONTWAIT | MSG_NOSIGNAL);
        } while (n < 0 && errno == EINTR);
        result = n < 0 ? -errno : n;
    } else {
        if (!(flags & O_NONBLOCK) && fcntl(r->fd, F_SETFL, flags | O_NONBLOCK) < 0)
            return -errno;
        result = r->kind == SL_IO_READ
            ? some_fd_read(r->fd, r->bytes, r->size)
            : some_fd_write(r->fd, r->bytes, r->size);
        if (!(flags & O_NONBLOCK) && fcntl(r->fd, F_SETFL, flags) < 0)
            return -errno;
    }
    *would_wait = !(flags & O_NONBLOCK) && result == -EAGAIN;
    return result;
}

enum sl_io_dispatch sl_io_begin(sl_io_request *r, bool *socket) {
    if (r->kind == SL_IO_READABLE || r->kind == SL_IO_WRITABLE) {
        if (fcntl(r->fd, F_GETFD) >= 0) return SL_IO_WATCH;
        sl_io_complete(r, -errno);
        return SL_IO_DONE;
    }
    // A blocking open may need a FIFO peer still in the submission queue.
    if (r->kind == SL_IO_OPEN) return SL_IO_PEER;
    if (r->kind == SL_IO_CLOSE) return SL_IO_FILE;
    struct stat st;
    if (fstat(r->fd, &st) < 0) {
        sl_io_complete(r, -errno);
        return SL_IO_DONE;
    }
    *socket = S_ISSOCK(st.st_mode);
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
