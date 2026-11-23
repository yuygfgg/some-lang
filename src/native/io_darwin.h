#ifndef SOME_LANG_IO_DARWIN_H
#define SOME_LANG_IO_DARWIN_H

#include <stddef.h>
#include <stdint.h>

enum sl_io_kind { SL_IO_READ, SL_IO_WRITE, SL_IO_OPEN, SL_IO_CLOSE, SL_IO_READABLE, SL_IO_WRITABLE };

typedef struct sl_io_request {
    void *done;
    enum sl_io_kind kind;
    int fd;
    void *bytes;
    size_t size;
    int64_t result;
} sl_io_request;

void sl_io_submit(sl_io_request *request);

int64_t some_fd_read(int32_t fd, uint8_t *dst, size_t size);
int64_t some_fd_write(int32_t fd, const uint8_t *src, size_t size);
int32_t some_fd_open(const uint8_t *path, size_t size, int32_t mode);
int32_t some_fd_close(int32_t fd);
#endif
