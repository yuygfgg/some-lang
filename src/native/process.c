#define _POSIX_C_SOURCE 200809L
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#include "process.h"
#include <errno.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

// Both entry points initialize the argument view before starting workers.
static size_t argument_count;
static char **arguments;

void sl_init_args(int argc, char **argv, int first) {
    if (argc > first) {
        argument_count = (size_t)(argc - first);
        arguments = argv + first;
    }
}

size_t some_env_arg_count(void) { return argument_count; }

// Return the required size including the terminator, or zero for absence.
// Copy only the payload. A short destination lets the caller query the size.
static int64_t copy_text(const char *text, uint8_t *out, size_t capacity) {
    if (!text) return 0;
    size_t n = strlen(text);
    if (n && n <= capacity) memcpy(out, text, n);
    return (int64_t)n + 1;
}

int64_t some_env_arg(size_t i, uint8_t *out, size_t capacity) {
    return copy_text(i < argument_count ? arguments[i] : NULL, out, capacity);
}

int64_t some_env_var(const uint8_t *name, size_t length, uint8_t *out, size_t capacity) {
    if (!length || length == SIZE_MAX || memchr(name, 0, length) || memchr(name, '=', length))
        return -EINVAL;
    char *key = malloc(length + 1);
    if (!key) return -ENOMEM;
    memcpy(key, name, length);
    key[length] = 0;
    int64_t result = copy_text(getenv(key), out, capacity);
    free(key);
    return result;
}

int64_t some_env_current_dir(uint8_t *out, size_t capacity) {
    char *path = getcwd(NULL, 0);
    if (!path) return -errno;
    int64_t result = copy_text(path, out, capacity);
    free(path);
    return result;
}

uint32_t some_os_pid(void) { return (uint32_t)getpid(); }
size_t some_os_cpu_count(void) {
    long count = sysconf(_SC_NPROCESSORS_ONLN);
    return count > 0 ? (size_t)count : 1;
}
_Bool some_os_is_darwin(void) {
#ifdef __APPLE__
    return 1;
#else
    return 0;
#endif
}
