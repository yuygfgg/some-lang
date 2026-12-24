// POSIX paths are byte strings. Never pass an embedded zero to libc.
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static int path(char *out, const uint8_t *src, size_t len) {
    if (len >= PATH_MAX) return -ENAMETOOLONG;
    if (!len || memchr(src, 0, len)) return -EINVAL;
    memcpy(out, src, len);
    out[len] = 0;
    return 0;
}

enum { OTHER, REGULAR, DIRECTORY, SYMLINK };

SomeFsMetadata some_fs_metadata(const uint8_t *src, size_t len, bool follow) {
    char name[PATH_MAX];
    int rc = path(name, src, len);
    if (rc) return (SomeFsMetadata){.status = rc};
    struct stat st;
    if ((follow ? stat(name, &st) : lstat(name, &st)) < 0)
        return (SomeFsMetadata){.status = -errno};
    int kind = S_ISREG(st.st_mode) ? REGULAR : S_ISDIR(st.st_mode) ? DIRECTORY :
               S_ISLNK(st.st_mode) ? SYMLINK : OTHER;
    return (SomeFsMetadata){
        .kind = kind, .size = st.st_size, .mode = st.st_mode & 07777, .modified = st.st_mtime
    };
}

int32_t some_fs_exists(const uint8_t *src, size_t len) {
    char name[PATH_MAX];
    int rc = path(name, src, len);
    if (rc) return rc;
    struct stat st;
    if (stat(name, &st) == 0) return 1;
    return errno == ENOENT || errno == ENOTDIR ? 0 : -errno;
}

static int ensure_dir(const char *name) {
    if (mkdir(name, 0777) == 0) return 0;
    if (errno != EEXIST) return -errno;
    struct stat st;
    if (stat(name, &st) < 0) return -errno;
    return S_ISDIR(st.st_mode) ? 0 : -ENOTDIR;
}

int32_t some_fs_create_dir(const uint8_t *src, size_t len, bool parents) {
    char name[PATH_MAX];
    int rc = path(name, src, len);
    if (rc) return rc;
    if (!parents) return mkdir(name, 0777) < 0 ? -errno : 0;
    for (size_t i = 1; i < len; ++i) {
        if (name[i] != '/' || name[i - 1] == '/') continue;
        name[i] = 0;
        rc = ensure_dir(name);
        if (rc) return rc;
        name[i] = '/';
    }
    return ensure_dir(name);
}

int32_t some_fs_remove(const uint8_t *src, size_t len, bool directory) {
    char name[PATH_MAX];
    int rc = path(name, src, len);
    if (rc) return rc;
    return (directory ? rmdir(name) : unlink(name)) < 0 ? -errno : 0;
}

int32_t some_fs_rename(const uint8_t *src, size_t len, const uint8_t *dst, size_t size) {
    char from[PATH_MAX], to[PATH_MAX];
    int rc = path(from, src, len);
    if (!rc) rc = path(to, dst, size);
    if (rc) return rc;
    return rename(from, to) < 0 ? -errno : 0;
}

// Compare the opened files before the caller truncates the destination.
// This also handles hard links and paths that traverse symbolic links.
int32_t some_fs_copy_target(int32_t fd, const uint8_t *dst, size_t len) {
    char name[PATH_MAX];
    int rc = path(name, dst, len);
    if (rc) return rc;
    struct stat from, to;
    if (fstat(fd, &from) < 0) return -errno;
    if (!S_ISREG(from.st_mode)) return -EINVAL;
    int out;
    do {
        out = open(name, O_WRONLY | O_CREAT | O_CLOEXEC | O_NONBLOCK, 0666);
    } while (out < 0 && errno == EINTR);
    if (out < 0) return -errno;
    if (fstat(out, &to) < 0) rc = -errno;
    else if (!S_ISREG(to.st_mode) || (from.st_dev == to.st_dev && from.st_ino == to.st_ino))
        rc = -EINVAL;
    if (rc) {
        close(out);
        return rc;
    }
    return out;
}

SomeFsOpenDir some_fs_open_dir(const uint8_t *src, size_t len) {
    char name[PATH_MAX];
    int rc = path(name, src, len);
    if (rc) return (SomeFsOpenDir){.status = rc};
    DIR *dir = opendir(name);
    if (!dir) return (SomeFsOpenDir){.status = -errno};
    return (SomeFsOpenDir){.handle = dir};
}

int32_t some_fs_read_dir(void *dir, void (*visit)(void *, void *, size_t), void *context) {
    for (;;) {
        errno = 0;
        struct dirent *entry = readdir(dir);
        if (!entry) return -errno;
        char *name = entry->d_name;
        if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0) continue;
        visit(context, name, strlen(name));
        return 0;
    }
}

// A visit copies the name before the next readdir can invalidate it.
void some_fs_copy_name(void *name, uint8_t *out, size_t size) {
    if (strlen(name) == size) memcpy(out, name, size);
}

void some_fs_close_dir(void *dir) {
    closedir(dir);
}
