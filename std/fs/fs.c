// POSIX paths are byte strings. Never pass an embedded zero to libc.
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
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

// A positive status reports a stale snapshot. Negative values are OS errors.
enum { CHANGED = 1 };
typedef struct {
    char target[PATH_MAX];
    char temporary[PATH_MAX];
    mode_t mode;
    bool existing, checked;
} replacement;

static int destination(replacement *file, const char *name) {
    struct stat st;
    if (lstat(name, &st) < 0) {
        if (errno != ENOENT) return -errno;
        if (file->checked) return CHANGED;
        strcpy(file->target, name);
        return 0;
    }
    // Keep a final symbolic link intact. Never replace a dangling link.
    if (S_ISLNK(st.st_mode)) {
        if (!realpath(name, file->target) || lstat(file->target, &st) < 0)
            return file->checked && errno == ENOENT ? CHANGED : -errno;
    } else {
        strcpy(file->target, name);
    }
    if (!S_ISREG(st.st_mode)) return -EINVAL;
    if (access(file->target, W_OK) < 0) return -errno;
    file->existing = true;
    file->mode = st.st_mode & 0777;
    return 0;
}

static int create_sibling(replacement *file) {
    const char *slash = strrchr(file->target, '/');
    size_t prefix = slash ? (size_t)(slash + 1 - file->target) : 0;
    // Keep the template distinct even if the requested name fits the pattern.
    const char *pattern = !strncmp(file->target + prefix, ".tmp-", 5) ? ".save-XXXXXX" : ".tmp-XXXXXX";
    if (prefix + strlen(pattern) >= PATH_MAX) return -ENAMETOOLONG;
    memcpy(file->temporary, file->target, prefix);
    strcpy(file->temporary + prefix, pattern);
    int fd = mkostemp(file->temporary, O_CLOEXEC);
    return fd < 0 ? -errno : fd;
}

SomeFsStage some_fs_stage(const uint8_t *src, size_t len, bool checked) {
    char name[PATH_MAX];
    int rc = path(name, src, len);
    if (rc) return (SomeFsStage){.status = rc};
    replacement *file = calloc(1, sizeof(*file));
    if (!file) return (SomeFsStage){.status = -ENOMEM};
    file->checked = checked;
    rc = destination(file, name);
    if (!rc) {
        int fd = create_sibling(file);
        if (fd >= 0) return (SomeFsStage){.handle = file, .fd = fd};
        rc = fd;
    }
    free(file);
    return (SomeFsStage){.status = rc};
}

int32_t some_fs_set_permissions(void *handle, int32_t fd) {
    replacement *file = handle;
    if (file->existing && fchmod(fd, file->mode) < 0) return -errno;
    return 0;
}

static int compare_contents(int fd, const char *name, const uint8_t *data, size_t size) {
    struct stat opened, current;
    if (fstat(fd, &opened) < 0) return -errno;
    if (!S_ISREG(opened.st_mode)) return -EINVAL;
    if ((uintmax_t)opened.st_size != size) return CHANGED;
    uint8_t buffer[4096];
    size_t pos = 0;
    while (pos < size) {
        ssize_t n = read(fd, buffer, sizeof(buffer));
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) return -errno;
        if (!n || (size_t)n > size - pos || memcmp(buffer, data + pos, n)) return CHANGED;
        pos += n;
    }
    // Detect a replacement or a length change during the comparison.
    if (lstat(name, &current) < 0) return errno == ENOENT ? CHANGED : -errno;
    return current.st_dev == opened.st_dev && current.st_ino == opened.st_ino &&
           current.st_size == opened.st_size ? 0 : CHANGED;
}

int32_t some_fs_commit(void *handle, const uint8_t *expected, size_t size) {
    replacement *file = handle;
    if (file->checked) {
        int fd;
        do {
            fd = open(file->target, O_RDONLY | O_NONBLOCK | O_NOFOLLOW | O_CLOEXEC);
        } while (fd < 0 && errno == EINTR);
        if (fd < 0) return errno == ENOENT ? CHANGED : -errno;
        int rc = compare_contents(fd, file->target, expected, size);
        if (close(fd) < 0 && !rc) return -errno;
        if (rc) return rc;
    }
    if (rename(file->temporary, file->target) < 0) return -errno;
    file->temporary[0] = 0;
    return 0;
}

void some_fs_release(void *handle) {
    replacement *file = handle;
    if (file->temporary[0]) unlink(file->temporary);
    free(file);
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
