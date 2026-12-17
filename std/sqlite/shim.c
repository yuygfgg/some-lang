#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sqlite3.h>

// SQLite requires terminated strings for filenames, exec, and parameter names.
static int cstring(const uint8_t *bytes, size_t size, char **result) {
    if (size > INT_MAX) return SQLITE_TOOBIG;
    if (size && memchr(bytes, 0, size)) return SQLITE_MISUSE;
    *result = malloc(size + 1);
    if (!*result) return SQLITE_NOMEM;
    if (size) memcpy(*result, bytes, size);
    (*result)[size] = 0;
    return SQLITE_OK;
}

// Handle constructors return the primary SQLite result code in one byte.
void *dbshim_open(const uint8_t *path, size_t size, int32_t mode, uint8_t *code, size_t n) {
    if (n != 1) return NULL;
    char *name = NULL;
    sqlite3 *db = NULL;
    int rc = cstring(path, size, &name);
    if (rc == SQLITE_OK) {
        int flags = mode == 1 ? SQLITE_OPEN_READONLY : SQLITE_OPEN_READWRITE;
        if (mode == 0) flags |= SQLITE_OPEN_CREATE;
        rc = sqlite3_open_v2(name, &db, flags | SQLITE_OPEN_URI, NULL);
        free(name);
    }
    *code = (uint8_t)rc;
    if (rc == SQLITE_OK) return db;
    sqlite3_close_v2(db);
    return NULL;
}

int32_t dbshim_close(void *db) { return sqlite3_close_v2(db); }

int32_t dbshim_exec(void *db, const uint8_t *sql, size_t size) {
    char *text = NULL;
    int rc = cstring(sql, size, &text);
    if (rc != SQLITE_OK) return rc;
    rc = sqlite3_exec(db, text, NULL, NULL, NULL);
    free(text);
    return rc;
}

int32_t dbshim_busy_timeout(void *db, int64_t ms) {
    if (ms < 0 || ms > INT_MAX) return SQLITE_RANGE;
    return sqlite3_busy_timeout(db, (int)ms);
}
void dbshim_interrupt(void *db) { sqlite3_interrupt(db); }
int64_t dbshim_last_insert_rowid(void *db) { return sqlite3_last_insert_rowid(db); }
int64_t dbshim_changes(void *db) { return sqlite3_changes64(db); }
int64_t dbshim_total_changes(void *db) { return sqlite3_total_changes64(db); }

void *dbshim_prepare(void *db, const uint8_t *text, size_t size, _Bool single, uint8_t *code, size_t n) {
    if (n != 1) return NULL;
    sqlite3_stmt *stmt = NULL;
    int rc = SQLITE_MISUSE;
    if (size > INT_MAX) rc = SQLITE_TOOBIG;
    else if (size && !memchr(text, 0, size)) {
        const char *sql = (const char *)text;
        const char *tail = NULL;
        rc = sqlite3_prepare_v2(db, sql, (int)size, &stmt, &tail);
        if (rc == SQLITE_OK && !stmt) rc = SQLITE_MISUSE;
        if (rc == SQLITE_OK && single && tail < sql + size) {
            // Let SQLite distinguish trailing comments from a second statement.
            sqlite3_stmt *extra = NULL;
            int remaining = (int)(sql + size - tail);
            if (sqlite3_prepare_v2(db, tail, remaining, &extra, NULL) != SQLITE_OK || extra) {
                sqlite3_finalize(extra);
                sqlite3_finalize(stmt);
                stmt = NULL;
                rc = SQLITE_MISUSE;
            }
        }
    }
    *code = (uint8_t)rc;
    return stmt;
}

int32_t dbshim_finalize(void *s) { return sqlite3_finalize(s); }
int32_t dbshim_reset(void *s) { return sqlite3_reset(s); }
int32_t dbshim_clear_bindings(void *s) { return sqlite3_clear_bindings(s); }
int32_t dbshim_step(void *s) { return sqlite3_step(s); }
size_t dbshim_parameter_count(void *s) { return (size_t)sqlite3_bind_parameter_count(s); }

int64_t dbshim_parameter_index(void *s, const uint8_t *bytes, size_t size) {
    char *name = NULL;
    int rc = cstring(bytes, size, &name);
    if (rc != SQLITE_OK) return -rc;
    int index = sqlite3_bind_parameter_index(s, name);
    free(name);
    return index ? index - 1 : -SQLITE_RANGE;
}

// Zero is always an invalid native parameter index. SQLite reports SQLITE_RANGE.
static int parameter(size_t i) { return i < INT_MAX ? (int)i + 1 : 0; }
int32_t dbshim_bind_null(void *s, size_t i) { return sqlite3_bind_null(s, parameter(i)); }
int32_t dbshim_bind_i64(void *s, size_t i, int64_t v) { return sqlite3_bind_int64(s, parameter(i), v); }
int32_t dbshim_bind_f64(void *s, size_t i, double v) { return sqlite3_bind_double(s, parameter(i), v); }
int32_t dbshim_bind_text(void *s, size_t i, const uint8_t *v, size_t n) {
    return sqlite3_bind_text64(s, parameter(i), n ? (const char *)v : "", n, SQLITE_TRANSIENT, SQLITE_UTF8);
}
int32_t dbshim_bind_blob(void *s, size_t i, const uint8_t *v, size_t n) {
    return sqlite3_bind_blob64(s, parameter(i), n ? (const void *)v : "", n, SQLITE_TRANSIENT);
}

size_t dbshim_column_count(void *s) { return (size_t)sqlite3_column_count(s); }
int32_t dbshim_check_column(void *s, size_t i, _Bool row) {
    if (i >= (size_t)sqlite3_column_count(s)) return SQLITE_RANGE;
    if (row && sqlite3_data_count(s) == 0) return SQLITE_MISUSE;
    return SQLITE_OK;
}
int32_t dbshim_column_type(void *s, size_t i) { return sqlite3_column_type(s, (int)i); }
int64_t dbshim_column_i64(void *s, size_t i) { return sqlite3_column_int64(s, (int)i); }
double dbshim_column_f64(void *s, size_t i) { return sqlite3_column_double(s, (int)i); }

enum bytes_kind { COLUMN_NAME, COLUMN_TEXT, COLUMN_BLOB, PARAMETER_NAME };

// A read copies a prefix and returns the full length. A negative result is an error.
static int64_t copy_bytes(const void *src, size_t size, uint8_t *dst, size_t capacity) {
    size_t count = size < capacity ? size : capacity;
    if (count) memcpy(dst, src, count);
    return (int64_t)size;
}

int64_t dbshim_bytes(void *s, size_t index, int32_t kind, uint8_t *dst, size_t capacity) {
    if (kind == PARAMETER_NAME) {
        if (index >= dbshim_parameter_count(s)) return -SQLITE_RANGE;
        const char *name = sqlite3_bind_parameter_name(s, parameter(index));
        return name ? copy_bytes(name, strlen(name), dst, capacity) : 0;
    }
    int rc = dbshim_check_column(s, index, kind != COLUMN_NAME);
    if (rc != SQLITE_OK) return -rc;
    int i = (int)index;
    if (kind == COLUMN_NAME) {
        const char *name = sqlite3_column_name(s, i);
        return name ? copy_bytes(name, strlen(name), dst, capacity) : -SQLITE_NOMEM;
    }
    const void *value = kind == COLUMN_TEXT ? (const void *)sqlite3_column_text(s, i) : sqlite3_column_blob(s, i);
    if (!value && sqlite3_errcode(sqlite3_db_handle(s)) == SQLITE_NOMEM) return -SQLITE_NOMEM;
    int size = sqlite3_column_bytes(s, i);
    if (!value && size) return -SQLITE_NOMEM;
    return copy_bytes(value, (size_t)size, dst, capacity);
}

size_t dbshim_version(uint8_t *dst, size_t n) {
    const char *v = sqlite3_libversion();
    return (size_t)copy_bytes(v, strlen(v), dst, n);
}
size_t dbshim_error_message(int32_t code, uint8_t *dst, size_t n) {
    const char *msg = sqlite3_errstr(code);
    return (size_t)copy_bytes(msg, strlen(msg), dst, n);
}
size_t dbshim_db_message(void *db, uint8_t *dst, size_t n) {
    const char *msg = sqlite3_errmsg(db);
    return (size_t)copy_bytes(msg, strlen(msg), dst, n);
}
int32_t dbshim_error_offset(void *db) { return sqlite3_error_offset(db); }

_Bool dbshim_in_transaction(void *db) { return !sqlite3_get_autocommit(db); }
