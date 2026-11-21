#include <limits.h>
#include <sqlite3.h>
#include <stdint.h>
#include <string.h>

void *dbshim_open(void) {
    sqlite3 *db = NULL;
    if (sqlite3_open(":memory:", &db) == SQLITE_OK)
        return db;
    sqlite3_close(db);
    return NULL;
}

void dbshim_close(void *db) {
    sqlite3_close_v2(db);
}

void *dbshim_prepare(void *db, const uint8_t *sql, size_t size) {
    sqlite3_stmt *stmt = NULL;
    if (size > INT_MAX || sqlite3_prepare_v2(db, (const char *)sql, (int)size,
                                             &stmt, NULL) != SQLITE_OK)
        return NULL;
    return stmt;
}

void dbshim_finalize(void *stmt) {
    sqlite3_finalize(stmt);
}

int32_t dbshim_bind(void *stmt, const uint8_t *bytes, size_t size) {
    /* SQLite interprets a null blob pointer as SQL NULL, even for size zero. */
    const void *data = size == 0 ? (const void *)"" : bytes;
    return sqlite3_bind_blob64(stmt, 1, data, size, SQLITE_TRANSIENT);
}

_Bool dbshim_step_row(void *stmt) {
    return sqlite3_step(stmt) == SQLITE_ROW;
}

int32_t dbshim_read(void *stmt, uint8_t *dst, size_t capacity) {
    const void *blob = sqlite3_column_blob(stmt, 0);
    int size = sqlite3_column_bytes(stmt, 0);
    if (sqlite3_errcode(sqlite3_db_handle(stmt)) == SQLITE_NOMEM ||
        (size_t)size > capacity)
        return -1;
    if (size > 0)
        memcpy(dst, blob, (size_t)size);
    return size;
}
