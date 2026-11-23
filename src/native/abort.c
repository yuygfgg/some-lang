/* This native entry runs on the worker stack when called from a task. */
#define _DARWIN_C_SOURCE
#include "rt.h"
#include <dlfcn.h>
#include <inttypes.h>
#include <libunwind.h>
#include <mach-o/getsect.h>
#include <mach-o/ldsyms.h>
#include <mach-o/loader.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <uuid/uuid.h>

static void print_build_uuid(void) {
    const struct mach_header_64 *header = &_mh_execute_header;
    const struct load_command *cmd = (const void *)(header + 1);
    for (uint32_t i = 0; i < header->ncmds; ++i) {
        if (cmd->cmd == LC_UUID) {
            uuid_string_t text;
            uuid_unparse_upper(((const struct uuid_command *)cmd)->uuid, text);
            fprintf(stderr, "executable UUID: %s\n", text);
            return;
        }
        cmd = (const void *)((const char *)cmd + cmd->cmdsize);
    }
}

/* trace.rs emits section-relative offsets. Only code addresses can be negative. */
struct trace_function {
    int64_t code;
    uint32_t first_row, count;
};
struct trace_table {
    uint32_t count, rows, frames, strings;
    struct trace_function functions[];
};
struct trace_row {
    uint32_t start, end, frame;
};
struct trace_frame {
    uint32_t name, file, line, column, caller;
};

static uint32_t source_frame(const struct trace_table *table, uintptr_t pc) {
    uintptr_t base = (uintptr_t)table;
    const struct trace_row *all_rows = (const void *)(base + table->rows);
    for (size_t i = 0; i < table->count; ++i) {
        const struct trace_function *fn = &table->functions[i];
        uintptr_t offset = pc - (base + fn->code);
        const struct trace_row *rows = all_rows + fn->first_row;
        if (offset < rows[0].start || offset >= rows[fn->count - 1].end) continue;
        size_t lo = 0, hi = fn->count;
        while (lo < hi) {
            size_t mid = lo + (hi - lo) / 2;
            if (rows[mid].end <= offset) lo = mid + 1;
            else hi = mid;
        }
        if (rows[lo].start <= offset) return rows[lo].frame;
    }
    return 0;
}

static void print_source_frames(const struct trace_table *table, uintptr_t pc, size_t *count) {
    const char *base = (const char *)table;
    const struct trace_frame *frames = (const void *)(base + table->frames);
    const char *strings = base + table->strings;
    for (uint32_t id = source_frame(table, pc); id;) {
        const struct trace_frame *frame = &frames[id - 1];
        fprintf(stderr, "  %zu: %s\n     at %s:%u", (*count)++, strings + frame->name,
                strings + frame->file, frame->line);
        if (frame->column) fprintf(stderr, ":%u", frame->column);
        fputc('\n', stderr);
        id = frame->caller;
    }
}

static void print_native_frame(uintptr_t pc) {
    Dl_info image;
    if (dladdr((const void *)pc, &image)) {
        fprintf(stderr, "  %s + 0x%" PRIxPTR "  %s\n", image.dli_fname,
                pc - (uintptr_t)image.dli_fbase, image.dli_sname ? image.dli_sname : "?");
    } else {
        fprintf(stderr, "  0x%" PRIxPTR "\n", pc);
    }
}

static int print_frames(unw_context_t *context, const struct trace_table *table, size_t *count) {
    unw_cursor_t cursor;
    int status = unw_init_local(&cursor, context);
    if (status < 0) return status;
    while ((status = unw_step(&cursor)) > 0) {
        unw_word_t ip;
        status = unw_get_reg(&cursor, UNW_REG_IP, &ip);
        if (status < 0 || !ip) break;
        /* Return addresses can point at the next function or source line. */
        if (table) print_source_frames(table, ip - 1, count);
        else print_native_frame(ip - 1);
    }
    return status;
}

_Noreturn void rt_abort(const char *reason) {
    unw_context_t context;
    /* A closed output pipe must still allow the process to exit with code 3. */
    struct sigaction ignore_pipe = { .sa_handler = SIG_IGN };
    sigemptyset(&ignore_pipe.sa_mask);
    sigaction(SIGPIPE, &ignore_pipe, NULL);
    fflush(stdout);
    /* Concurrent aborts share stderr. Finish one report before process exit. */
    flockfile(stderr);
    fprintf(stderr, "program aborted: %s\n", reason);
    fputs("backtrace:\n", stderr);

    int status = unw_getcontext(&context);
    if (status == 0) {
        unsigned long size;
        const struct trace_table *table = (const void *)getsectiondata(
            &_mh_execute_header, "__TEXT", "__sl_trace", &size);
        size_t count = 0;
        if (table && size >= sizeof(*table) && table->count) status = print_frames(&context, table, &count);
        if (count == 0) {
            print_build_uuid();
            status = print_frames(&context, NULL, &count);
        }
    }
    if (status < 0) fprintf(stderr, "  [unwind error %d]\n", status);
    fflush(stderr);
    _Exit(3);
}
