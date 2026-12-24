#define _DARWIN_C_SOURCE
#include "foreign.h"
#if defined(__APPLE__) && defined(__arm64__)
#include <errno.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static _Noreturn void fail(void) {
    fprintf(stderr, "some-lang: cannot recover signal stack after foreign call\n");
    exit(4);
}

// On affected Darwin arm64 systems longjmp restores SS_ONSTACK from a
// field that setjmp does not write. A zeroed buffer clears the stale bit.
// Keep the jump inside this frame. The caller checks the result.
static void clear_stale_onstack(void) {
    sigjmp_buf env = {0};
    if (!sigsetjmp(env, 1)) siglongjmp(env, 1);
}

void sl_check_signal_stack(void) {
    stack_t stack;
    if (sigaltstack(NULL, &stack)) fail();
    if (!(stack.ss_flags & SS_ONSTACK)) return;
    // A real signal handler must keep its stack active.
    if ((uintptr_t)&stack - (uintptr_t)stack.ss_sp < stack.ss_size) return;
    int saved = errno;
    clear_stale_onstack();
    if (sigaltstack(NULL, &stack) || (stack.ss_flags & SS_ONSTACK)) fail();
    errno = saved;
}

// The native gate runs this entire call on the OS stack. The task stack
// must not become active between the foreign return and the check.
void sl_call_foreign(void *out, void *env, void **args, void (*call)(void *, void *, void **)) {
    call(out, env, args);
    sl_check_signal_stack();
}
#endif
