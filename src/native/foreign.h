#pragma once

#if defined(__APPLE__) && defined(__arm64__)
void sl_check_signal_stack(void);
void sl_call_foreign(void *out, void *env, void **args, void (*call)(void *, void *, void **));
#else
static inline void sl_check_signal_stack(void) {}
#endif
