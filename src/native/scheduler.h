#ifndef SOME_LANG_NATIVE_SCHEDULER_H
#define SOME_LANG_NATIVE_SCHEDULER_H

#include "stack_runtime.h"

typedef struct sl_task sl_task;
typedef struct sl_scope sl_scope;

// These operations use the native stack. A non-null wait result transfers
// control through sl_stack_suspend after the caller returns to its task stack.
sl_task *sl_scheduler_spawn(sl_func entry, size_t result_size, void *work);
sl_task *sl_scheduler_spawn_sync(sl_func entry, size_t result_size, void *work);
sl_task_stack *sl_scheduler_wait(sl_task *child);
sl_task_stack *sl_scheduler_wait_event(void *event);
bool sl_scheduler_is_parallel(void);

// Each single-use ticket must be returned exactly once, possibly before
// the caller suspends. A batch may contain tickets from several pools.
sl_task_stack *sl_scheduler_park(void **ticket);
void sl_scheduler_resume(void *const *tickets, size_t count);

sl_task_stack *sl_scheduler_select(void *selector, int64_t *winner);
sl_scope *sl_scheduler_scope_new(void);
void sl_scheduler_scope_spawn(sl_scope *scope, sl_func entry, void *work, bool direct);
sl_task_stack *sl_scheduler_scope_wait(sl_scope *scope);
void sl_scheduler_take_result(sl_task *child, void *out);
void sl_scheduler_cancel(sl_task *task);
int32_t sl_scheduler_cancel_requested(void);
void sl_run_root(void *out, void *env, void **args, sl_func entry);

#endif
