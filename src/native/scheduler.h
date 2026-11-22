#ifndef SOME_LANG_NATIVE_SCHEDULER_H
#define SOME_LANG_NATIVE_SCHEDULER_H

#include "stack_runtime.h"

typedef struct sl_task sl_task;

// These operations use the native stack. A non-null wait result transfers
// control through sl_stack_suspend after the caller returns to its task stack.
sl_task *sl_scheduler_spawn(sl_func entry, rt_cell *result, rt_cell *work);
sl_task_stack *sl_scheduler_wait(sl_task *child);
sl_task_stack *sl_scheduler_wait_event(void *event);
sl_task_stack *sl_scheduler_select(void *selector, int64_t *winner);
rt_cell *sl_scheduler_take_result(sl_task *child);
void sl_scheduler_cancel(sl_task *task);
int32_t sl_scheduler_cancel_requested(void);
void sl_run_root(rt_cell *out, rt_cell *env, rt_cell **args, sl_func entry);

#endif
