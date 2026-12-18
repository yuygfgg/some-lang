#ifndef SOME_LANG_NATIVE_CALLS_H
#define SOME_LANG_NATIVE_CALLS_H

#include "rt.h"

// The assembly gates pass three pointers. For an erased callable the arguments
// point at values in the callee's concrete layout and env is the closure slot.
typedef void (*sl_func)(void *out, void *env, void **args);
typedef int32_t (*sl_step)(void *frame, void *item);
typedef void (*sl_frame_cleanup)(void *frame);

void sl_closure(void *dst, sl_func body, const sl_type *layout, void **captures, int32_t copyable);
void *sl_capture(void *env, int32_t field);

void *sl_generator(void *dst, sl_step step, sl_frame_cleanup cleanup, const sl_type *layout);
void *sl_frame_local(void *frame, int32_t local);
int32_t sl_frame_state(void *frame);
void sl_frame_set_state(void *frame, int32_t state);
void sl_resume(void *out, void *generator_slot, void *item, const sl_type *out_ty);

void sl_spawn(void *out, void *work, const sl_type *result_ty);
void sl_spawn_sync(void *out, void *work, const sl_type *result_ty);
void sl_join(void *out, void *task_slot);
void *sl_scope_new(void);
void sl_scope_spawn(void *scope, void *work);
void sl_scope_spawn_sync(void *scope, void *work);
void sl_scope_close(void *scope);
// Internal check at a call site where the task can already suspend.
void sl_poll(void);
void sl_request_cancel(void *task_slot);
int32_t sl_cancel_requested(void);

#endif
