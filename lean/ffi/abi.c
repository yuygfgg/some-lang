// Only this translation unit depends on Lean's object layout. All compiler
// inputs are passed to Lean on the driver thread that initialized the runtime.
#include <lean/lean.h>

extern lean_obj_res initialize_someLang_SomeLang_Host(uint8_t builtin);

extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

LEAN_EXPORT void sl_thread_enter(void) {
    lean_initialize_thread();
}

LEAN_EXPORT void sl_thread_exit(void) {
    lean_finalize_thread();
}

LEAN_EXPORT lean_obj_res sl_initialize(void) {
    lean_object *result = initialize_someLang_SomeLang_Host(1);
    if (lean_io_result_is_ok(result)) {
        lean_io_mark_end_initialization();
        lean_init_task_manager_using(1);
    }
    return result;
}

LEAN_EXPORT lean_obj_res sl_nat(size_t n) {
    return lean_usize_to_nat(n);
}

LEAN_EXPORT lean_obj_res sl_string(const char *ptr, size_t len) {
    return lean_mk_string_from_bytes(ptr, len);
}

LEAN_EXPORT const char *sl_string_data(b_lean_obj_arg s) {
    return lean_string_cstr(s);
}

LEAN_EXPORT size_t sl_string_len(b_lean_obj_arg s) {
    return lean_string_size(s) - 1;
}

LEAN_EXPORT uint8_t sl_is_ok(b_lean_obj_arg result) {
    return lean_io_result_is_ok(result);
}

LEAN_EXPORT lean_obj_res sl_result(lean_obj_arg result) {
    lean_object *value = lean_ctor_get(result, 0);
    lean_inc(value);
    lean_dec(result);
    return value;
}

LEAN_EXPORT lean_obj_res sl_nil(void) {
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res sl_cons(lean_obj_arg head, lean_obj_arg tail) {
    lean_object *list = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(list, 0, head);
    lean_ctor_set(list, 1, tail);
    return list;
}

LEAN_EXPORT lean_obj_res sl_retain(b_lean_obj_arg value) {
    lean_inc(value);
    return value;
}

LEAN_EXPORT void sl_release(lean_obj_arg value) {
    lean_dec(value);
}
