// macOS arm64 Mach-O. A test task with a 32-byte frame selects a wait on the worker
// stack. A suspension always takes place back here on the task stack.
#include "stack_runtime.h"
.text
.p2align 2
.globl _sl_test_entry
_sl_test_entry:
    adr x16, Lentry
    mov x17, #32
    b _sl_stack_gate
Lentry:
    sub sp, sp, #32
    stp x29, x30, [sp, #16]
    add x29, sp, #16
    str x1, [sp, #8]
Lstep:
    mov x0, sp
    ldr x1, [sp, #8]
    mov x2, #0
    adrp x3, _sl_test_step@PAGE
    add x3, x3, _sl_test_step@PAGEOFF
    bl _sl_on_worker_stack
    ldr x0, [sp]
    cbz x0, Ldone
    bl _sl_stack_suspend
    b Lstep
Ldone:
    ldp x29, x30, [sp, #16]
    add sp, sp, #32
    ret
