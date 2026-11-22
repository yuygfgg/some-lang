#include "stack_runtime.h"
.text
.globl _sl_test_entry
_sl_test_entry:
    leaq Lentry(%rip), %r11
    movq $24, %r10
    jmp _sl_stack_gate
Lentry:
    subq $24, %rsp
    movq %rsi, 8(%rsp)
Lstep:
    movq %rsp, %rdi
    movq 8(%rsp), %rsi
    xorl %edx, %edx
    leaq _sl_test_step(%rip), %rcx
    call _sl_on_worker_stack
    movq (%rsp), %rdi
    testq %rdi, %rdi
    jz Ldone
    call _sl_stack_suspend
    jmp Lstep
Ldone:
    addq $24, %rsp
    ret
