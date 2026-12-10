#include "stack_runtime.h"
.text
.globl sl_test_entry
.type sl_test_entry, @function
sl_test_entry:
    leaq Lentry(%rip), %r11
    movq $24, %r10
    jmp sl_stack_gate
Lentry:
    subq $24, %rsp
    movq %rsi, 8(%rsp)
Lstep:
    movq %rsp, %rdi
    movq 8(%rsp), %rsi
    xorl %edx, %edx
    leaq sl_test_step(%rip), %rcx
    call sl_on_worker_stack
    movq (%rsp), %rdi
    testq %rdi, %rdi
    jz Ldone
    call sl_stack_suspend
    jmp Lstep
Ldone:
    addq $24, %rsp
    ret
.size sl_test_entry, .-sl_test_entry
.section .note.GNU-stack,"",@progbits
