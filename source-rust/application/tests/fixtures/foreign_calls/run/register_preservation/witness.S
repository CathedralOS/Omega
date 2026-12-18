// Check the incoming stack before a C prologue can change it. Tail branch
// with all twelve arguments intact, including the original stack slots.
.text
#if defined(__x86_64__)
.globl witness
witness:
    lea 8(%rsp), %rax
    test $15, %rax
    jne misaligned
    jmp check_arguments@PLT
misaligned:
    ud2
#else
#ifdef __APPLE__
.globl _witness
_witness:
#else
.globl witness
witness:
#endif
    mov x9, sp
    tst x9, #15
    b.ne misaligned
#ifdef __APPLE__
    b _check_arguments
#else
    b check_arguments
#endif
misaligned:
    brk #1
#endif
#ifndef __APPLE__
.section .note.GNU-stack,"",@progbits
#endif
