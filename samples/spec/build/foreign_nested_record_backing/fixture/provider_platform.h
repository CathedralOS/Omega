#ifndef RETENTION_PROVIDER_PLATFORM_H
#define RETENTION_PROVIDER_PLATFORM_H

#if defined(_MSC_VER) && !defined(__clang__)
#include <intrin.h>
#endif

#if defined(_WIN32) && !defined(RETENTION_FIXTURE_TEST)
#define RETENTION_EXPORT __declspec(dllexport)
#else
#define RETENTION_EXPORT
#endif

#if defined(_MSC_VER) && !defined(__clang__)
__declspec(noreturn)
#else
_Noreturn
#endif
static void invalid(void) {
#if defined(_WIN32) && (defined(_M_ARM64) || defined(__aarch64__))
    /* UDF #0 raises STATUS_ILLEGAL_INSTRUCTION on Windows ARM64. BRK can
       raise STATUS_BREAKPOINT instead. */
#if defined(_MSC_VER) && !defined(__clang__)
    __emit(0);
    __assume(0);
#else
    __asm__ volatile (".inst 0");
    __builtin_unreachable();
#endif
#elif defined(_MSC_VER) && !defined(__clang__)
    __ud2();
    __assume(0);
#else
    __builtin_trap();
#endif
}

#endif
