#include <mimalloc.h>

void omega_set_mimalloc_defaults(void) {
#if !defined(__APPLE__)
    // Reuse freed pages across stages. On macOS, keep mimalloc's timed
    // purge to limit swapping on machines with little memory.
    mi_option_set_default(mi_option_purge_delay, -1);
    mi_option_set_default(mi_option_purge_decommits, 0);
#endif
#if defined(__linux__) && !defined(__ANDROID__)
    // Windows can warn when the process lacks SeLockMemoryPrivilege.
    mi_option_set_default(mi_option_allow_large_os_pages, 1);
#endif
}
