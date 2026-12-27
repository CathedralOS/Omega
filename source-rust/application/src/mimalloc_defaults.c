#include <mimalloc.h>

void omega_set_mimalloc_defaults(void) {
    // Keep freed pages available to subsequent compiler stages. Explicit
    // MIMALLOC_* settings take precedence over these defaults.
    mi_option_set_default(mi_option_purge_delay, -1);
    mi_option_set_default(mi_option_purge_decommits, 0);
#if defined(__linux__) && !defined(__ANDROID__)
    // Windows can warn when the process lacks SeLockMemoryPrivilege.
    mi_option_set_default(mi_option_allow_large_os_pages, 1);
#endif
}

#if defined(__linux__) && !defined(__ANDROID__)
void omega_set_mimalloc_check_defaults(void) {
    // A check can finish several independent target groups in one process.
    // Allow one second for reuse. Where transparent huge pages are available,
    // purge in whole huge pages so hot neighbouring allocations stay mapped.
    mi_option_set_default(mi_option_allow_thp, 2);
    mi_option_set_default(mi_option_purge_decommits, 1);
    mi_option_set_default(mi_option_purge_delay, 1000);
}
#endif
