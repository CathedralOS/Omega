#include <mimalloc.h>
#include <stdlib.h>

void omega_set_mimalloc_defaults(void) {
#if !defined(__APPLE__)
    mi_option_set_default(mi_option_purge_delay, 3600000);
    mi_option_set_default(mi_option_purge_decommits, 1);
#endif
#if defined(__linux__) && !defined(__ANDROID__)
    mi_option_set_default(mi_option_allow_large_os_pages, 1);
    mi_option_set_default(mi_option_allow_thp, 0);
#endif
}

void omega_collect_mimalloc(void) {
    mi_collect(true);
}
