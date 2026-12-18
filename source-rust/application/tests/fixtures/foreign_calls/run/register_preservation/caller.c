#include "arguments.h"
#include <dlfcn.h>
#include <stdio.h>

extern uint64_t invoke(void *entry, const uint64_t *values,
                       const uint64_t *saved, uint64_t *observed);

int main(int count, char **paths) {
    if (count != 2) return 1;
    void *library = dlopen(paths[1], RTLD_NOW);
    void *entry = library ? dlsym(library, "round_trip") : NULL;
    if (!entry) {
        fprintf(stderr, "%s\n", dlerror());
        return 2;
    }
#ifdef __x86_64__
    const char *names[] = {"rbx", "r12", "r13", "r14", "r15"};
#else
    const char *names[] = {"x19", "x20", "x21", "x22", "x23",
                           "x24", "x25", "x26", "x27", "x28"};
#endif
    enum { registers = sizeof(names) / sizeof(names[0]) };
    uint64_t saved[registers], observed[registers] = {0};
    for (unsigned index = 0; index < registers; ++index)
        saved[index] = ~arguments[index];
    uint64_t result = invoke(entry, arguments, saved, observed);
    for (unsigned index = 0; index < registers; ++index) {
        if (observed[index] != saved[index]) {
            fprintf(stderr, "%s changed\n", names[index]);
            return 3;
        }
    }
    if (result != UINT64_MAX) return 4;
    return dlclose(library);
}
