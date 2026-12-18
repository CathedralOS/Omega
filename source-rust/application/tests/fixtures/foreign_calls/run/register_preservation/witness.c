#include "arguments.h"
#include <stdio.h>

uint64_t check_arguments(uint64_t first, uint64_t second, uint64_t third,
                         uint64_t fourth, uint64_t fifth, uint64_t sixth,
                         uint64_t seventh, uint64_t eighth, uint64_t ninth,
                         uint64_t tenth, uint64_t eleventh, uint64_t twelfth) {
    const uint64_t actual[] = {first, second, third, fourth, fifth, sixth,
                               seventh, eighth, ninth, tenth, eleventh, twelfth};
    for (unsigned index = 0; index < 12; ++index) {
        if (actual[index] != arguments[index]) {
            fprintf(stderr, "wrong argument %u\n", index + 1);
            return 0;
        }
    }
    // Distinct complements make the expected XOR impossible with a missing
    // call, a reused result, or a truncated return value.
    static unsigned calls;
    const uint64_t pattern = UINT64_C(0x89abcdef01234567);
    return ++calls == 1 ? pattern : ~pattern;
}
