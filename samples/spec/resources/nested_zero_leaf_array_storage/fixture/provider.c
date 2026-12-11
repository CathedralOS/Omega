#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32)
#define FIXTURE_EXPORT __declspec(dllexport)
#else
#define FIXTURE_EXPORT
#endif

/* The nested arrays occupy no storage between the two scalar fields. */
typedef struct {
    uint64_t before;
    uint64_t after;
} Packet;

_Static_assert(sizeof(Packet) == 16, "Packet size");
_Static_assert(_Alignof(Packet) == 8, "Packet alignment");
_Static_assert(offsetof(Packet, after) == 8, "Packet trailing field offset");

FIXTURE_EXPORT Packet zero_leaf_make(void) {
    return (Packet){.before = 17, .after = 31};
}

FIXTURE_EXPORT Packet zero_leaf_shift(Packet packet) {
    packet.before += 11;
    packet.after += 29;
    return packet;
}
