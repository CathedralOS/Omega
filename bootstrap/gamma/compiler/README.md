# Compiling Gamma

[Gamma](../README.md) · [Interpreter](../interpreter/) · [Next language — Delta](../../delta/)

[frontend.gamma](frontend.gamma) reads and checks Gamma. [compiler.gamma](compiler.gamma) lowers the program. Choose an output for that same program.

| Output | Backend |
| --- | --- |
| Alpha tape | [alpha_backend.gamma](alpha/alpha_backend.gamma) |
| Linux ELF | [linux_x86_64](linux_x86_64/native.gamma) |
| macOS ARM64 Mach-O | [macos_arm64](macos_arm64/native.gamma) |
| macOS x86-64 Mach-O | [macos_x86_64](macos_x86_64/native.gamma) |
| Windows PE | [windows_x86_64](windows_x86_64/native.gamma) |

[Host and target comparisons](../../../wiki/development/bootstrap/gamma-hosts.md)

## Linux x86-64 pair storage

Delta pattern matches often select several nested pair members from one
local. The Linux emitter keeps the intermediate offsets in a register.
It checks the stack limit before the first load and the pair tag before
every projection. Only consecutive projections can share that register.
A call or branch ends the sequence.

The [Linux backend](linux_x86_64/native.gamma) allocates immutable pairs in
an 8 MiB nursery. A minor collection follows tagged stack roots and copies
young survivors once. Old pairs cannot point into the nursery. The next
full collection is due after the old region grows by one quarter of the
previous live size plus 64 MiB, or sooner if the live policy cannot reserve
a whole nursery for promotion.

A full collection marks both generations from the stack. It uses the first
tag of each marked pair for a worklist link, then for the new offset. Bit
zero preserves the child tag throughout. The collector patches all live
references before moving any pair. It slides old survivors down first
and appends young survivors in the space they leave. The second bank stays
untouched under the [live policy](linux_x86_64/pairs/live.gamma). The
[default policy](linux_x86_64/pairs/cumulative.gamma) still charges all
allocations, including those reclaimed by either collection.

## Alpha memory layout

The Alpha backend emits one flat, directly executable tape. The current
compiler's 128 MiB output buffer bounds its code generation. At runtime
the tape starts at zero, the return stack grows down from 256 MiB, sealed
input occupies up to 256–512 MiB (268,435,455 bytes), the 128 MiB output
buffer sits at 512–640 MiB, and the 96 MiB value stack sits at 640–736 MiB
below the pair heap at 768 MiB. Native backends keep their own
value stack base. [Constructor replay](../../../wiki/development/bootstrap/compiled-alpha.md#running-the-whole-omega-constructor-on-one-tape)
