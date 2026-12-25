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

## Alpha memory layout

The Alpha backend emits one flat, directly executable tape. The current
compiler's 128 MiB output buffer bounds its code generation. At runtime
the tape starts at zero, the return stack grows down from 256 MiB, sealed
input occupies up to 256–512 MiB (268,435,455 bytes), the 128 MiB output
buffer sits at 512–640 MiB, and the 96 MiB value stack sits at 640–736 MiB
below the pair heap at 768 MiB. Native backends keep their own
value stack base. [Constructor replay](../../../wiki/development/bootstrap/compiled-alpha.md#running-the-whole-omega-constructor-on-one-tape)
