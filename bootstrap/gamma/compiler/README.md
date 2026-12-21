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

## Fitting a program on Alpha

The Alpha backend emits plain instructions when they fit. Otherwise it
counts a [packed tape](../../../wiki/development/bootstrap/compiled-alpha.md#running-the-whole-omega-constructor-on-one-tape)
using instructions repeated in the first 4,096. A program can start with
small functions and use many more frame slots later. If the first count
exceeds the seed budget, the backend fills unused dictionary slots with
instructions that load low frame offsets into register 10. It skips
duplicates and counts once more. Both counts include the decoder and table.
An oversized result fails before any tape bytes are written.
