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
