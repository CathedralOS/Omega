# Gamma

[Bootstrap stages](../README.md) · [Previous — Beta](../beta/README.md) · [Next — Delta](../delta/README.md)

| How a Gamma program runs | Source |
| --- | --- |
| Interpret | Beta compiles the [Gamma interpreter](interpreter/gamma_evaluator.beta) into Alpha tape. It reads a Gamma source program and its input. |
| Compile to Alpha | The [Alpha backend](compiler/alpha/alpha_backend.gamma) emits tape for the seed VM. |
| Compile to native | The [Linux x86-64 backend](compiler/linux_x86_64/native.gamma) emits ELF executables; the [macOS ARM64 backend](compiler/macos_arm64/native.gamma) and [macOS x86-64 backend](compiler/macos_x86_64/native.gamma) emit Mach-O executables; the [Windows x86-64 backend](compiler/windows_x86_64/native.gamma) emits PE32+ executables. |

Both compilers use the same [frontend](compiler/frontend.gamma) and [lowering](compiler/compiler.gamma). The interpreter can run the compiler's Gamma source to build its first executable. Once built, any host compiler can construct any target backend. [Language](LANGUAGE.md) · [Host and target measurements](../../wiki/development/bootstrap/gamma-hosts.md) · [macOS ARM64 notes](../../wiki/development/bootstrap/macos-arm64.md) · [macOS x86-64 notes](../../wiki/development/bootstrap/macos-x64.md)

The Alpha compiler emits plain instructions whenever they fit the 16,777,212-byte
stamp. For larger code it can put an Alpha decoder, an instruction dictionary
and the encoded program in that same stamp. The decoder expands the program
between the output buffer and pair heap, then runs it with the guest's stdin
at its original position. The expanded code is bounded at 128 MiB and the
complete tape must still fit the seed. [Format and replay](../../wiki/development/bootstrap/compiled-alpha.md#running-the-whole-omega-constructor-on-one-tape)

The native Linux compiler can build long-running construction programs with a bounded live pair heap. Its default profile charges every allocation. Select the live-storage profile when constructing the compiler that emits the program. [Linux construction options](../../tests/bootstrap/linux_x86_64/README.md#pair-storage)
