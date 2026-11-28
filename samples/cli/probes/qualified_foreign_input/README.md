# Qualified foreign input

The program calls libc `abs` with five even arguments. Its public domain requires each argument to exceed the minimum signed 32-bit integer and have a zero low bit. The five calls pass a literal, a local, a field, a forwarded parameter and a value carried to a later state. The program exits 0 only when it observes 128, 126, 124, 122 and 120.

The boundary also requires the constant 6 to satisfy the same domain. The Build binds libc on Linux x86-64 and macOS ARM64.

```sh
mbx xtask sample-gate --filter samples/cli/probes/qualified_foreign_input
```
