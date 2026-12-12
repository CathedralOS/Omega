# Elapsed timer

From the repository root, compile and execute the authored program:

```sh
mbx run -p omega -- run samples/cli/systems/elapsed_timer/main.omg
```

Use Cargo when `mbx` is unavailable. The program prints a banner, waits for a
50 ms workload through `std::time`, verifies that the measured duration is at
least 50 ms, and prints the verified floor (`elapsed milliseconds: >= 00050`)
using its local UTF-8 byte buffer so native and Psi runs agree deterministically.
Its success exit is 70.

The macOS AArch64 host has the native TimeHost provider. Other declared targets
still depend on their respective native provider implementations.
