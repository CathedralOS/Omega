# External boundary contracts

Three requirements on one public trait bind directly to libc `abs`. Each requires an operand greater than the minimum signed 32-bit integer. The calls exercise a value read from a field, a literal, and a value forwarded to another state. The program exits 0 when the three results are 41, 39 and 37.

The Build supplies libc bindings for Linux x86-64 and macOS ARM64. Run the sample on either host with the sample gate.

```sh
mbx xtask sample-gate --filter samples/cli/probes/external_boundary_contracts
```
