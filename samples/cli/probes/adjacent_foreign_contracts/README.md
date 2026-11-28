# Adjacent foreign contracts

Two adjacent libc requirements compute the absolute values of −41 and −39. A checked provider adds one to 41 under a contract with a parameter named `macos_arm64`. The program exits 0 when all three results match. The Build selects the checked provider and the libc bindings for Linux x86-64 or macOS ARM64.

```sh
mbx xtask sample-gate --filter samples/cli/probes/adjacent_foreign_contracts
```
