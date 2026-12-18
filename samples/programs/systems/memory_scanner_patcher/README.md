# Memory scanner and patcher

Run a scripted console session against three 32-byte pages in an Omega array.
The program has no access to host process memory. Virtual addresses are 16-bit
and zero denotes a failed chain. Reads and writes must fit in one page.

* [Memory](memory/memory.omg) translates addresses and decodes little-endian values.
* [Scanner](scanner/scanner.omg) returns up to 96 rows. Each carries an address,
  the previous observation and the current observation. A next scan visits only
  surviving addresses and advances their baseline.
* [Journal](journal/journal.omg) stores reversible word writes and freeze targets.
* [CLI](cli/cli.omg) dispatches the commands exercised by [main.omg](main.omg).

Run both execution paths and the duplicate mutable borrow control from the repository root.

```sh
mbx xtask sample-gate --filter samples/programs/systems/memory_scanner_patcher --no-cache
```
