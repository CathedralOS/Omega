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
./target/release/xtask sample-gate --filter samples/programs/systems/memory_scanner_patcher --no-cache
```

## Session and oracle

The client supplies command words and numeric arguments in source so both
runtimes receive identical input. Each scan returns a 2,320-byte record
(96 triples of u64 plus count and width). Scanning for zero fills every row
before the client loads its fixture.

| Command | Expected observation |
| --- | --- |
| `u8 52`, `u16 4660` | Both find 266, 1034, 4106 and 4126 |
| `aob 34 ?? AB`, `aob 35 ?? AB` | Two aligned matches and one unaligned match respectively |
| `changed`, `unchanged` | Two writable words change and two words stay at 4660 |
| `increased`, `decreased` | 1034 rises to 5000 and 4106 falls to 4000 |
| `decreased` on the changed set | Only 1034 drops from 5000 to 4900 |
| `freeze` and two ticks | Two repairs, then zero repairs |
| `undo`, `redo`, `patch` | Restore drift, reapply repairs and discard a replaced redo entry |

The three dereferences start at 256 and add 4, 6 and 10 to reach 1034.
The four-slot freeze list accepts non-overlapping edits that change a word.
Each repair consumes one of 16 journal entries. Full journals refuse new
edits. Undo and redo check the current word before moving the cursor.

Starting at 17, fold each scan count and its live triples in the order above
(excluding the initial capacity probe and the separate odd-address probe).
Multiply by 131 and add each field modulo 1,000,000,007. The scan subtotal
is 80,649,648. Folding the resolved address, final words 6000, 7000, 8123
and journal cursor 5 produces 715,490,388. Exit 1 identifies a scan or
mapping failure and exit 2 identifies a journal or final checksum failure.
