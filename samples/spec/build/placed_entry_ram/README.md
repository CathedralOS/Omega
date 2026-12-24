# Read and write a hosted program's register storage

The entry initializes status to 41 and transmit to 3. It lends the record to `start`, which reads the status through the declared layout, prints `41` followed by a newline, and writes 9 to transmit. After the loan ends, the entry checks both fields in the original record. [Program](main.omg) · [Expected stdout](expected_stdout.txt)

Run `omega run build.omg` to interpret the example or `./target/release/xtask sample-gate --filter samples/spec/build/placed_entry_ram` to compare Psi with the host executable. The Build grants its console dependency access to standard output. [Build](build.omg) · [Entry contract](../../../../wiki/spec/build/entry_roots.md#entry-shape-and-arrival-bridge)
