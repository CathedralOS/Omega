# Lend register storage from a hosted entry

The hosted entry initializes its own `Registers` record with status 41 and transmit 3. It lends a placed view to `start`. After the loan ends, the entry checks that the original record still contains status 41 and now contains transmit 9. [Entry contract](../../../../wiki/spec/build/entry_roots.md#entry-shape-and-arrival-bridge)

| Program | What it checks |
| --- | --- |
| [Root](main.omg) | The helper reads the status before writing the transmit field. |
| [Local](local/main.omg) | A local code value of 9 satisfies the write requirement. |
| [Invalid local](invalid_local/main.omg) | Changing the code to 8 fails that requirement at the call. |

Run the family with `./target/release/xtask sample-gate --filter samples/spec/build/installed_entry_storage`. Earlier host-injected allocations used a different entry contract. [Historical qualification](https://github.com/CathedralOS/Omega/blob/5fcd756f80db08756a1e95e6db1aab57eff40568/samples/spec/build/installed_entry_storage/README.md)
