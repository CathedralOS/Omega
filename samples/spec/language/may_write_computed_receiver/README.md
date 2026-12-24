# May-write computed receiver

A write through a returned mutable view changes the selected cell. A caller can still use the index stored in a disjoint cell. [Invocation contracts](../../../../wiki/spec/language/state_contracts.md)

- In the [local program](local/main.omg), `choose` returns a view of `chosen`. The accessor writes 9 to `chosen.held`. The program reads `items[other.held]` with `other.held` still 1 and checks that it gets 7.
- The [invalid twin](invalid_local/main.omg) changes the selection to `other`. The same write makes `other.held` equal to 9. Reading the four-element array must fail its index bound.

Run both with `./target/release/xtask sample-gate --filter may_write_computed_receiver`.
