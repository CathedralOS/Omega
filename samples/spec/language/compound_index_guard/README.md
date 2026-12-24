# Compound index guard

The program stores 7 in a 200-element grid at `b * 20 + a`. Both coordinates use wrapping `i32` arithmetic. The guard checks that the computed index is at least zero and less than 200 before removing its domain and using it to index the grid.

The [root](main.omg) reads the coordinates through the caller’s record. The [local variant](local/main.omg) binds them to locals and forwards them to the nested machine that performs the store. Both programs supply `a = 15` and `b = 3`, then check that the caller sees 7 at index 75.

The [invalid local variant](invalid_local/main.omg) removes only the upper bound. The store must also be safe for other callers of `guarded_store`, including one whose index is 200. Keeping initialization in `run_main` makes that distinction observable.

Run all three with `./target/release/xtask sample-gate --filter compound_index_guard`. The original verification record includes the archived placements and their cross-target runs. [Historical results](https://github.com/CathedralOS/Omega/blob/80e97c97d721a48a756fddef33b2a03c7308c3ff/samples/spec/language/compound_index_guard/README.md)
