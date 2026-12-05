# Crash-entry integer representation views

These programs check whether an entry requirement can rule out a trap after reading the same bits through a signed integer view. In both programs, `read_bits` views its `u64` argument as `@i64`, copies the value into a local, and calls `maybe_zero`. That machine traps if its argument is zero.

The [root example](main.omg) and the [positive twin](local/main.omg) declare `requires value == 7`. The signed view also reads as 7, so the call is safe. The entry checks that it receives 7 back and exits 0.

The [negative program](invalid_local/main.omg) removes only that requirement. Although its entry still passes 7, `read_bits` can now be called with zero. The checker must report the uncovered trap at its call to `maybe_zero`. Both trap helpers declare their own effects.

[Reference recasts](../../../../wiki/spec/layouts/recasts.md) · [Crash contracts](../../../../wiki/spec/language/effects.md) · [Historical nine-place suite](https://github.com/CathedralOS/Omega/tree/86090d7/samples/cli/facts/extended/crash_entry_representation_view)
