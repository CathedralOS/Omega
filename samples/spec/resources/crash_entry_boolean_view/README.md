# Crash-entry Boolean view

A shared [Boolean view](../../../../wiki/spec/language/numeric_values.md#width-indexed-booleans) of a byte accepts every bit pattern. The call to `maybe_clear` has a stricter requirement. Its `Trap` route remains possible whenever the observed value can be false.

The [immutable](main.omg) and [mutable](local/main.omg) locals carry the entry fact `byte.value == 128` through a `@bool8` read. Both programs must exit 0. Neither local changes before the call.

The [negative case](invalid_local/main.omg) drops that entry fact. Although the example caller passes 128, the public machine also accepts zero. Checking must reject the uncovered crash route at the call to `maybe_clear`.
