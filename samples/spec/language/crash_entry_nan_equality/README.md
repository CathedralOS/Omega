# Crash-entry NaN equality

`maybe_ordered(value)` traps when `value == value`. Both callers invoke it directly. Only the initializer of `observed` changes.

| Program | Argument to the call | Expected result |
| --- | --- | --- |
| [Positive](local/main.omg) | The result of `0.0f32 / 0.0f32` | Division produces NaN. IEEE equality with itself is false, so the call returns. The entry checks the returned value for unorderedness and exits 0. |
| [Negative](invalid_local/main.omg) | `1.0f32` | IEEE equality with itself is true. The checker rejects the call because `read_value` does not declare the possible trap. |

[IEEE equality](../../../../wiki/spec/terminal-psi/mathematical_values.md#float-equality-and-source-identity) · [Historical nine-place suite](https://github.com/CathedralOS/Omega/tree/86090d7/samples/cli/facts/extended/crash_entry_nan_equality)
