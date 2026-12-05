# Crash-entry NaN equality

`maybe_ordered(value)` traps when `value == value`. The caller tests whether a local is NaN with `nan != nan`. Both programs call `maybe_ordered(observed)` on that branch. Only the initializer of `observed` changes.

| Program | Argument to the call | Expected result |
| --- | --- | --- |
| [Positive](local/main.omg) | A copy of the tested NaN | The caller can rule out the trap. The program returns the NaN and exits 0. |
| [Negative](invalid_local/main.omg) | `1.0f32` | The branch establishes a fact about `nan`. The finite argument still satisfies the trap guard, so the checker rejects the call. |

Both programs compute their NaN as `0.0f32 / 0.0f32`. The positive entry checks the returned value for unorderedness. If execution skips the call and takes the finite fallback, the entry traps.

The lowered-form checker still needs an explicit comparison to prove this call safe. To reproduce the open case, replace the entire transition in the positive `read_value` with `maybe_ordered(observed)`. [Checker task](../../../../TASKS.md#priority-human-set-only)

[IEEE equality](../../../../wiki/spec/terminal-psi/mathematical_values.md#float-equality-and-source-identity) · [Historical nine-place suite](https://github.com/CathedralOS/Omega/tree/86090d7/samples/cli/facts/extended/crash_entry_nan_equality)
