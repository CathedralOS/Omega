# Crash-entry signed zero

The two programs differ only in the `Input` constant. Each passes it to `read_zero`, whose entry contract requires `value == Input`. The caller copies that value to a local and passes it to `maybe_nonzero`, which can trap when its argument compares unequal to positive zero.

| Program | Input | Expected result |
| --- | --- | --- |
| [Positive](local/main.omg) | `-0.0f32` | IEEE equality makes the trap guard false. The program exits 0 after checking that the returned value compares equal to positive zero and retains the negative-zero bit pattern. |
| [Negative](invalid_local/main.omg) | `1.0f32` | The guard is true. The checker rejects the call from `read_zero` to `maybe_nonzero` because the caller has no declared trap route. |

[IEEE equality and source identity](../../../../wiki/spec/terminal-psi/mathematical_values.md#float-equality-and-source-identity) · [Historical nine-place suite](https://github.com/CathedralOS/Omega/tree/86090d7/samples/cli/facts/extended/crash_entry_signed_zero)
