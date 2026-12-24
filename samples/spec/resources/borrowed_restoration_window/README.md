# Borrowed storage restoration window

After `write_cell(@mutable cell)` returns, the owner can read the value the callee wrote to the same cell. In the field example the loan covers `holder.cell`, and the owner reads `holder.cell.value` afterward. Each invalid twin keeps a second mutable reference named `held` live across the write call by using it again afterward.

The write stores 100. The owner reads the updated value and tests both bounds before passing it to the state that subtracts 100. Exact unsigned subtraction needs the lower bound. The upper bound makes the runtime check discriminate the expected value from a larger one.

## Places

| Place | Positive Program | Reject Twin (invalid) | Transport Mechanism |
| --- | --- | --- | --- |
| root | [`main.omg`](main.omg) | — | canonical root witness with local cell mutated across borrow restoration window |
| local | [`local/main.omg`](local/main.omg) | [`invalid_local/main.omg`](invalid_local/main.omg) | local binding receives restored cell before reading value |
| field | [`field/main.omg`](field/main.omg) | [`invalid_field/main.omg`](invalid_field/main.omg) | the cell is stored in a record field and borrowed via projection |
| parameter | [`parameter/main.omg`](parameter/main.omg) | [`invalid_parameter/main.omg`](invalid_parameter/main.omg) | the restored cell is passed as an immutable borrow to an observer machine |
| call result | [`call_result/main.omg`](call_result/main.omg) | [`invalid_call_result/main.omg`](invalid_call_result/main.omg) | the restored cell is returned from a dedicated constructor machine |
| match join | [`match_join/main.omg`](match_join/main.omg) | [`invalid_match_join/main.omg`](invalid_match_join/main.omg) | both arms of a match expression read the value of the restored cell |
| const name | [`const_name/main.omg`](const_name/main.omg) | [`invalid_const_name/main.omg`](invalid_const_name/main.omg) | a named constant supplies the written value and subtraction bound |
| a nested machine | [`other_state/main.omg`](other_state/main.omg) | [`invalid_other_state/main.omg`](invalid_other_state/main.omg) | a state transition carries the restored value into a successor machine |
| another machine | [`other_machine/main.omg`](other_machine/main.omg) | [`invalid_other_machine/main.omg`](invalid_other_machine/main.omg) | a forwarding machine wraps the borrow restoration window |
| another target body | [`target_body/main.omg`](target_body/main.omg) | [`invalid_target_body/main.omg`](invalid_target_body/main.omg) | each hosted target provides a target-scoped machine body for the write call |

## Linux x86-64 qualification

Run the root, nine placements and nine invalid twins with the current-source compiler:

```sh
./target/release/xtask sample-gate --facts-core --filter borrowed_restoration_window --target linux_x86_64
```

At `e1610faceed006ce51a2c7ada9f258797620cbb6`, all ten positives exited 0 natively and returned unit in Psi. All nine twins were refused at the competing borrow with “while local borrow `held` is still active”. The field diagnostic identifies `@mutable holder.cell`, the forwarding call identifies `forward`, and the target-body diagnostic identifies the competing borrow of `@mutable cell`.

### Separate controls for owner access and arithmetic

- **Last use.** In a minimal machine, bind `held = @mutable cell`, write `held.value = 100u64`, then read `cell.value` through the owner. Source checking accepts the read. Adding only `held.value = 99u64` after the read keeps the loan live and produces “storage is observed outside its live exclusive reference” at the owner read.
- **Lower bound.** In a copy of the root, keep only `val <= 100u64` in the guard. With the original write of 100, the compiler can still infer the lower bound from the callee. Change only the write to 99 and source checking refuses `v - 100u64` in `done` because its operands are not provably in range. The borrow has already ended in both copies.
- **Guard alone.** Call a helper with both 100 and 99. If it enters the subtraction state on `v >= 100u64`, both calls type-check. Changing only the comparison to `v <= 100u64` sends 99 to the subtraction and the checker refuses that operation.

The target-body example binds separate entry machines and selects named implementations through Build. Its x86-64 entry checks tag 17 and its Arm entry checks tag 29. The Linux run above exercises the x86-64 selection. Earlier host measurements recorded a trap on Windows x86-64 and macOS Arm64 when the callee wrote 99 with the original two-sided guard, and exit 0 with the original write of 100.
