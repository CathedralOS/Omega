# Nested array element projection

A bound on `row.cells[idx]` justifies subtracting that element from `80u64`. The caller must establish both `idx < 4` and `row.cells[idx] <= 80` before it calls `read_and_sub`.

| Project | Expected result |
| --- | --- |
| [Direct projection](main.omg) | Reading index 2 of `[10, 20, 50, 80]` yields 50. The subtraction yields 30 and the program exits 0. |
| [Local copies](local/main.omg) | Copying the row and index into locals preserves the bound on the selected element. The program exits 0. |
| [Widened bound](invalid_local/main.omg) | A ceiling of 81 permits `80u64 - 81u64`. The checker rejects the subtraction that initializes `spare` in `read_and_sub`. |

The positive programs trap if the computed result differs from 30. Both bind their entries for the six hosted targets. Run the native/Psi comparison and the rejection check on the current host with this command.

```sh
./target/release/xtask sample-gate --filter samples/spec/language/nested_array_element_projection
```
