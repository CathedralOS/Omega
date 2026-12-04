# Checked comparison preserves its operands

Each provider compares a register holding 37 with itself and branches on equality. The taken label requires the register to still hold 37. The other edge requires `false`. The invalid programs change the taken label’s requirement to zero.

| Program | Expected exit 0 | Expected refusal |
| --- | --- | --- |
| Local | [Build](local/build.omg) | [wrong preserved value](invalid_local/main.omg) |
| Target body | [Build](target_body/build.omg) | [wrong preserved value](invalid_target_body/main.omg) |

The earlier placement cases and their qualification records are available in the [archived sample family](https://github.com/CathedralOS/Omega/tree/f18647a849ffda8fd93ca3a517f753ca5d32dae3/samples/cli/facts/extended/checked_asm_compare_preserves).
