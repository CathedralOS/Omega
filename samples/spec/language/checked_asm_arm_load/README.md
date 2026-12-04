# Load an Omega place in checked assembly

The AArch64 provider loads an Omega place containing 37 with `ldr`. The x86-64 provider reads the same place with `mov`. Both trap if the value read differs from 37. The invalid programs spell memory access with brackets, which the instruction contract rejects.

| Program | Expected exit 0 | Expected refusal |
| --- | --- | --- |
| Family entry | [Build](build.omg) | |
| Local | [Build](local/build.omg) | [bracketed memory operand](invalid_local/main.omg) |
| Target body | [Build](target_body/build.omg) | [bracketed memory operand](invalid_target_body/main.omg) |

The earlier placement cases and their qualification records are available in the [archived sample family](https://github.com/CathedralOS/Omega/tree/f18647a849ffda8fd93ca3a517f753ca5d32dae3/samples/cli/facts/extended/checked_asm_arm_load).
