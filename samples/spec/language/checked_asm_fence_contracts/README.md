# Checked fence contracts

The x86-64 provider executes `lfence`, `sfence` and `mfence`. The AArch64 provider executes `dmb ld`, `dmb st` and `dmb sy`. Both sequences preserve the input 37 and have no inferred register writes. The invalid programs declare a register clobber.

| Program | Expected exit 0 | Expected refusal |
| --- | --- | --- |
| Family entry | [Build](build.omg) | |
| Local | [Build](local/build.omg) | [authored register clobber](invalid_local/main.omg) |
| Target body | [Build](target_body/build.omg) | [authored register clobber](invalid_target_body/main.omg) |

The earlier placement cases and their qualification records are available in the [archived sample family](https://github.com/CathedralOS/Omega/tree/f18647a849ffda8fd93ca3a517f753ca5d32dae3/samples/cli/facts/extended/checked_asm_fence_contracts).
