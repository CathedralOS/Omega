# Checked assembly zero branch

The x86-64 loop subtracts one from `eax` and takes `jz done` when the counter reaches zero. Otherwise `repeat` jumps back to `loop`. Both cyclic labels rank `eax` with `terminates by`. The exit label requires zero and stores it in the output.

The invalid programs require one on entry to the zero exit. The compiler must diagnose the false register requirement at `done`.

| Program | Expected exit 0 | Expected refusal |
| --- | --- | --- |
| Family entry | [Build](build.omg) | |
| Local | [Build](local/build.omg) | [False exit requirement](invalid_local/main.omg) |
| Target body | [Build](target_body/build.omg) | [False exit requirement](invalid_target_body/main.omg) |

The earlier placement cases and their qualification records are available in the [archived sample family](https://github.com/CathedralOS/Omega/tree/f18647a849ffda8fd93ca3a517f753ca5d32dae3/samples/cli/facts/extended/checked_asm_zero_branch).
