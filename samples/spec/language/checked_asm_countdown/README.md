# Checked assembly countdown

Both providers count down from two and store zero on completion. The x86-64 loop decrements `eax` and branches with `jnz`. The AArch64 loop subtracts into `w1`, moves the result to `w0` and branches with `b.ne`. Each loop ranks its counter with `terminates by`. The output starts at 99 so the caller can detect a skipped store.

The invalid programs require one on entry to the zero exit. The compiler must diagnose the false register requirement at `done`.

| Program | Expected exit 0 | Expected refusal |
| --- | --- | --- |
| Family entry | [Build](build.omg) | |
| Local | [Build](local/build.omg) | [False exit requirement](invalid_local/main.omg) |
| Target body | [Build](target_body/build.omg) | [False exit requirement](invalid_target_body/main.omg) |

The earlier placement cases and their qualification records are available in the [archived sample family](https://github.com/CathedralOS/Omega/tree/f18647a849ffda8fd93ca3a517f753ca5d32dae3/samples/cli/facts/extended/checked_asm_countdown).
