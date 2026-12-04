# Trapping overflow

This program sets an `i32 in Trapping` to its maximum and increments it.
Successful execution means the overflow traps; reaching `exit_process(70)`
is a failure. The build binds `entry_start` for Windows x86-64, Linux x86-64, Linux ARM64 and macOS ARM64.

From the repository root, after completing the ordinary package review:

```sh
omega run samples/cli/probes/trapping_probe/build.omg
```

The interpreter must report a crash and exit 203. To verify the compiled
trap separately, build with `omega samples/cli/probes/trapping_probe/build.omg`,
launch the published image and check the host process status:

- macOS AArch64 and Linux AArch64: `SIGTRAP` (signal 5).
- Linux x86-64: `SIGILL` (signal 4).
- Windows x86-64: `STATUS_ILLEGAL_INSTRUCTION` (`0xC000001D`).

There is no program stdout. Compiler warnings that the computation always
overflows are expected. On Unix, check the signal delivered to the published program.

The sample gate reports `no-oracle` after package review. Use the two commands
above to check the interpreter crash and the native trap status.

Use `python` in PowerShell when that is the Python 3 executable.
