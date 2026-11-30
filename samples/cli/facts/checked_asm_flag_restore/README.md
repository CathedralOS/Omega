# Checked asm flag restore

Structured popfq restores a saved u64 flags place, and the explicit adjacent
`asm machine observed` block reads that place (`wiki/spec/language/assembly.md#explicit-control-flow`).
`sub` establishes ZF, `pushfq` stores bit 6, `popfq` restores it, and
`asm machine observed requires (saved & 64u64) == 64u64`.

Owning item: **CHECKED-ASM-LABEL-CONTRACTS**. The nine places bind
`linux_x86_64`, `windows_x86_64`, and `macos_x86_64`. On Windows x86_64 both
engines exit 0. Each reject twin uses a literal flags operand and rejects
because that literal is outside the saved-flags u64 operand class.

## Build-owned target-body migration

The `target_body` place carries no source target prefix. Its three x86-64
prefixed `restore` bodies became the requirement `SelectedRestore::restore`
with one ordinary implementation, `X86Restore`, selected for `linux_x86_64`,
`windows_x86_64` and `macos_x86_64` by explicit `Build::select_provider` rows
(`BUILD-OWNED-TARGET-SELECTION`). The assembly, its `MachineControl` reach,
the crash route and the exit oracle are unchanged; no AArch64 body exists, so
no tag check is needed. Observed with the optimized producer at `11bdd2fe41f`
on macOS x86-64: the positive exits 0 under the native/Psi comparison (native and
Terminal Psi agree), and the twin still rejects because integer literal `0` is
outside the saved-flags operand class. No compiler change was needed. The
other hosted targets were not executed here.
