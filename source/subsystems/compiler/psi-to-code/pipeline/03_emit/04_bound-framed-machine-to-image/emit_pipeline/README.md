# Native image emission

[Stage 04](../bound_framed_machine_to_image.omg) supplies a complete program to
[emit_batch](emit_pipeline.omg). The [canonical driver](../../../../driver/canonical_native_pipeline/canonical_native_pipeline.omg)
can supply successive batches. The caller owns the text, patch tables and output.
The entry point checks continuation state before dispatching a batch.
External calls and image writers read the bound program’s import table. A continuation must retain the same declarations, names and runtime metadata as the first batch.

- [Alpha](alpha_image.omg) emits tape bytes, resolves the entry and finalizes the image.
- [Hosted emission](hosted_image.omg) walks functions and blocks. It records offsets
  and defers [branch and call patches](patches.omg) until their targets are known.
  [Container dispatch](container.omg) hands the patched text to the
  [ELF](../image-elf/static_executable.omg), [PE](../image-pe/emit_pe.omg) or
  [Mach-O](../image-macho/emit_macho.omg) writer.

On AArch64, [external calls](arm64_instructions.omg) use up to six register arguments
for Linux syscalls and up to eight for macOS imports. Linux exits use `exit_group`.
The Mach-O planner assigns each import a pointer slot before [container dispatch](container.omg)
patches the page and load offsets for calls through X16, including `_exit`.

## Inside a hosted function

The [frame encoder](frames.omg) handles saved registers, parameters and spills.
The [call encoder](calls.omg) stages arguments and transfers results. Both use the
[text buffer](text_buffer.omg) to track capacity and encoding failures.

| Decision | Implementation |
| --- | --- |
| Instruction encoding by architecture | [x86-64](x86_instructions.omg) and [AArch64](arm64_instructions.omg) |
| Integer and packed transfers | [Shared forms](instruction_forms.omg), [x86 integer](x86_integer.omg), [AArch64 integer](arm64_integer.omg) |
| Operand and opcode encoding | [x86 memory and moves](x86_memory_forms.omg), [AArch64 opcodes](arm64_opcodes.omg) |
| Block exits | [Terminators](terminators.omg), [condition codes](conditions.omg), [x86 flag liveness](x86_flags.omg) |
| Stack demand | [Hosted stack](hosted_stack.omg) |

The [package build](build.omg) registers the [emission tests](emit_pipeline_test.omg).
The [stage wiring tests](../stage04_emit_wiring_test.omg) exercise the caller.
