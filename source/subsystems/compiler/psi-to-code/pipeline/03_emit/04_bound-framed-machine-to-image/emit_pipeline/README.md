# Native image emission

[Stage 04](../bound_framed_machine_to_image.omg) supplies a complete program to
[emit_batch](emit_pipeline.omg). The [canonical driver](../../../../driver/canonical_native_pipeline/canonical_native_pipeline.omg)
can supply successive batches. The caller owns the text, patch tables and output.
The entry point checks continuation state before dispatching a batch.
External calls and image writers read the bound program’s import table. A continuation must retain the same declarations, names and runtime metadata as the first batch.

- [Alpha](image/alpha_image.omg) emits tape bytes, resolves the entry and finalizes the image.
- [Hosted emission](image/hosted_image.omg) walks functions and blocks. It records offsets
  and defers [branch and call patches](image/patches.omg) until their targets are known.
  [Container dispatch](image/container.omg) hands the patched text to the
  [ELF](../image-elf/static_executable.omg), [PE](../image-pe/emit_pe.omg) or
  [Mach-O](../image-macho/emit_macho.omg) writer.

On AArch64, [external calls](arm64/arm64_instructions.omg) use up to six register arguments
for Linux syscalls and up to eight for macOS imports. Linux exits use `exit_group`.
The Mach-O planner assigns each import a pointer slot before [container dispatch](image/container.omg)
patches the page and load offsets for calls through X16, including `_exit`.

## Inside a hosted function

The [body encoder](image/body_batch.omg) groups independent register, immediate,
address and copy fields in sixteen lanes. It writes the encodings back to their
instruction slots. Hosted emission then publishes each pair of reloads, the
instruction and its result store in program order. Calls and branch patches
still use the byte offsets of that ordered stream.

The [frame encoder](lowering/frames.omg) handles saved registers, parameters and frame layout.
The [call encoder](lowering/calls.omg) stages arguments and transfers results. Both use the
[text buffer](image/text_buffer.omg) to track capacity and encoding failures.

| Room | Contents |
| --- | --- |
| `image/` | [Alpha](image/alpha_image.omg), [hosted emission](image/hosted_image.omg), [container dispatch](image/container.omg), [hosted stack](image/hosted_stack.omg), [patches](image/patches.omg), [text buffer](image/text_buffer.omg) |
| `lowering/` | [Frames](lowering/frames.omg), [calls](lowering/calls.omg), [terminators](lowering/terminators.omg), [condition codes](lowering/conditions.omg), [shared instruction forms](lowering/instruction_forms.omg) |
| `x86/` | [x86-64 instructions](x86/x86_instructions.omg), [x86 integer](x86/x86_integer.omg), [x86 memory and moves](x86/x86_memory_forms.omg), [x86 flag liveness](x86/x86_flags.omg) |
| `arm64/` | [AArch64 instructions](arm64/arm64_instructions.omg), [AArch64 integer](arm64/arm64_integer.omg), [AArch64 opcodes](arm64/arm64_opcodes.omg) |

The [package build](build.omg) registers the [emission tests](emit_pipeline_test.omg).
The [stage wiring tests](../stage04_emit_wiring_test.omg) exercise the caller.
