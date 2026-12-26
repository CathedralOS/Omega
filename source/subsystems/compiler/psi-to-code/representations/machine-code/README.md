# Machine code

Start with a [selected instruction](../selected-instructions/selected_instruction_program.omg)
and a [bound frame](../bound-framed-machine/bound_framed_machine_program.omg).
The [core package](core/build.omg) describes the intermediate records.
The encoding and layout modules share that package.

| Follow an instruction | Records | Next step |
| --- | --- | --- |
| Encode | [Image addresses and entry fixups](core/encoding/encoding_records.omg), [branches](core/encoding/branch_encoding.omg) and [imports](core/encoding/import_code.omg) | [Encoding admission](encoding-admission) |
| Locate within a function | [Relative layout](core/layout/layout.omg) and [relaxation policy](core/layout/relaxation_policy.omg) | [Layout requirements](core/layout/layout_requirements.omg) |
| Place in the image | [Fragments](core/fragments.omg) and [text offsets](core/layout/text_section.omg) | [Object plans](../object-file/object_plan.omg) |

For a call, read [arguments and fixups](core/calls.omg), [frame storage](core/storage_frames.omg)
and [boundary records](core/boundary.omg) together.

[Core tests](core/machine_code_test.omg) · [Rust records](../../../../../../source-rust/subsystems/compiler/psi-to-code/representations/machine-code/src/lib.rs) · [Native stages](../README.md)
