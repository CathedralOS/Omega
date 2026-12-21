# Data passed between native stages

The [native pipeline](../README.md) transforms the program. The records
here describe what each stage receives or produces.

| Stage | Records |
| --- | --- |
| Admission | [Host providers](admitted-native-inputs/host-providers), [provider demand](admitted-native-inputs/provider-demand) and [bound program](target-bound-program) |
| Selection | [Abstract operations](abstract-operations), [target operations](target-operations), [selected instructions](selected-instructions/selected_instruction_program.omg) and [selection handoff](selected-instructions/selection) |
| Rewriting | [Analyses](selected-instructions/analyses), [optimization records](optimization-records) and [published instructions](selected-instructions/published) |
| Allocation | [Register homes](register-homes), [post-allocation machine](post-allocation-machine) and [bound frames](bound-framed-machine) |
| Emission | [Machine code](machine-code/README.md) from [encoded](machine-code/encoded) and [placed](machine-code/placed) code, [object plans](object-file/object_plan.omg) and [published objects](object-file/published) |

## Records shared across stages

[Machine forms](machine-forms/opcodes.omg) define the opcode and operand tags shared by selection and binding. Stage 03 assigns physical registers and carries the [entry and import contract](machine-forms/entry.omg) into the bound program. Stage 04 reads these bound rows directly.

Follow a call through the [function identity](function-identity/function_identity.omg)
and [entry contract](program-entry-contracts/entry_signature.omg). For the values
passed to an operation, see [operands](operation-operands), [storage layout](structural-storage)
and [evidence](operation-evidence) about their origin and range.

[Target contracts](../targets) · [Rust representations](../../../../../source-rust/subsystems/compiler/psi-to-code/representations/README.md)
