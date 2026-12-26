# Data passed between native stages

The [native pipeline](../README.md) transforms the program. The records
here describe what each stage receives or produces.

| Stage | Records |
| --- | --- |
| Admission | [Bound program](target-bound-program) |
| Selection | [Abstract operations](abstract-operations), [target operations](target-operations) and [selected instructions](selected-instructions/selected_instruction_program.omg) |
| Rewriting | [Analyses](selected-instructions/analyses) and [optimization records](optimization-records) |
| Allocation | [Post-allocation machine](post-allocation-machine) and [bound frames](bound-framed-machine) |
| Emission | [Machine code](machine-code/README.md), [object plans](object-file/object_plan.omg) and [published objects](object-file/published) |

## Records shared across stages

[Machine forms](machine-forms/opcodes.omg) define the opcode and operand tags shared by selection and binding. Stage 03 assigns physical registers and carries the [entry and import contract](machine-forms/entry.omg) into the bound program. Stage 04 reads these bound rows directly.

Follow a call through the [function identity](function-identity/function_identity.omg). For the values
passed to an operation, see [operands](operation-operands), [storage layout](structural-storage)
and [evidence](operation-evidence) about their origin and range.

[Target contracts](../targets) · [Rust representations](../../../../../source-rust/subsystems/compiler/psi-to-code/representations/README.md)
