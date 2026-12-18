# Psi to code

The [hosted build](../../../application/project_build/source_to_native/application_image.omg)
and [saved-program driver](driver/saved_psi_to_native/saved_psi_to_native.omg)
share the [artifact bridge](driver/canonical_native_pipeline/psiart_to_canonical_native.omg).
The bridge lowers inspected machine bodies into the input for Stage 00.
When verification already produced the tables, the driver reuses them.

The [canonical driver](driver/canonical_native_pipeline/canonical_native_pipeline.omg)
routes the admitted abstract operations to the [Wasm emitter](targets/wasm/emit.omg)
or to instruction selection for a register target.

| Phase | First decision | Next owner |
| --- | --- | --- |
| [Admit](pipeline/00_admit) | Check the program and its providers | [Abstract operations](representations/abstract-operations) |
| [Select](pipeline/01_select/01_abstract-operations-to-selected-instructions) | Lower target operations and select instructions | [Rewrite selected instructions](pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites.omg) |
| [Allocate](pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/README.md) | Assign homes, spills and frames | [Bound machine](representations/bound-framed-machine) |
| [Emit](pipeline/03_emit/04_bound-framed-machine-to-image) | [Encode and place functions](pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/resolve_layout.omg) | [Emit the image](pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/image_emission.omg) |

[Representations](representations) holds the records crossing stages.
[Targets](targets) describes the machine and calling convention.
[Verification](verification) holds checks on admitted and published data.

The [target profile](targets/target/target_profile.omg) identifies the machine
model. Register targets follow the remaining stages in the table. Stack targets
consume the output of admission directly.

## Follow a register program

The [pipeline](driver/canonical_native_pipeline/canonical_native_pipeline.omg)
coordinates admission, instruction selection, rewrites, register allocation
and frame planning. The stages under [pipeline/](pipeline/) exchange the
program forms in [representations/](representations/).

[Integer carrier selection](pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scalar_graph/arithmetic_policies_and_shifts/integer_carrier.omg)
normalizes narrow inputs and wrapping results. The artifact bridge passes
the original values and count types without allocating scratch registers.

[Comparison selection](pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scalar_graph/boolean_value_and_conversion/compare.omg)
uses both operand types for extension and signedness. The abstract
operation always produces a boolean, including for mixed integer types.

A block passes arguments to each successor independently. Admission preserves
the argument and parameter pairs on the terminator. During selection,
[scalar edge transfers](pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/edge_transfers/construction/scalar_bindings.omg)
split conditional edges that carry values and save any register whose old
value a later copy still needs.

For Alpha, follow the [bound program](representations/bound-framed-machine/bound_framed_machine_program.omg)
into the [ISA encoder](targets/isa-alpha/README.md). This is where calls,
frame slots and branch targets become bytes in `omega-program.tape`.
The encoder receives the register assignments from the preceding stage.

## Follow a stack program

The [Wasm emitter](targets/wasm/emit.omg) reads typed signatures, operations, call operands
and edge bindings from the admitted program. The [stackifier](targets/wasm/lowering/cfg/structure.omg)
turns the [reachable graph](targets/wasm/lowering/cfg/graph.omg) into nested
blocks and loops. The emitter handles [parallel copies](targets/wasm/lowering/cfg/cfg_stackifier.omg)
before each transfer and uses a `br_table` over reachable blocks when the scopes cannot nest.

The [stack driver](driver/canonical_native_pipeline/stack.omg) admits the
selected scalar program once. For the four core Wasm targets it exports
`memory` and `_start`. The target sets the address width for
[linear memory](targets/wasm/binary/memory_arena_and_validator.omg)
and the stack and heap pointers. The process wrapper traps on a nonzero result.

On `wasm32_wasi_p2`, the process wrapper returns a success or error
discriminant. The [component encoder](targets/wasm/components/component_binary.omg)
lifts it into `wasi:cli/run@0.2.0`. Both commands and direct function exports
use a [core module](targets/wasm/core_module.omg) with private memory and
`cabi_realloc`. The [interface](targets/wasm/components/component_interface.omg)
provides the signature for both the binary and the WIT document. The CLI
writes the embedded `wit-world` bytes to `program.wit` beside `program.wasm`.

The Omega driver supports closed scalar applications without host imports.
For WASI provider imports and foreign shared libraries, see the
[Rust stack driver](../../../../source-rust/subsystems/compiler/psi-to-code/driver/stack.rs).

[Compiler map](../README.md) · [Rust driver](../../../../source-rust/subsystems/compiler/psi-to-code/driver/driver.rs)
