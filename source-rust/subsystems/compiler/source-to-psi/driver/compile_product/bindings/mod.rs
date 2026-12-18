// Admits and materializes native foreign bindings, exported data objects, and
// private callback slots declared by a Build for a Product.
// `native_binding_declarations.rs` resolves `Build::bind_native` operands and
// rejoins captured dependency intents over frozen `SyntaxTrees` and
// `ResolvedSideTable` via `BoundaryServices`; `native_bindings.rs` pairs those
// selections with their completed `NativeBuildEvaluation` receipts; and
// `native_export_data.rs` validates exported immutable `CLayout`/`LayoutStorage`
// constants, partitions `PrivateCallbackSlot` bindings from target
// `ProgramEntry` slots, and materializes `ExportedDataObject` buffers.

// This module stops at side-table validation and materialization; lowering
// boundary requirements to `BoundaryMachineId` and sealing per-target supplies
// onto the published Psi module happen in `compile_product.rs`.

pub mod native_binding_declarations;
pub(super) mod native_bindings;
pub(super) mod native_export_data;
