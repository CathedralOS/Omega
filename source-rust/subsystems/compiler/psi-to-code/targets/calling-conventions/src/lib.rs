#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We normalize target calling conventions, boundary value classification,
// aggregate and Terminal storage layouts, callback materialization plans, and
// host operation bindings into one deterministic backend contract. Our
// `CallPlan`, `StatePlan`, and `BoundaryEntryPlan` vocabulary in `plans`
// defines how values travel across registers, outgoing stack slots, and
// caller-owned indirect copies, while `boundary_values` and `structural_shapes`
// classify public and structural value graphs under Microsoft x64, System V
// AMD64, AAPCS64 (generic and Darwin), RISC-V LP64D, Alpha, Wasm, and Linux
// syscall policies.

// We deliberately stop at normalized contracts and source-free value graphs: we
// do not evaluate source-authored policies or emit target instructions. Provider
// realization, foreign admission, and native lowering consume this single
// representation without re-running source evaluators or drifting on register
// banks, eightbyte classes, or callback slot identities. Emitted footprint and
// generated-entry evidence stay separate from boundary contract identity so
// register allocation or code-generation changes revalidate an implementation
// without altering its published requirement commitment.

// Start in `plans/plans.rs` for calling-plan, machine-state, and entry-evidence
// contracts, `boundary_values.rs` and `structural_shapes.rs` for recursive ABI
// value classification, and `aggregate_layout.rs` plus `terminal_layout.rs` for
// record and conventional sum storage geometry. Read
// `boundary_application/boundary_application.rs` and
// `callback_materializations.rs` for native parameter telescopes, callback slot
// commitments, and registrar binder joins; `host_operations.rs` for the host
// capability/operation catalog, external binding rows, and x86-64 interrupt
// gate address assembly; and `frame_unwind.rs` plus `process_entry.rs` for
// unwind steps and target process-entry arrivals. Cross-target ABI agreement
// against clang lives in `tests/clang_crosscheck.rs`.

pub(crate) use ::wire::codec_bytes;
pub(crate) use ::wire::digest_encoder;

/// LP64D scalar arguments use a0–a7 and fa0–fa7. The standard frame chain reserves s0.
pub const RISCV_ARGUMENT_REGISTERS: std::ops::Range<u8> = 10..18;
pub const RISCV_CALLEE_SAVED_REGISTERS: [u8; 12] = [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27];
pub const RISCV_FLOAT_ARGUMENT_REGISTERS: std::ops::Range<u8> = 10..18;
pub const RISCV_FLOAT_CALLEE_SAVED_REGISTERS: [u8; 12] =
    [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27];

const fn riscv_caller_saved(number: u8) -> bool {
    // ra, t0–t2, a0–a7 and t3–t6. Never allocate zero, sp, gp or tp.
    matches!(number, 1 | 5..=7 | 10..=17 | 28..=31)
}

const fn riscv_float_caller_saved(number: u8) -> bool {
    // ft0–ft7, fa0–fa7 and ft8–ft11. Callee-saved are fs0–fs11 (f8, f9, f18–f27).
    matches!(number, 0..=7 | 10..=17 | 28..=31)
}

/// Alpha passes eight volatile word arguments and returns a word in R0.
pub const ALPHA_ARGUMENT_REGISTERS: std::ops::Range<u8> = 16..24;
/// A callee saves and restores every register it uses in this bank.
pub const ALPHA_CALLEE_SAVED_REGISTERS: std::ops::Range<u8> = 24..32;
/// Other registers carry frame state, scratch values or staged arguments.
pub const ALPHA_ALLOCATABLE_REGISTERS: std::ops::Range<u8> =
    ALPHA_ARGUMENT_REGISTERS.start..ALPHA_CALLEE_SAVED_REGISTERS.end;

const fn alpha_caller_saved(number: u8) -> bool {
    // R1 and R2 hold the frame base and word stride across calls.
    !matches!(number, 1 | 2)
        && !(number >= ALPHA_CALLEE_SAVED_REGISTERS.start
            && number < ALPHA_CALLEE_SAVED_REGISTERS.end)
}

mod aggregate_layout;
mod borrowed_storage;
#[path = "boundary_application/boundary_application.rs"]
mod boundary_application;
mod boundary_values;
mod callback_materializations;
pub mod frame_unwind;
mod host_operations;
#[path = "plans/plans.rs"]
mod plans;
pub mod process_entry;
mod structural_shapes;
pub mod terminal_layout;
#[cfg(test)]
mod tests;
pub use structural_shapes::{InvalidStructuralShape, classified_boundary_shape};

pub use aggregate_layout::{
    ConventionalSumCaseLayout, ConventionalSumLayout, PackedFieldLayout,
    evaluate_conventional_sum_layout, evaluate_zero_sentinel_sum_layout,
};
pub use boundary_application::{
    BoundaryCallbackBinding, BoundaryCallbackLayout, BoundaryCallingApplication,
    BoundaryCallingApplicationCandidate, BoundaryNativeParameterGeometry,
    BoundaryNativeParameterShape, BoundaryOpaqueApplication, BoundarySignatureGeometry,
    CallbackDataGeometry, CallbackInlineFieldGeometry, CallbackSlotGeometry, NativeCallProjection,
    NativeParameterTelescope, PrivateCallbackPlacements, TerminalCallingTelescope,
    encode_private_callback_placements, validate_fresh_native_parameter_identity,
};
pub use boundary_values::{
    BoundaryOpaqueRepresentationMovementRole, BoundaryValueClass, BoundaryValueField,
    BoundaryValueGraph, BoundaryValueShape,
};
pub use callback_materializations::{
    BoundaryNativeParameterOrigin, CallbackBinderRequirement, CallbackMaterialization,
    CallbackMaterializationContext, CallbackRequirementId, LayoutPlanId, LayoutSlotId,
    NativeCallbackDemand, NativeParameterApplication, NativeParameterId, NativePlace,
    StaticMachineBinderId, callback_layout_field_slot_id, callback_layout_plan_id,
    callback_layout_slot_id, callback_nominal_report_fingerprint, callback_plan_laid_layout_id,
    callback_requirement_id, nominal_callback_native_parameter_id,
};
pub use host_operations::{
    ExternalBindingKind, ExternalBindingRow, FunctionFieldLocation, HostCapability, HostOperation,
    InterruptGateAddress, interrupt_gate_address,
};
pub use layout_plans::SumDiscriminantEncoding;
pub use plans::{
    BoundaryEntryPlan, BoundaryPlanResult, CANONICAL_ABI_MAX_FLAT_PARAMS,
    CANONICAL_ABI_MAX_FLAT_RESULTS, CallPlan, CallSignature, CallingPolicy, CallingPolicyRejection,
    EntryControl, EntryStack, GeneratedEntryControl, GeneratedEntryEvidence,
    GeneratedEntryInstruction, IndirectPointerLocation, MachineRegime, MachineRegister,
    MachineState, MachineStateSet, PlanDiagnostic, Preemption, RegisterSet, StateEffectsEvidence,
    StateFootprintEvidence, StatePlan, SystemVEightbyteClass, ValidatedBoundaryEntryPlan,
    ValueClass, ValueLocation, ValuePlacement, ValueShape, WasmCanonicalAbiEntryPlan,
    adapter_register_view_name, byte_size_at_offset_zero, encode_state_plan_identity,
    entry_bridge_scratch_candidates, evaluate_call_plan, evaluate_direct_only_call_plan,
    evaluate_ordinary_boundary_entry_plan, evaluate_wasm_canonical_abi_entry, gpr_code,
    indirect_result_return_register, is_vector_register, link_register, machine_state_for_register,
    requires_distinct_address_scratch, validate_boundary_entry_plan,
    validate_boundary_entry_plan_with_callback_materializations, validate_boundary_plan_result,
};

/// The admitted foreign ABI and scalar parameters required by one native adapter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeForeignBridgeRequest {
    pub target: target::NativeTarget, // Target platform for the foreign call adapter.
    pub foreign: ValidatedBoundaryEntryPlan, // Admitted native C boundary entry plan.
    pub scalar_parameters: Vec<Option<semantic_vocabulary::ScalarType>>, // Per-parameter scalar types for narrow sign extension.
}

/// Identifies an already published adapter for a host call. This value carries
/// no executable memory or library bytes. Only the sponsor owns those.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublishedForeignAdapterIdentity {
    pub bridge: NativeForeignBridgeRequest, // Admitted target and calling plan for the adapter.
    pub locator: target::NormalizedForeignLocator, // Foreign symbol/library locator bound by this adapter.
    pub application: [u8; 32], // Domain-separated commitment of the calling application.
    pub image_digest: [u8; 32], // Digest of the sponsor-owned executable image bytes.
}
