#![forbid(unsafe_code)]

// Finishes native stage 04 by preparing the `PreparedExecutionPlan` that instruction
// selection consumes. Preparation joins lowered target operations with
// the optimized program's accepted obligations and ownership facts, admitted boundary
// origins, interrupt installations, and the sealed module.
//
// Module layout:
// - `legalization/legalization.rs` coordinates plan preparation and validation.
// - `legalization/instruction.rs` and `legalization/control.rs` project retained target rows.
// - `legalization/source/source.rs` and `legalization/scalar_graph/mod.rs` own function
//   roster derivation, invariant block-parameter elimination, and boundary custody checks.
// - `installed_interrupts.rs` and `interrupt_installation.rs` join the target program
//   to its admitted interrupt installations.
// - `native_geometry.rs` caches closed scalar types and per-catalog structural layouts.
//
// Scope boundary: `verify_execution_plan` lives here as the trust-boundary validator
// (checking seal, header, callable facts, publication, closed types, ABIs, installations,
// boundary origins, and row-for-row re-derived legalized functions), but ordinary
// compilation never invokes it—it runs only on explicit validator requests and in tests.

pub(crate) mod native_geometry;
pub(crate) use legalized_operations::structural_inputs;

mod callable_bindings;
pub use callable_bindings::NativeCallableBindings;
mod callable_invocations;
pub(crate) use callable_invocations::CallableProjection;
pub use callable_invocations::PreparedCallableInvocations;
mod publication;
#[cfg(any(test, feature = "test-support"))]
pub use publication::capture_source_publication;
pub use publication::capture_source_publication_from_unit;

pub use crate::target_replay::BoundaryOriginFacts;

pub(crate) mod installed_interrupts;
pub(crate) mod interrupt_installation;
#[path = "legalization/legalization.rs"]
mod legalization;

pub(crate) use legalization::LegalizationError;
pub(crate) use legalization::seal_execution_plan;
pub(crate) use legalization::source::{Projection, ProjectionInputs};
pub use legalization::{
    LegalizationError as TargetOperationAuditError, PreparationEvidence, verify_execution_plan,
};
#[cfg(any(test, feature = "test-support"))]
pub use legalization::{prepare_execution_plan, verify_target_operation_plan_with_closed_module};
pub use native_geometry::accepted_types;

#[cfg(test)]
mod retained_row_projection;
