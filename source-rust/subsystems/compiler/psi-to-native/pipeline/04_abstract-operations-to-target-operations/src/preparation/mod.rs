#![forbid(unsafe_code)]

/*
We finish native stage 04 by preparing the execution plan that instruction
selection consumes. `prepare_execution_plan` joins the lowered target
operations with the optimized program's accepted obligations and ownership
facts, the admitted boundary origins and interrupt installations, and the
sealed module. Native stage 05 receives that `PreparedExecutionPlan`.

The same crate holds the plan validator. `verify_execution_plan` checks the
published plan's seal, header, callable facts, publication, closed types,
ABIs, installations, boundary origins, and target-to-source operation
correspondence, then re-derives the legalized functions from the target
operations and compares them row for row. Ordinary compilation never calls it;
it runs on an explicit validator request and in tests.
*/

/*
- `legalization.rs` coordinates preparation and validation.
- `legalization/instruction.rs` and `legalization/control.rs` prepare the plan from retained target rows.
- `legalization/source.rs` and `legalization/scalar_graph.rs` hold retained row projectors and boundary checks.
- `installed_interrupts.rs` and `interrupt_installation.rs` join the target program to its admitted interrupt installations.
*/

pub(crate) mod native_geometry;
pub(crate) use legalized_operations::structural_inputs;

mod callable_bindings;
pub use callable_bindings::NativeCallableBindings;
mod callable_invocations;
pub use callable_invocations::PreparedCallableInvocations;
mod publication;
pub use publication::capture_source_publication;

pub use crate::target_replay::BoundaryOriginFacts;

pub(crate) mod installed_interrupts;
pub(crate) mod interrupt_installation;
mod legalization;
#[path = "legalization/control.rs"]
mod legalization_control;
#[path = "legalization/instruction.rs"]
mod legalization_instruction;
#[path = "legalization/scalar_graph/mod.rs"]
mod legalization_scalar_graph;
#[path = "legalization/source/mod.rs"]
mod legalization_source;

pub(crate) use legalization::LegalizationError;
#[cfg(any(test, feature = "test-support"))]
pub use legalization::verify_target_operation_plan_with_closed_module;
pub use legalization::{
    LegalizationError as TargetOperationAuditError, PreparationEvidence, prepare_execution_plan,
    verify_execution_plan,
};
pub use native_geometry::accepted_types;

#[cfg(test)]
mod retained_row_projection;
