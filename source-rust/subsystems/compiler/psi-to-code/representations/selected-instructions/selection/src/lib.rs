#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Admitted instruction-selection handoff (`SelectedInstructionBody`) from stage 05 into
// selected optimization. `SelectedInstructionBody::new` requires `SelectionIssuer` and
// bundles the selected program, `NativeBodyFacts`, custody core, validated target register
// environment, optimization selections, and per-pass work budget so later stages cannot
// fabricate a stage 05 output from bare `SelectedInstructionParts`.
//
// Scope boundary: this handoff carries no liveness, live-range, or allocation-legality
// results. Selected optimization owns computing those analyses and sealing them into
// `SelectedFacts` / `SelectedBody`.

#[path = "../issuer/src/lib.rs"]
pub mod issuer;

use optimization_core::{OptimizationSelections, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedProgram, StagedOptimizedCustodyCore};
use std::sync::Arc;

/// Records assembled by instruction selection before issuing a selected body.
/// Possessing these records alone does not issue the stage 05 handoff.
#[derive(Debug)]
pub struct SelectedInstructionParts {
    pub body: Arc<physical_program::NativeBodyFacts>,
    pub program: SelectedProgram,
    pub custody: StagedOptimizedCustodyCore,
    pub register_environment: ValidatedTargetRegisterEnvironment,
    pub selections: OptimizationSelections,
    pub budget_per_pass: OptimizationWorkBudget,
}

/// Only instruction selection may issue this product. Later stages cannot construct
/// it from bare parts.
///
/// ```compile_fail,E0277
/// fn bypass(
///     parts: selected_instruction_body::SelectedInstructionParts,
/// ) -> selected_instruction_body::SelectedInstructionBody {
///     parts.into()
/// }
/// ```
#[derive(Debug)]
pub struct SelectedInstructionBody {
    parts: SelectedInstructionParts,
}

impl SelectedInstructionBody {
    pub fn new(_issuer: crate::issuer::SelectionIssuer, parts: SelectedInstructionParts) -> Self {
        Self { parts }
    }

    pub const fn body_facts(&self) -> &Arc<physical_program::NativeBodyFacts> {
        &self.parts.body
    }

    pub fn instruction_count(&self) -> u64 {
        self.parts.program.plan.instruction_count()
    }

    pub fn into_parts(self) -> SelectedInstructionParts {
        self.parts
    }
}
