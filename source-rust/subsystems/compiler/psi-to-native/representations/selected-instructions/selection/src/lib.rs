//! The admitted instruction-selection handoff to selected optimization.
//! Selected optimization owns liveness, live-range and allocation-legality preparation;
//! this representation carries only the selected program, body facts, register environment,
//! optimization settings and custody core produced by stage 05.
#![forbid(unsafe_code)]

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
    pub fn new(
        _issuer: crate::issuer::SelectionIssuer,
        parts: SelectedInstructionParts,
    ) -> Self {
        Self { parts }
    }

    pub fn body_facts(&self) -> &Arc<physical_program::NativeBodyFacts> {
        &self.parts.body
    }

    pub fn instruction_count(&self) -> u64 {
        self.parts.program.plan.instruction_count()
    }

    pub fn into_parts(self) -> SelectedInstructionParts {
        self.parts
    }
}
