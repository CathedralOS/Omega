// Wires allocation rewrite receipts into `ValidatedSelectedAnalysis` and
// implements `SelectedProgramView` for `MaterializedFixedViewCopies`.

use crate::allocation::{
    MaterializedFixedViewCopies, ValidatedFixedOccurrences, ValidatedPressureRematerialization,
    ValidatedRuntimeRematerialization, ValidatedRuntimeSpill, ValidatedRuntimeSplit,
};
use optimization_core::OptimizationUnitIdentity;
use selected_instruction_analyses::{SelectedProgramView, validated_selected_analysis};
use selected_instructions::SelectedInstructionPlan;
use semantic_vocabulary::WorkScheduleIdentity;

pub use selected_instruction_analyses::ValidatedSelectedAnalysis;

validated_selected_analysis!(ValidatedRuntimeSpill);
validated_selected_analysis!(ValidatedRuntimeSplit);
validated_selected_analysis!(ValidatedRuntimeRematerialization);
validated_selected_analysis!(ValidatedPressureRematerialization);
validated_selected_analysis!(ValidatedFixedOccurrences);
validated_selected_analysis!(@sealed MaterializedFixedViewCopies);

impl SelectedProgramView for MaterializedFixedViewCopies {
    fn shared_selected_plan(&self) -> std::sync::Arc<SelectedInstructionPlan> {
        std::sync::Arc::clone(&self.plan().transformed)
    }

    fn selected_plan(&self) -> &SelectedInstructionPlan {
        &self.plan().transformed
    }

    fn optimization_unit_identity(&self) -> OptimizationUnitIdentity {
        self.receipt().optimization_unit()
    }

    fn work_schedule_identity(&self) -> WorkScheduleIdentity {
        self.receipt().work_schedule()
    }
}
