// Seals `ValidatedSelectedAnalysis` and implements `SelectedProgramView` for the
// validated rewrite outputs produced by `selected_rewrites`.

use crate::selected_rewrites::{
    ValidatedAddressFold, ValidatedConstantBoolean, ValidatedConstantBranch,
    ValidatedCopiedCallOperand, ValidatedCopyRemoval, ValidatedDeadCompare,
    ValidatedEquivalentCompare, ValidatedLiteralFold, ValidatedPreAllocationTransformation,
    ValidatedRedundantCompare, ValidatedRedundantExtension, ValidatedStoredLoadForwarding,
};
use optimization_core::OptimizationUnitIdentity;
use selected_instruction_analyses::{SelectedProgramView, validated_selected_analysis};
use selected_instructions::SelectedInstructionPlan;
use semantic_vocabulary::WorkScheduleIdentity;

validated_selected_analysis!(ValidatedAddressFold);
validated_selected_analysis!(ValidatedConstantBoolean);
validated_selected_analysis!(ValidatedConstantBranch);
validated_selected_analysis!(ValidatedCopyRemoval);
validated_selected_analysis!(ValidatedRedundantCompare);
validated_selected_analysis!(ValidatedRedundantExtension);
validated_selected_analysis!(ValidatedStoredLoadForwarding);
validated_selected_analysis!(ValidatedDeadCompare);
validated_selected_analysis!(ValidatedEquivalentCompare);
validated_selected_analysis!(ValidatedLiteralFold);
validated_selected_analysis!(ValidatedCopiedCallOperand);
validated_selected_analysis!(@sealed ValidatedPreAllocationTransformation);

impl SelectedProgramView for ValidatedPreAllocationTransformation {
    fn selected_plan(&self) -> &SelectedInstructionPlan {
        self.transformed()
    }
    fn shared_selected_plan(&self) -> std::sync::Arc<SelectedInstructionPlan> {
        self.shared_transformed()
    }
    fn optimization_unit_identity(&self) -> OptimizationUnitIdentity {
        self.optimization_unit()
    }
    fn work_schedule_identity(&self) -> WorkScheduleIdentity {
        self.work_schedule()
    }
}
