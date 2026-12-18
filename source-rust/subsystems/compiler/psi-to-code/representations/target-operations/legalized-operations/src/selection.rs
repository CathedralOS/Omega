// Pairs a sealed `PreparedExecutionPlan` with the optimization rules, selections, and pass budget admitted for instruction selection.

use crate::PreparedExecutionPlan;
use optimization_core::{OptimizationSelections, OptimizationWorkBudget};

#[derive(Debug)]
pub struct PreparedInstructionSelection {
    pub plan: std::sync::Arc<PreparedExecutionPlan>,
    pub target_rules: optimization_core::OptimizationPhaseSelections,
    pub selections: OptimizationSelections,
    pub budget_per_pass: OptimizationWorkBudget,
}
