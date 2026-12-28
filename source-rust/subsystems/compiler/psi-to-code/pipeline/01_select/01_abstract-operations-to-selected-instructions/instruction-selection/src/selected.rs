// Error enum and custody-core assembly for Stage 01 instruction selection.

use crate::input::BoundExecutionPlan;
use crate::instruction_selection::SelectedInstructionError;
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::StagedOptimizedCustodyCore;

#[derive(Debug)]
pub enum OptimizedSelectionPipelineError {
    Installation(&'static str),
    BodyBindings(&'static str),
    InvalidMicroarchProfile(String),
    RegisterEnvironment(register_environment::TargetRegisterEnvironmentValidationError),
    Binding(crate::input::InstallationBindingError),
    Selection(SelectedInstructionError),
}

impl std::fmt::Display for OptimizedSelectionPipelineError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "optimized instruction selection failed: {self:?}"
        )
    }
}

impl std::error::Error for OptimizedSelectionPipelineError {}

pub(crate) fn selection_custody_core(
    selections: &optimization_core::OptimizationSelections,
    budget_per_pass: optimization_core::OptimizationWorkBudget,
    register_environment: &ValidatedTargetRegisterEnvironment,
    bound: &BoundExecutionPlan<'_>,
) -> StagedOptimizedCustodyCore {
    let plan = bound.plan();
    StagedOptimizedCustodyCore {
        psi: plan.psi,
        target: plan.target,
        entry: plan.entry,
        selection: selections.identity(),
        budget_per_pass,
        optimization_unit: plan.optimization_unit,
        work_schedule: plan.work_schedule,
        register_environment: register_environment.identity(),
    }
}
