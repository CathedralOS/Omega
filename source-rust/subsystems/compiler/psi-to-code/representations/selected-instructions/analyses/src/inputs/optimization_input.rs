// Bundles a `SelectedProgram` with the custody core, register environment, selections, budget, and rewrite history under which analyses run.

use optimization_core::{OptimizationSelections, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedProgram, StagedOptimizedCustodyCore};

use crate::SelectedOptimizationRecord;

/// One selected program with the custody, registers, selections and
/// budgets a selected-instruction stage works under. `record` says which
/// earlier selected-instruction rewrites produced `program`; it is empty
/// for instruction selection's own output.
#[derive(Debug)]
pub struct SelectedOptimizationInput {
    pub program: SelectedProgram,
    pub custody: StagedOptimizedCustodyCore,
    pub register_environment: ValidatedTargetRegisterEnvironment,
    pub selections: OptimizationSelections,
    pub budget_per_pass: OptimizationWorkBudget,
    pub record: SelectedOptimizationRecord, // Empty for instruction selection's own output; grows as selected-instruction rewrites commit.
}

impl SelectedOptimizationInput {
    pub const fn selected(&self) -> &SelectedProgram {
        &self.program
    }

    pub const fn record(&self) -> &SelectedOptimizationRecord {
        &self.record
    }

    pub const fn register_environment(&self) -> &ValidatedTargetRegisterEnvironment {
        &self.register_environment
    }

    pub const fn selections(&self) -> &OptimizationSelections {
        &self.selections
    }

    pub const fn budget_per_pass(&self) -> OptimizationWorkBudget {
        self.budget_per_pass
    }
}
