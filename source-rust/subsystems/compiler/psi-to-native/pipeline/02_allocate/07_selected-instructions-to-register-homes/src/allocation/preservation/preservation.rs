/*
We derive each function's callee-saved requirements by intersecting its assigned
physical register write units, implicit definitions, and clobbers with the
target ABI's callee-saved registers. Later forms share the resulting plan and
compare it.
*/

#[path = "compute/compute.rs"]
pub(crate) mod compute;
pub use selected_instruction_analyses::register_writes::AllocatedCalleeSavedRequirementError;

use crate::allocation::AllocationOutput;
use optimization_core::OptimizationWorkBudget;
pub use register_homes::{
    AllocatedCalleeSavedRequirementPlan, AllocatedCalleeSavedRequirementPolicy,
};

pub fn stage_allocated_callee_saved_requirements(
    current: &AllocationOutput<'_>,
    policy: AllocatedCalleeSavedRequirementPolicy,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedAllocatedCalleeSavedRequirements, AllocatedCalleeSavedRequirementError> {
    let plan = compute::derive(current, policy, budget)?;
    Ok(ValidatedAllocatedCalleeSavedRequirements::from_plan(plan))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedAllocatedCalleeSavedRequirements {
    requirements: register_homes::AllocatedCalleeSavedRequirements,
}

impl ValidatedAllocatedCalleeSavedRequirements {
    fn from_plan(plan: AllocatedCalleeSavedRequirementPlan) -> Self {
        Self {
            requirements: std::sync::Arc::new(plan),
        }
    }

    pub fn plan(&self) -> &AllocatedCalleeSavedRequirementPlan {
        &self.requirements
    }

    pub fn retained(&self) -> &register_homes::AllocatedCalleeSavedRequirements {
        &self.requirements
    }
}
