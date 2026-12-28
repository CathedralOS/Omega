// We derive each function's callee-saved register requirements by intersecting
// its assigned physical register write units, implicit definitions, and
// clobbers with the target ABI's callee-saved set. We wrap the resulting plan
// in `ValidatedAllocatedCalleeSavedRequirements` (`Arc`-shared) so frame
// planning and post-allocation machine lowering share one canonical set of
// preserved registers without re-scanning the allocated program.

// Scope boundary: this module computes which callee-saved units each function
// actually modifies under its final register homes. It does not emit prologue
// saves or epilogue restores; frame planning consumes the retained plan to
// reserve spill slots and emit save/restore sequences.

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
    pub(crate) fn from_plan(plan: AllocatedCalleeSavedRequirementPlan) -> Self {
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
