// We verify that the post-allocation manifest matches the current selected
// plan, register homes, and target environment, look up the target ABI's
// callee-saved register set, walk every function via `DirectTraversal`, and
// enforce the pass work budget before sealing `AllocatedCalleeSavedRequirementPlan`.

pub(crate) mod ordinary;
use selected_instruction_analyses::register_writes::{self as work, DirectTraversal};

use optimization_core::OptimizationWorkBudget;

use crate::allocation::AllocationOutput;
use register_environment::selected_abi_preservation;
use selected_instruction_analyses::SelectedProgramView;

use super::{
    AllocatedCalleeSavedRequirementError, AllocatedCalleeSavedRequirementPlan,
    AllocatedCalleeSavedRequirementPolicy,
};

pub(crate) fn derive(
    source: &AllocationOutput<'_>,
    policy: AllocatedCalleeSavedRequirementPolicy,
    budget: OptimizationWorkBudget,
) -> Result<AllocatedCalleeSavedRequirementPlan, AllocatedCalleeSavedRequirementError> {
    if policy
        != AllocatedCalleeSavedRequirementPolicy::AllocatedSelectedWritesIntersectAbiPreservationV1
    {
        return Err(AllocatedCalleeSavedRequirementError::UnsupportedPolicy);
    }
    let selected = source.selected();
    let environment = source.register_environment();
    let homes = source.homes();
    let manifest = source.post_allocation_manifest().record();
    // Reject stale or cross-wired inputs before walking functions so we never
    // attach callee-saved facts from one program to another manifest.
    if !manifest.selected.names(selected.selected_plan())
        || !manifest.homes.names(homes.plan())
        || manifest.register_environment != environment.identity()
        || manifest.target != environment.target()
    {
        return Err(AllocatedCalleeSavedRequirementError::RootMismatch);
    }
    let preservation = selected_abi_preservation(environment)
        .map_err(|_| AllocatedCalleeSavedRequirementError::UnsupportedTargetConvention)?;
    let mut traversal = DirectTraversal::new(
        environment.physical(),
        &preservation.convention.callee_saved,
    );
    ordinary::derive(
        &mut traversal,
        &selected.plan().functions,
        &selected.plan().contracts,
        &homes.plan().functions,
    )?;
    let usage = work::usage(&traversal)?;
    let ceiling = budget.for_extent(work::extent(&traversal)?);
    if !usage.within(ceiling) {
        return Err(AllocatedCalleeSavedRequirementError::BudgetExceeded {
            required: usage,
            budget: ceiling,
        });
    }
    Ok(AllocatedCalleeSavedRequirementPlan {
        selected: selected_instructions::SelectedInstructionPlanHandle::of(
            &selected.shared_selected_plan(),
        ),
        homes: register_homes::RegisterHomePlanHandle::of(homes.plan_handle()),
        post_allocation_manifest: std::sync::Arc::clone(manifest),
        register_environment: environment.identity(),
        physical_register_model: environment.physical().identity(),
        target: environment.target(),
        abi: preservation.kind,
        callee_saved_units: preservation.convention.callee_saved.clone(),
        policy,
        budget,
        usage,
        functions: traversal.into_functions(),
    })
}
