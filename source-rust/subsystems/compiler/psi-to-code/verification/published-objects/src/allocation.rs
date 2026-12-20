// Replays and validates allocated callee-saved register requirements from retained allocation originals.

use register_environment::ValidatedTargetRegisterEnvironment;
use register_homes::{
    AllocatedCalleeSavedRequirementPlan, AllocatedCalleeSavedRequirementPolicy,
    AllocatedCalleeSavedRequirements, AllocationPublicationFacts,
    FunctionAllocatedCalleeSavedRequirements, RegisterHomePlan,
};
pub use selected_instruction_analyses::register_writes::AllocatedCalleeSavedRequirementError;
use selected_instruction_analyses::{OwnedSelectedProgram, SelectedProgramView};
use std::sync::Arc;
pub use validation::validate_allocated_callee_saved_requirements;

/// Private read projection of issued allocation custody. Callers cannot
/// substitute raw assignments for the allocator-issued original.
#[derive(Debug)]
pub(crate) struct AllocationOriginals {
    pub selected: OwnedSelectedProgram, // Retained Stage 06/07 selected program.
    pub homes: Arc<RegisterHomePlan>,   // Allocator-issued register home assignments.
    pub environment: ValidatedTargetRegisterEnvironment, // Target register classes and ABI conventions.
    pub preservation: AllocatedCalleeSavedRequirements, // Allocator-issued preservation claim to verify.
    pub publication: Arc<AllocationPublicationFacts>, // Manifest binding selected, homes, env, and target.
}

impl AllocationOriginals {
    pub(crate) fn retain(source: &register_allocation::RetainedAllocation) -> Self {
        let current = source.current();
        Self {
            selected: OwnedSelectedProgram::retain(current.selected()),
            homes: current.homes().shared_plan(),
            environment: current.register_environment().clone(),
            preservation: source.preservation().retained().clone(),
            publication: Arc::clone(source.publication()),
        }
    }

    pub(crate) fn validate_roots(&self) -> Result<(), AllocatedCalleeSavedRequirementError> {
        let manifest = self.publication.record();
        if !manifest.selected.names(self.selected.selected_plan())
            || !manifest.homes.names(&self.homes)
            || manifest.register_environment != self.environment.identity()
            || manifest.target != self.environment.target()
        {
            return Err(AllocatedCalleeSavedRequirementError::RootMismatch);
        }
        Ok(())
    }
}

pub(crate) mod replay {
    pub(crate) mod state {
        use semantic_vocabulary::MachineId;

        pub(crate) use selected_instruction_analyses::register_writes::DirectTraversal as ReplayTraversal;

        pub(crate) fn keyed_homes(
            functions: &[register_homes::FunctionRegisterHomes],
        ) -> Result<
            Vec<(MachineId, &register_homes::FunctionRegisterHomes)>,
            super::super::AllocatedCalleeSavedRequirementError,
        > {
            let mut keyed: Vec<_> = functions
                .iter()
                .map(|function| (function.machine, function))
                .collect();
            if !keyed.is_sorted_by_key(|(machine, _)| *machine) {
                keyed.sort_unstable_by_key(|(machine, _)| *machine);
            }
            if keyed.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(
                    super::super::AllocatedCalleeSavedRequirementError::FunctionRosterMismatch,
                );
            }
            Ok(keyed)
        }
    }

    use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};

    use super::AllocationOriginals;
    use register_environment::{FrameAbiPreservationConvention, selected_abi_preservation};

    use super::{
        AllocatedCalleeSavedRequirementError, AllocatedCalleeSavedRequirementPolicy,
        FunctionAllocatedCalleeSavedRequirements,
    };
    use selected_instruction_analyses::SelectedProgramView;
    use selected_instruction_analyses::register_writes::{self as work};
    use state::{ReplayTraversal, keyed_homes};

    pub(crate) struct ReplayResult {
        pub(crate) abi: FrameAbiPreservationConvention, // Target ABI preservation convention resolved from env.
        pub(crate) callee_saved_units: Vec<register_model::RegisterUnitId>, // Full callee-saved unit set for `abi`.
        pub(crate) functions: Vec<FunctionAllocatedCalleeSavedRequirements>, // Reconstructed per-function writes.
        pub(crate) usage: OptimizationWorkUsage, // Measured traversal work checked against `budget`.
    }

    pub(crate) fn reconstruct(
        source: &AllocationOriginals,
        policy: AllocatedCalleeSavedRequirementPolicy,
        budget: OptimizationWorkBudget,
    ) -> Result<ReplayResult, AllocatedCalleeSavedRequirementError> {
        if policy
            != AllocatedCalleeSavedRequirementPolicy::AllocatedSelectedWritesIntersectAbiPreservationV1
        {
            return Err(AllocatedCalleeSavedRequirementError::UnsupportedPolicy);
        }
        let selected = source.selected.selected_plan();
        let environment = &source.environment;
        let preservation = selected_abi_preservation(environment)
            .map_err(|_| AllocatedCalleeSavedRequirementError::UnsupportedTargetConvention)?;
        let home_functions = &source.homes.functions;
        if home_functions.len() != selected.functions.len() {
            return Err(AllocatedCalleeSavedRequirementError::FunctionRosterMismatch);
        }
        let mut traversal = ReplayTraversal::new(
            environment.physical(),
            &preservation.convention.callee_saved,
        );
        // Fast-path O(1) indexing when `home_functions` matches `selected.functions`
        // order; fall back to binary search when strictly sorted, or build a sorted
        // duplicate-checked table otherwise so unsorted inputs never misalign.
        let homes_strictly_increasing = home_functions
            .windows(2)
            .all(|pair| pair[0].machine < pair[1].machine);
        let homes_aligned = homes_strictly_increasing
            && selected
                .functions
                .iter()
                .zip(home_functions)
                .all(|(function, homes)| function.machine == homes.machine);
        let ordinary_homes = (!homes_strictly_increasing)
            .then(|| keyed_homes(home_functions))
            .transpose()?;
        for (index, function) in selected.functions.iter().enumerate() {
            let homes = if homes_aligned {
                &home_functions[index]
            } else if homes_strictly_increasing {
                let found = home_functions
                    .binary_search_by_key(&function.machine, |homes| homes.machine)
                    .map_err(|_| AllocatedCalleeSavedRequirementError::FunctionRosterMismatch)?;
                &home_functions[found]
            } else {
                let ordinary_homes = ordinary_homes.as_deref().unwrap_or(&[]);
                let found = ordinary_homes
                    .binary_search_by_key(&function.machine, |(machine, _)| *machine)
                    .map_err(|_| AllocatedCalleeSavedRequirementError::FunctionRosterMismatch)?;
                ordinary_homes[found].1
            };
            if selected
                .contracts
                .function_abi(function.machine)
                .is_some_and(|abi| abi.assembly_hardware_entry.is_some())
            {
                traversal.walk_hardware_entry_function(function, homes)?;
            } else {
                traversal.walk_function(
                    function,
                    homes,
                    selected.uses_private_windows_x64(function.machine),
                )?;
            }
        }
        let usage = work::usage(&traversal)?;
        let ceiling = budget.for_extent(work::extent(&traversal)?);
        if !usage.within(ceiling) {
            return Err(AllocatedCalleeSavedRequirementError::BudgetExceeded {
                required: usage,
                budget: ceiling,
            });
        }
        Ok(ReplayResult {
            abi: preservation.kind,
            callee_saved_units: preservation.convention.callee_saved.clone(),
            functions: traversal.into_functions(),
            usage,
        })
    }
}
pub(crate) mod validation {
    use super::AllocationOriginals;
    use selected_instruction_analyses::SelectedProgramView;

    use super::{
        AllocatedCalleeSavedRequirementError, AllocatedCalleeSavedRequirementPlan,
        AllocatedCalleeSavedRequirements, replay,
    };

    pub fn validate_allocated_callee_saved_requirements(
        current: &AllocationOriginals,
        candidate: AllocatedCalleeSavedRequirementPlan,
    ) -> Result<AllocatedCalleeSavedRequirements, AllocatedCalleeSavedRequirementError> {
        current.validate_roots()?;
        let environment = &current.environment;
        let manifest = current.publication.record();
        if !candidate.selected.names(current.selected.selected_plan())
            || !candidate.homes.names(&current.homes)
            || candidate.post_allocation_manifest != *manifest
            || candidate.register_environment != environment.identity()
            || candidate.physical_register_model != environment.physical().identity()
            || candidate.target != environment.target()
        {
            return Err(AllocatedCalleeSavedRequirementError::RootMismatch);
        }
        let replayed = replay::reconstruct(current, candidate.policy, candidate.budget)?;
        if candidate.usage != replayed.usage {
            return Err(AllocatedCalleeSavedRequirementError::UsageMismatch);
        }
        if candidate.abi != replayed.abi
            || candidate.callee_saved_units != replayed.callee_saved_units
            || candidate.functions != replayed.functions
        {
            return Err(AllocatedCalleeSavedRequirementError::NonCanonicalRequirements);
        }
        Ok(std::sync::Arc::new(candidate))
    }
}
