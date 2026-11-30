use std::sync::Arc;

use super::{AllocationAdmissionError, AllocationOutput, AllocationResult, StagedAllocation};
use optimization_core::Optimization;

#[derive(Debug, Clone)]
pub struct RetainedAllocation {
    body: std::sync::Arc<physical_program::NativeBodyFacts>,
    current: Arc<super::current::CurrentAllocation>,
    requirements: crate::allocation::ValidatedAllocatedCalleeSavedRequirements,
    recovery: Option<Optimization>,
}

impl RetainedAllocation {
    /// Publish only the facts consumed by machine lowering. Retain producer
    /// state separately, and only when this compilation requested replay.
    pub(crate) fn publish(self) -> AllocationResult {
        use selected_instruction_analyses::SelectedProgramView;
        let current = &self.current;
        let selected = current.selected.current_program();
        let program = allocated_body::AllocatedBody::new(
            allocated_body_issuer::ALLOCATION,
            allocated_body::AllocationParts {
                body: Arc::clone(&self.body),
                selected: selected_instructions::SelectedProgram {
                    plan: Arc::clone(&current.program.selected),
                    optimization_unit: selected.optimization_unit,
                    work_schedule: selected.work_schedule,
                },
                publication: Arc::clone(&current.publication),
                preservation: Arc::clone(self.requirements.retained()),
                environment: current.environment.clone(),
                effects: Arc::clone(&current.effects),
                ranges: current.ranges.shared_plan(),
                legality: current.legality.shared_plan(),
                homes: Arc::clone(&current.program.homes),
            },
        );
        let replay = self.body.retains_stage_inputs().then_some(self);
        AllocationResult { program, replay }
    }

    pub fn program(&self) -> &register_homes::AllocatedProgram {
        &self.current.program
    }

    pub fn current(&self) -> AllocationOutput<'_> {
        self.current.view()
    }

    pub fn preservation(&self) -> &crate::allocation::ValidatedAllocatedCalleeSavedRequirements {
        &self.requirements
    }

    pub fn publication(&self) -> &Arc<register_homes::AllocationPublicationFacts> {
        self.current.publication()
    }

    /// Check the retained producer evidence only on an explicit replay request.
    pub fn validate_publication(
        &self,
    ) -> Result<(), crate::allocation::AllocationPublicationValidationError> {
        crate::allocation::publication_validation::validate(&self.current(), self.recovery)
    }

    /// Admit the result of the allocation procedure that ran. `recovery`
    /// is the allocation-recovery rule that procedure carried out, if any.
    pub(crate) fn admit(
        staged: StagedAllocation,
        recovery: Option<Optimization>,
        body: std::sync::Arc<physical_program::NativeBodyFacts>,
    ) -> Result<Self, AllocationAdmissionError> {
        let current = staged.project();
        let publication = Arc::new(register_homes::AllocationPublicationFacts::retain(
            Arc::clone(current.post_allocation_manifest().record()),
            current.selections().clone(),
            current.budget_per_pass(),
        ));
        // Recovery has finished changing instructions and homes. Derive the
        // preservation facts here, once, before physical lowering starts.
        let requirements = crate::allocation::stage_allocated_callee_saved_requirements(
            &current,
            crate::allocation::AllocatedCalleeSavedRequirementPolicy::AllocatedSelectedWritesIntersectAbiPreservationV1,
            current.budget_per_pass(),
        )
        .map_err(AllocationAdmissionError::Preservation)?;
        Ok(Self {
            body,
            requirements,
            recovery,
            current: Arc::new(
                super::current::CurrentAllocation::capture(&current, publication)
                    .map_err(AllocationAdmissionError::MachineEffects)?,
            ),
        })
    }
}
