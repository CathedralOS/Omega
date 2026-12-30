use std::sync::Arc;

use super::AllocationOutput;
use optimization_core::Optimization;

#[derive(Debug, Clone)]
pub struct RetainedAllocation {
    current: Arc<super::current::CurrentAllocation>,
    requirements: crate::allocation::ValidatedAllocatedCalleeSavedRequirements, // Derived once at admission after all recovery rewrites have settled.
    recovery: Arc<[Optimization]>, // The catalog recovery rule(s) executed; empty for plain baseline assignment.
}

impl RetainedAllocation {
    pub(crate) fn from_streamed_audit(
        current: super::current::CurrentAllocation,
        requirements: crate::allocation::ValidatedAllocatedCalleeSavedRequirements,
        recovery: Arc<[Optimization]>,
    ) -> Self {
        Self {
            current: Arc::new(current),
            requirements,
            recovery,
        }
    }

    pub(crate) fn selected(&self) -> selected_instruction_analyses::SelectedProgramRef<'_> {
        selected_instruction_analyses::SelectedProgramRef::new(&self.current.selected)
    }

    pub(crate) fn facts(&self) -> register_homes::AllocatedProgramFacts<'_> {
        use selected_instruction_analyses::SelectedProgramView;
        let current = &self.current;
        let selected = current.selected.current_program();
        register_homes::AllocatedProgramFacts {
            publication: &current.publication,
            preservation: self.requirements.retained(),
            environment: &current.environment,
            selected: selected_instructions::CurrentSelectedProgram {
                plan: &current.program.selected,
                optimization_unit: selected.optimization_unit,
                work_schedule: selected.work_schedule,
            },
            effects: &current.effects,
            ranges: &current.range_roots,
            legality: &current.legality_roots,
            homes: &current.program.homes,
        }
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
        crate::allocation::publication_validation::validate(&self.current(), &self.recovery)
    }
}
