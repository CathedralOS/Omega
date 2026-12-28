// Owns the admitted allocation (`RetainedAllocation`), driving invariant admission, callee-saved preservation capture, and direct publication to `FramedNativeBody`.

use std::sync::Arc;

use super::{AllocationAdmissionError, AllocationOutput, AllocationResult, StagedAllocation};
use optimization_core::Optimization;

#[derive(Debug, Clone)]
pub struct RetainedAllocation {
    body: std::sync::Arc<physical_program::NativeBodyFacts>,
    current: Arc<super::current::CurrentAllocation>,
    requirements: crate::allocation::ValidatedAllocatedCalleeSavedRequirements, // Derived once at admission after all recovery rewrites have settled.
    recovery: Arc<[Optimization]>, // The catalog recovery rule(s) executed; empty for plain baseline assignment.
}

impl RetainedAllocation {
    pub(crate) fn from_streamed_audit(
        body: std::sync::Arc<physical_program::NativeBodyFacts>,
        current: super::current::CurrentAllocation,
        requirements: crate::allocation::ValidatedAllocatedCalleeSavedRequirements,
        recovery: Arc<[Optimization]>,
    ) -> Self {
        Self {
            body,
            current: Arc::new(current),
            requirements,
            recovery,
        }
    }

    pub(crate) fn parallel_drop(self) {
        let Self { current, .. } = self;
        if let Ok(current) = Arc::try_unwrap(current) {
            current.parallel_drop();
        }
    }

    pub(crate) fn body_facts(&self) -> &Arc<physical_program::NativeBodyFacts> {
        &self.body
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

    /// Lower the admitted allocation into a framed native body directly,
    /// retaining allocation and post-allocation replay evidence only when
    /// this compilation requested explicit verification.
    pub(crate) fn publish(self) -> Result<AllocationResult, crate::RegisterAllocationError> {
        let machine = crate::post_allocation::stage_optimized_post_allocation_machine_plan(&self)
            .map_err(crate::RegisterAllocationError::PostAllocationMachine)?;
        let plan_frame = || crate::plan_function_frame(machine.body, machine.current);
        // Frame planning reads only the lowered machine, so unless a replay
        // was requested the allocation tables are released while it runs.
        let (framed, replay) = if self.body.retains_stage_inputs() {
            (plan_frame(), Some(self))
        } else {
            {
                self.parallel_drop();
                (plan_frame(), None)
            }
        };
        Ok(AllocationResult {
            program: framed.map_err(crate::RegisterAllocationError::Frame)?,
            replay,
            machine_replay: machine.replay,
        })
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

    /// Admit the result of the allocation procedure that ran. `recovery`
    /// is the allocation-recovery rule that procedure carried out, if any.
    pub(crate) fn admit(
        staged: StagedAllocation,
        recovery: Arc<[Optimization]>,
        body: std::sync::Arc<physical_program::NativeBodyFacts>,
    ) -> Result<Self, AllocationAdmissionError> {
        let current = staged.project();
        // Verify invariants before computing preservation or capturing effects
        // so invalid register homes are rejected before any downstream work.
        crate::allocation::verify_post_allocation_invariants(
            current.selected_plan(),
            current.ranges().plan(),
            current.homes().plan(),
            current.register_environment(),
        )
        .map_err(AllocationAdmissionError::InvariantViolation)?;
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
        let retain_replay = body.retains_stage_inputs();
        let captured = Arc::new(
            super::current::CurrentAllocation::capture(&current, publication, retain_replay)
                .map_err(AllocationAdmissionError::MachineEffects)?,
        );
        staged.parallel_drop();
        Ok(Self {
            body,
            requirements,
            recovery,
            current: captured,
        })
    }
}
