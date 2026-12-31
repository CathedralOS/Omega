// Bind the frame planner's CPU measurement to an entry contract.
use calling_conventions::{Preemption, StateEffectsEvidence};
use installation_admission::cpu::{BodyCpuEffects, Error};
use semantic_vocabulary::MachineId;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlannedBodyCpuState {
    effects: BodyCpuEffects, // Aggregated register, machine-state, and frame-protocol effects.
    post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle, // Post-allocation plan verified in `require_body`.
    frame: std::sync::Arc<machine_code::TargetFrameLayoutPlan>, // Exact frame layout plan this measurement was derived from.
    entry: MachineId,       // Entry machine whose call closure was walked.
    preemption: Preemption, // Preemption regime (e.g. Masked) checked against register-access ops and callees.
}
impl PlannedBodyCpuState {
    pub fn observations(&self) -> &BodyCpuEffects {
        &self.effects
    }
    pub fn into_effects(self) -> StateEffectsEvidence {
        self.effects.into_effects()
    }
    pub fn require_body(
        &self,
        frame: &frame_planning::PhysicalFrameProgram,
        entry: MachineId,
        preemption: Preemption,
    ) -> Result<(), Error> {
        if !self
            .post_allocation_machine
            .names(&frame.instructions.machine)
            || !frame.frame.has_plan(&self.frame)
            || self.entry != entry
            || self.preemption != preemption
        {
            return Err(Error::Mismatch(
                "installed CPU-state measurement names another physical body or entry contract",
            ));
        }
        Ok(())
    }
}
impl std::ops::Deref for PlannedBodyCpuState {
    type Target = BodyCpuEffects;
    fn deref(&self) -> &Self::Target {
        &self.effects
    }
}

pub(crate) fn plan_from_measurement(
    frame_program: &frame_planning::PhysicalFrameProgram,
    measurement: &installation_admission::cpu::EntryCpu,
    entry: MachineId,
    preemption: Preemption,
) -> Result<PlannedBodyCpuState, String> {
    let effects = measurement.require(entry, preemption)?.clone();
    Ok(PlannedBodyCpuState {
        effects,
        post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(
            &frame_program.instructions.machine,
        ),
        frame: frame_program.frame.shared_plan(),
        entry,
        preemption,
    })
}

pub fn plan(
    frame_program: &frame_planning::PhysicalFrameProgram,
    entry: MachineId,
    preemption: Preemption,
) -> Result<PlannedBodyCpuState, String> {
    let source = &frame_program.instructions;
    let worker;
    let measurement = if entry == source.entry {
        frame_program.entry_cpu.as_ref()
    } else {
        worker = frame_planning::body_cpu::measure(
            source,
            frame_program.frame.plan(),
            &frame_program.protocols,
            entry,
        );
        &worker
    };
    let effects = measurement.require(entry, preemption)?.clone();
    Ok(PlannedBodyCpuState {
        effects,
        post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(
            &source.machine,
        ),
        frame: frame_program.frame.shared_plan(),
        entry,
        preemption,
    })
}
