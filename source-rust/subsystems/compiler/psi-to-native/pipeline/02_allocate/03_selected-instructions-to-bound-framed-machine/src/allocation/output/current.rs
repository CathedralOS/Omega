use std::sync::Arc;

use crate::allocation::{AssignedRegisterHomes, ValidatedPostAllocationOptimizationManifest};
use optimization_core::{OptimizationSelections, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_homes::AllocatedProgram;
use selected_instruction_analyses::SelectedProgramView;
use selected_instruction_analyses::{
    MachineEffectStageError, OwnedSelectedProgram, SelectedOptimizationRecord, SelectedProgramRef,
    ValidatedAllocationLegality, ValidatedLiveRanges, ValidatedLiveness, analyze_machine_effects,
};
use selected_instructions::PreAllocationMachineEffectPlan;

use super::{AllocationEvidence, AllocationOutput};

#[derive(Debug)]
pub(crate) struct CurrentAllocation {
    pub(crate) program: AllocatedProgram,
    pub(super) selected: OwnedSelectedProgram,
    liveness: ValidatedLiveness,
    pub(super) ranges: ValidatedLiveRanges,
    pub(super) legality: ValidatedAllocationLegality,
    homes: AssignedRegisterHomes,
    manifest: ValidatedPostAllocationOptimizationManifest,
    pub(super) environment: ValidatedTargetRegisterEnvironment,
    pub(super) effects: Arc<PreAllocationMachineEffectPlan>,
    evidence: AllocationEvidence,
    selections: OptimizationSelections,
    budget: OptimizationWorkBudget,
    history: SelectedOptimizationRecord,
    pub(super) publication: Arc<register_homes::AllocationPublicationFacts>,
}

impl CurrentAllocation {
    pub(crate) fn capture(
        source: &AllocationOutput<'_>,
        publication: Arc<register_homes::AllocationPublicationFacts>,
    ) -> Result<Self, MachineEffectStageError> {
        let effects = analyze_machine_effects(source.selected(), source.register_environment())?;
        let selected = OwnedSelectedProgram::retain(source.selected());
        Ok(Self {
            program: AllocatedProgram {
                selected: selected.shared_selected_plan(),
                homes: source.homes().shared_plan(),
            },
            selected,
            liveness: source.liveness().clone(),
            ranges: source.ranges().clone(),
            legality: source.legality().clone(),
            homes: source.homes().clone(),
            manifest: source.post_allocation_manifest().clone(),
            environment: source.register_environment().clone(),
            effects: effects.shared_plan(),
            evidence: source.evidence().clone(),
            selections: source.selections().clone(),
            budget: source.budget_per_pass(),
            history: source.history().clone(),
            publication,
        })
    }

    pub(crate) fn publication(&self) -> &Arc<register_homes::AllocationPublicationFacts> {
        &self.publication
    }

    pub(crate) fn view(&self) -> AllocationOutput<'_> {
        AllocationOutput {
            program: self.program.as_ref(),
            selected: SelectedProgramRef::new(&self.selected),
            liveness: &self.liveness,
            ranges: &self.ranges,
            legality: &self.legality,
            homes: &self.homes,
            manifest: &self.manifest,
            environment: &self.environment,
            evidence: self.evidence.clone(),
            selections: &self.selections,
            budget: self.budget,
            history: &self.history,
        }
    }
}
