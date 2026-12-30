// Owned snapshot of an admitted allocation, retaining the selected program, analyses, and pre-allocation machine effects for downstream lowering and optional replay.

use std::sync::Arc;

use crate::allocation::{AssignedRegisterHomes, ValidatedPostAllocationOptimizationManifest};
use optimization_core::{OptimizationSelections, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_homes::AllocatedProgram;
use selected_instruction_analyses::SelectedProgramView;
use selected_instruction_analyses::{
    OwnedSelectedProgram, SelectedOptimizationRecord, SelectedProgramRef,
    ValidatedAllocationLegality, ValidatedLiveRanges, ValidatedLiveness,
};
use selected_instructions::PreAllocationMachineEffectPlan;

use super::{AllocationEvidence, AllocationOutput};

#[derive(Debug)]
struct ReplayAllocationAnalyses {
    liveness: ValidatedLiveness,
    ranges: ValidatedLiveRanges,
    legality: ValidatedAllocationLegality,
}

#[derive(Debug)]
pub(crate) struct CurrentAllocation {
    pub(crate) program: AllocatedProgram, // Arc-shared selected plan and assigned homes handed to post-allocation lowering.
    pub(super) selected: OwnedSelectedProgram, // Retained backing storage so `view()` can borrow a `SelectedProgramRef`.
    replay_analyses: Option<ReplayAllocationAnalyses>, // Populated only when explicit audit replay or research capture needs liveness/ranges/legality.
    pub(super) range_roots: register_homes::LiveRangeRoots,
    pub(super) legality_roots: register_homes::AllocationLegalityRoots,
    homes: AssignedRegisterHomes,
    manifest: ValidatedPostAllocationOptimizationManifest,
    pub(super) environment: ValidatedTargetRegisterEnvironment,
    pub(super) effects: Arc<PreAllocationMachineEffectPlan>, // Admitted roots only; machine lowering derives the rows per function.
    evidence: AllocationEvidence,
    selections: OptimizationSelections,
    budget: OptimizationWorkBudget,
    history: SelectedOptimizationRecord,
    pub(super) publication: Arc<register_homes::AllocationPublicationFacts>,
}

impl CurrentAllocation {
    pub(crate) fn from_streamed_audit(
        selected: OwnedSelectedProgram,
        liveness: ValidatedLiveness,
        ranges: ValidatedLiveRanges,
        legality: ValidatedAllocationLegality,
        homes: AssignedRegisterHomes,
        manifest: ValidatedPostAllocationOptimizationManifest,
        environment: ValidatedTargetRegisterEnvironment,
        effects: PreAllocationMachineEffectPlan,
        evidence: AllocationEvidence,
        selections: OptimizationSelections,
        budget: OptimizationWorkBudget,
        history: SelectedOptimizationRecord,
        publication: Arc<register_homes::AllocationPublicationFacts>,
    ) -> Self {
        let ranges_plan = ranges.plan();
        let range_roots = register_homes::LiveRangeRoots {
            selected: Arc::clone(&ranges_plan.selected),
            optimization_unit: ranges_plan.optimization_unit,
            work_schedule: ranges_plan.work_schedule,
        };
        let legality_plan = legality.plan();
        let legality_roots = register_homes::AllocationLegalityRoots {
            selected: Arc::clone(&legality_plan.selected),
            register_environment: legality_plan.register_environment,
        };
        Self {
            program: AllocatedProgram {
                selected: selected.shared_selected_plan(),
                homes: homes.shared_plan(),
            },
            selected,
            replay_analyses: Some(ReplayAllocationAnalyses {
                liveness,
                ranges,
                legality,
            }),
            range_roots,
            legality_roots,
            homes,
            manifest,
            environment,
            effects: Arc::new(effects),
            evidence,
            selections,
            budget,
            history,
            publication,
        }
    }

    pub(crate) fn publication(&self) -> &Arc<register_homes::AllocationPublicationFacts> {
        &self.publication
    }

    pub(crate) fn view(&self) -> AllocationOutput<'_> {
        let analyses = self
            .replay_analyses
            .as_ref()
            .expect("retained allocation view requires stage-input retention");
        AllocationOutput {
            program: self.program.as_ref(),
            selected: SelectedProgramRef::new(&self.selected),
            liveness: &analyses.liveness,
            ranges: &analyses.ranges,
            legality: &analyses.legality,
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
