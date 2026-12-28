// Owned snapshot of an admitted allocation, retaining the selected program, analyses, and pre-allocation machine effects for downstream lowering and optional replay.

use std::sync::Arc;

use crate::allocation::{AssignedRegisterHomes, ValidatedPostAllocationOptimizationManifest};
use optimization_core::{OptimizationSelections, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_homes::AllocatedProgram;
use selected_instruction_analyses::SelectedProgramView;
use selected_instruction_analyses::{
    MachineEffectStageError, OwnedSelectedProgram, SelectedOptimizationRecord, SelectedProgramRef,
    ValidatedAllocationLegality, ValidatedLiveRanges, ValidatedLiveness, derive_machine_effects,
    prepared_machine_effect_catalog,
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
    pub(crate) fn parallel_drop(self) {
        let Self {
            program,
            selected,
            replay_analyses,
            range_roots,
            legality_roots,
            homes,
            manifest,
            environment,
            effects,
            evidence,
            selections: _,
            budget: _,
            history,
            publication,
        } = self;
        drop(program);
        drop(selected);
        drop(effects);
        drop(homes);
        drop(replay_analyses);
        drop(legality_roots);
        drop(range_roots);
        drop(manifest);
        drop(environment);
        drop(evidence);
        drop(history);
        drop(publication);
    }

    // Freeze the borrowed `AllocationOutput` into owned state and admit the
    // machine-effect catalog for the final post-recovery program. Machine
    // lowering derives each function's effects as it lowers that function.
    pub(crate) fn capture(
        source: &AllocationOutput<'_>,
        publication: Arc<register_homes::AllocationPublicationFacts>,
        retain_replay: bool,
    ) -> Result<Self, MachineEffectStageError> {
        let environment = source.register_environment();
        let catalog = prepared_machine_effect_catalog(
            source.selected_plan().target,
            environment.constraints(),
        )?;
        let effects =
            derive_machine_effects(source.selected(), environment, &catalog)?.into_roots();
        let selected = OwnedSelectedProgram::retain(source.selected());
        let ranges_plan = source.ranges().plan();
        let range_roots = register_homes::LiveRangeRoots {
            selected: Arc::clone(&ranges_plan.selected),
            optimization_unit: ranges_plan.optimization_unit,
            work_schedule: ranges_plan.work_schedule,
        };
        let legality_plan = source.legality().plan();
        let legality_roots = register_homes::AllocationLegalityRoots {
            selected: Arc::clone(&legality_plan.selected),
            register_environment: legality_plan.register_environment,
        };
        let replay_analyses = retain_replay.then(|| ReplayAllocationAnalyses {
            liveness: source.liveness().clone(),
            ranges: source.ranges().clone(),
            legality: source.legality().clone(),
        });
        Ok(Self {
            program: AllocatedProgram {
                selected: selected.shared_selected_plan(),
                homes: source.homes().shared_plan(),
            },
            selected,
            replay_analyses,
            range_roots,
            legality_roots,
            homes: source.homes().clone(),
            manifest: source.post_allocation_manifest().clone(),
            environment: source.register_environment().clone(),
            effects: Arc::new(effects),
            evidence: source.evidence().clone(),
            selections: source.selections().clone(),
            budget: source.budget_per_pass(),
            history: source.history().clone(),
            publication,
        })
    }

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
