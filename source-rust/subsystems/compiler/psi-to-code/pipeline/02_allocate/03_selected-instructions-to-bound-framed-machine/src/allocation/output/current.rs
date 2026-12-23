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
pub(crate) struct CurrentAllocation {
    pub(crate) program: AllocatedProgram, // Arc-shared selected plan and assigned homes handed to post-allocation lowering.
    pub(super) selected: OwnedSelectedProgram, // Retained backing storage so `view()` can borrow a `SelectedProgramRef`.
    liveness: ValidatedLiveness,
    pub(super) ranges: ValidatedLiveRanges,
    pub(super) legality: ValidatedAllocationLegality,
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
            liveness,
            ranges,
            legality,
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
        if worker_budget::current_workers() <= 1 {
            drop(program);
            drop(selected);
            drop(effects);
            drop(homes);
            drop(legality);
            drop(ranges);
            drop(liveness);
            drop(manifest);
            drop(environment);
            drop(evidence);

            drop(history);
            drop(publication);
            return;
        }
        drop(program);
        drop(selected);
        worker_budget::join(
            || {
                worker_budget::join(
                    || {
                        drop(effects);
                    },
                    || {
                        worker_budget::join(|| homes.parallel_drop(), || legality.parallel_drop());
                    },
                );
            },
            || {
                worker_budget::join(
                    || {
                        worker_budget::join(|| ranges.parallel_drop(), || liveness.parallel_drop());
                    },
                    || {
                        drop(manifest);
                        drop(environment);
                        drop(evidence);

                        drop(history);
                        drop(publication);
                    },
                );
            },
        );
    }

    // Freeze the borrowed `AllocationOutput` into owned state and admit the
    // machine-effect catalog for the final post-recovery program. Machine
    // lowering derives each function's effects as it lowers that function.
    pub(crate) fn capture(
        source: &AllocationOutput<'_>,
        publication: Arc<register_homes::AllocationPublicationFacts>,
    ) -> Result<Self, MachineEffectStageError> {
        let environment = source.register_environment();
        let catalog = prepared_machine_effect_catalog(
            source.selected_plan().target,
            environment.constraints(),
        )?;
        let effects =
            derive_machine_effects(source.selected(), environment, &catalog)?.into_roots();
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
            effects: Arc::new(effects),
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
