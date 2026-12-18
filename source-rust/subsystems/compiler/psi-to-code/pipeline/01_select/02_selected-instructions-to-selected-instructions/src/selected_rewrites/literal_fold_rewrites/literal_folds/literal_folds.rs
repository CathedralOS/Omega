// We drive the `SelectedLowering` literal-fold phase over a staged allocation
// legality state. `run_selected_lowering_optimizations` projects the
// `SelectedLowering` selections, resolves their `LiteralFoldPolicy` via the
// rule catalog, and delegates to `execution::execute_selected_lowering_optimizations`
// to iterate single-use literal folds to a fixed point—reanalyzing only
// rewritten functions after each step and verifying that every applied fold
// removes exactly one virtual register.
//
// `StagedSelectedLoweringOptimizationRun` exposes the final program/analyses
// (`current`), records each applied iteration for downstream allocation
// evidence (`record`), and carries the custody receipt built in `accounting.rs`.

use crate::selected_rewrites::StagedOptimizedAllocationLegality;
use crate::selected_rewrites::{ValidatedSelectedAnalysis, resolve_selected_lowering_rules};
use optimization_core::{
    Optimization, OptimizationSelectionIdentity, OptimizationSelections, OptimizationWorkBudget,
    OptimizationWorkUsage,
};

pub(crate) mod accounting;
pub(crate) mod execution;

use crate::selected_rewrites::{
    AllocationLegalityError, LiteralFoldError, LiteralFoldPolicy, LiveRangeError, LivenessError,
    MachineEffectStageError, SelectedLoweringRuleCatalogError,
    StagedOptimizedAllocationLegalityCustodyReceipt, ValidatedAllocationLegality,
    ValidatedLiteralFold, ValidatedLiveRanges, ValidatedLiveness,
};

impl From<SelectedLoweringRuleCatalogError> for OptimizedLiteralFoldCustodyError {
    fn from(error: SelectedLoweringRuleCatalogError) -> Self {
        match error {
            SelectedLoweringRuleCatalogError::WrongPhase(_) => Self::SelectionProjectionMismatch,
            SelectedLoweringRuleCatalogError::MissingSelection => {
                Self::MissingSelectedLoweringOptimization
            }
            SelectedLoweringRuleCatalogError::UnsupportedSelection(optimization) => {
                Self::UnsupportedSelectedLoweringOptimization(optimization)
            }
        }
    }
}

pub(crate) fn run_selected_lowering_optimizations(
    source: StagedOptimizedAllocationLegality,
) -> Result<StagedSelectedLoweringOptimizationRun, OptimizedLiteralFoldCustodyError> {
    let selections = source.selections().clone();
    let selected_lowering =
        selections.project_phase(optimization_core::OptimizationExecutionPhase::SelectedLowering);
    let (selected, fold_policy) = resolve_selected_lowering_rules(&selected_lowering)?;
    execution::execute_selected_lowering_optimizations(source, selections, selected, fold_policy)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StagedOptimizedLiteralFoldStep {
    fold: ValidatedLiteralFold,
    liveness: ValidatedLiveness,
    ranges: ValidatedLiveRanges,
    legality: ValidatedAllocationLegality,
}

impl StagedOptimizedLiteralFoldStep {
    pub const fn fold(&self) -> &ValidatedLiteralFold {
        &self.fold
    }
    validated_analysis_accessors!();
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StagedOptimizedLiteralFoldAttempt {
    fold: ValidatedLiteralFold,
}

#[derive(Debug)]
pub struct StagedSelectedLoweringOptimizationRun {
    source: StagedOptimizedAllocationLegality, // Upstream pre-fold program and analyses.
    steps: Vec<StagedOptimizedLiteralFoldStep>, // One entry per non-empty fold iteration; empty when nothing folded.
    custody: StagedSelectedLoweringOptimizationCustodyReceipt,
}

impl StagedSelectedLoweringOptimizationRun {
    pub const fn source_legality_stage(&self) -> &StagedOptimizedAllocationLegality {
        &self.source
    }
}

impl StagedSelectedLoweringOptimizationRun {
    /// The program the run ended with and the analyses it validated for it.
    pub(crate) fn current(&self) -> crate::RewrittenProgram<'_> {
        match self.steps.last() {
            Some(step) => crate::RewrittenProgram {
                selected: crate::selected_rewrites::SelectedProgramRef::new(&step.fold),
                liveness: &step.liveness,
                ranges: &step.ranges,
                legality: &step.legality,
            },
            None => crate::RewrittenProgram {
                selected: crate::selected_rewrites::SelectedProgramRef::new(self.source.selected()),
                liveness: self.source.liveness(),
                ranges: self.source.ranges(),
                legality: self.source.legality(),
            },
        }
    }

    /// What this run did, as evidence the allocated program carries.
    pub(crate) fn record(&self) -> selected_instruction_analyses::SelectedOptimizationRecord {
        let applied = self
            .custody
            .iterations
            .iter()
            .map(|_| register_homes::PostAllocationSelectedTransformation::LiteralFold)
            .collect::<Vec<_>>();
        let source = self.source.record();
        selected_instruction_analyses::SelectedOptimizationRecord {
            selected_lowering_output: Some(
                selected_instructions::SelectedInstructionPlanHandle::of(
                    &crate::selected_rewrites::SelectedProgramView::shared_selected_plan(
                        &self.current().selected,
                    ),
                ),
            ),
            pre_allocation_output: source.pre_allocation_output.clone(),
            transformations: source.followed_by(&applied),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StagedSelectedLoweringOptimizationCustodyReceipt {
    source: StagedOptimizedAllocationLegalityCustodyReceipt,
    selections: OptimizationSelectionIdentity,
    selected_lowering_selections: OptimizationSelectionIdentity,
    budget: OptimizationWorkBudget,
    usage: OptimizationWorkUsage,
    iteration_bound: usize,
    action_count: usize,
    initial_virtual_register_count: usize,
    iterations: Vec<StagedOptimizedLiteralFoldIterationReceipt>,
    attempt: StagedOptimizedLiteralFoldAttemptReceipt,
    final_virtual_register_count: usize,
}

impl StagedSelectedLoweringOptimizationCustodyReceipt {
    receipt_accessor_rows!(ref StagedSelectedLoweringOptimizationCustodyReceipt {
        source: StagedOptimizedAllocationLegalityCustodyReceipt,
        selections: OptimizationSelectionIdentity,
        selected_lowering_selections: OptimizationSelectionIdentity,
        budget: OptimizationWorkBudget,
        usage: OptimizationWorkUsage,
        iteration_bound: usize,
        action_count: usize,
        initial_virtual_register_count: usize,
        attempt: StagedOptimizedLiteralFoldAttemptReceipt,
        final_virtual_register_count: usize,
    });
    pub fn iterations(&self) -> &[StagedOptimizedLiteralFoldIterationReceipt] {
        &self.iterations
    }
}

copy_receipt! {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct StagedOptimizedLiteralFoldAttemptReceipt {
        fold_policy: LiteralFoldPolicy,
        fold_usage: OptimizationWorkUsage,
        applied_count: usize,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedLiteralFoldIterationReceipt {
    evidence: StagedOptimizedLiteralFoldAttemptReceipt,
}

impl StagedOptimizedLiteralFoldIterationReceipt {
    receipt_accessor_rows!(nested StagedOptimizedLiteralFoldIterationReceipt, evidence {
        fold_policy: LiteralFoldPolicy,
        fold_usage: OptimizationWorkUsage,
        applied_count: usize,
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedLiteralFoldCustodyError {
    MachineEffects(MachineEffectStageError),
    Fold(LiteralFoldError),
    Liveness(LivenessError),
    LiveRanges(LiveRangeError),
    AllocationLegality(AllocationLegalityError),
    RemainingTransitions {
        count: usize,
    },
    MissingSelectedLoweringOptimization,
    UnsupportedSelectedLoweringOptimization(Optimization),
    SelectedLoweringMeasureMismatch {
        previous: usize,
        applied: usize,
        current: usize,
    },
    SelectedLoweringIterationBoundExceeded {
        bound: usize,
    },
    SelectionProjectionMismatch,
    TerminalAttemptApplied,
    WorkOverflow,
    SelectedLoweringBudgetExceeded {
        required: OptimizationWorkUsage,
        budget: OptimizationWorkBudget,
    },
}

failed_display!(
    OptimizedLiteralFoldCustodyError,
    "optimized literal-fold staging failed"
);
