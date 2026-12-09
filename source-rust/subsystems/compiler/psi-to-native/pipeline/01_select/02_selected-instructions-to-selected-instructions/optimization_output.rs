use crate::selected_rewrites::structural_rewrites::{
    StructuralRewriteError, StructuralRewriteRun, StructuralRewriteValidationError,
    selected_structural_rewrites, validate_structural_rewrites,
};
use crate::selected_rewrites::{
    OptimizedAllocationLegalityCustodyError, OptimizedLiteralFoldCustodyError,
    OptimizedLiveRangeCustodyError, OptimizedLivenessCustodyError,
    OptimizedPreAllocationCustodyError, SelectedProgramView, StagedOptimizedAllocationLegality,
    StagedPreAllocationOptimizationRun, StagedSelectedLoweringOptimizationRun,
    validate_pre_allocation_optimization_custody, validate_selected_lowering_optimization_custody,
};
use selected_instruction_analyses::SelectedOptimizationRecord;

/// The issued representation and optional producer evidence for the driver.
#[derive(Debug)]
pub struct SelectedInstructionOptimizationOutput {
    pub program: selected_body::SelectedBody,
    pub replay: Option<SelectedOptimizationReplay>,
}

impl SelectedInstructionOptimizationOutput {
    pub(crate) fn new(
        body: std::sync::Arc<physical_program::NativeBodyFacts>,
        parts: selected_body::SelectedFactsParts,
        run: Option<CompletedRun>,
        structural: Option<StructuralRewriteRun>,
    ) -> Self {
        let replay = if body.retains_stage_inputs() {
            match (run, structural) {
                (None, None) => None,
                (run, structural) => Some(SelectedOptimizationReplay { run, structural }),
            }
        } else {
            None
        };
        Self {
            program: selected_body::SelectedBody::new(
                selected_body::issuer::SELECTED_BODY,
                body,
                parts,
            ),
            replay,
        }
    }
}

#[derive(Debug)]
pub(crate) enum CompletedRun {
    SelectedLowering(StagedSelectedLoweringOptimizationRun),
    PreAllocation(StagedPreAllocationOptimizationRun),
}

/// The completed selected-instruction rewrite runs of one compile, kept
/// for an explicit validator: the structural rewrites, the catalog slice
/// that followed them, or both. It is evidence beside the allocated
/// program, never input to a later stage.
#[derive(Debug)]
pub struct SelectedOptimizationReplay {
    run: Option<CompletedRun>,
    structural: Option<StructuralRewriteRun>,
}

impl SelectedOptimizationReplay {
    /// Re-execute every step with the producer from the run's own input,
    /// and require `record` (what an allocated program says produced it)
    /// to name exactly this run's completion and transformations. This
    /// establishes determinism and custody, not independent correctness;
    /// the selected structural rewrites also check their own
    /// postconditions.
    pub fn validate(
        &self,
        record: &SelectedOptimizationRecord,
    ) -> Result<(), SelectedOptimizationReplayError> {
        if let Some(structural) = &self.structural {
            validate_structural_rewrites(structural)
                .map_err(SelectedOptimizationReplayError::StructuralRewrite)?;
        }
        match &self.run {
            None => {
                let named = self
                    .structural
                    .as_ref()
                    .map(|structural| SelectedOptimizationRecord {
                        selected_lowering_output: Some(
                            selected_instructions::SelectedInstructionPlanHandle::of(
                                structural.output(),
                            ),
                        ),
                        ..SelectedOptimizationRecord::default()
                    });
                if named.as_ref() != Some(record) {
                    return Err(SelectedOptimizationReplayError::OtherProgram);
                }
            }
            Some(CompletedRun::SelectedLowering(run)) => {
                self.validate_structural_source(run.source_legality_stage())?;
                // `run.record()` names the program this run ended with and
                // carries its source's other phase output unchanged.
                if *record != run.record() {
                    return Err(SelectedOptimizationReplayError::OtherProgram);
                }
                validate_selected_lowering_optimization_custody(run)
                    .map_err(SelectedOptimizationReplayError::SelectedLowering)?;
            }
            Some(CompletedRun::PreAllocation(run)) => {
                self.validate_structural_source(run.source_legality_stage())?;
                if *record != run.record() {
                    return Err(SelectedOptimizationReplayError::OtherProgram);
                }
                validate_pre_allocation_optimization_custody(run)
                    .map_err(SelectedOptimizationReplayError::PreAllocation)?;
            }
        }
        Ok(())
    }

    /// A catalog slice that followed the structural rewrites must start
    /// from the program they produced, under the same selection, with a
    /// source record that names them. Without them it must start from a
    /// selection naming none.
    fn validate_structural_source(
        &self,
        source: &StagedOptimizedAllocationLegality,
    ) -> Result<(), SelectedOptimizationReplayError> {
        let named = source.record().selected_lowering_output.as_ref();
        match &self.structural {
            None if named.is_none()
                && selected_structural_rewrites(source.selections()).is_empty() =>
            {
                Ok(())
            }
            None => Err(SelectedOptimizationReplayError::StructuralRewrite(
                StructuralRewriteValidationError::SelectionMismatch,
            )),
            Some(structural) => {
                let start = source.selected().shared_selected_plan();
                if !named.is_some_and(|handle| handle.names(structural.output()))
                    || structural.selections() != source.selections()
                    || !std::sync::Arc::ptr_eq(structural.output(), &start)
                        && **structural.output() != *start
                {
                    return Err(SelectedOptimizationReplayError::OtherProgram);
                }
                Ok(())
            }
        }
    }
}

/// Why a retained rewrite run failed its determinism and custody check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectedOptimizationReplayError {
    /// The run is not the one the checked program's record names.
    OtherProgram,
    SelectedLowering(OptimizedLiteralFoldCustodyError),
    PreAllocation(OptimizedPreAllocationCustodyError),
    StructuralRewrite(StructuralRewriteValidationError),
}

failed_display!(
    SelectedOptimizationReplayError,
    "selected-instruction optimization replay failed"
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectedInstructionOptimizationError {
    Liveness(OptimizedLivenessCustodyError),
    LiveRanges(OptimizedLiveRangeCustodyError),
    Legality(OptimizedAllocationLegalityCustodyError),
    Rewrite(OptimizedLiteralFoldCustodyError),
    PreAllocation(OptimizedPreAllocationCustodyError),
    StructuralRewrite(StructuralRewriteError),
    InvariantViolation(selected_instructions::SelectedFunctionInvariantError),
    UnsupportedComposition,
}

failed_display!(
    SelectedInstructionOptimizationError,
    "selected-instruction optimization failed"
);

impl SelectedInstructionOptimizationError {
    /// The selected optimization that this target has no implementation of, when that
    /// is why the run failed.
    pub fn unimplemented_optimization(&self) -> Option<optimization_core::Optimization> {
        use crate::selected_rewrites::{LiteralFoldError, OptimizedLiteralFoldCustodyError};
        match self {
            Self::Rewrite(OptimizedLiteralFoldCustodyError::Fold(
                LiteralFoldError::UnsupportedTarget { optimization },
            ))
            | Self::StructuralRewrite(StructuralRewriteError::UnsupportedTarget { optimization }) => {
                Some(*optimization)
            }
            Self::Liveness(_)
            | Self::LiveRanges(_)
            | Self::Legality(_)
            | Self::Rewrite(_)
            | Self::PreAllocation(_)
            | Self::StructuralRewrite(_)
            | Self::InvariantViolation(_)
            | Self::UnsupportedComposition => None,
        }
    }
}
