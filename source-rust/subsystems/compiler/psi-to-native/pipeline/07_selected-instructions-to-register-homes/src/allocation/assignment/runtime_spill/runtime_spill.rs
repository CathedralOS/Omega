#[path = "recovery/recovery.rs"]
pub(crate) mod recovery;

use crate::allocation::{AssignedRegisterHomes, ValidatedPostAllocationOptimizationManifest};
use crate::allocation::{
    FixedOccurrencesError, RuntimeRematerializationError, RuntimeSpillError, RuntimeSplitError,
    StagedOptimizedSelectedReanalysis,
};
use crate::allocation::{
    ValidatedFixedOccurrences, ValidatedRuntimeRematerialization, ValidatedRuntimeSpill,
    ValidatedRuntimeSplit,
};
pub(crate) use recovery::{
    assign_source_reusing, recover_after_active_resident_rematerialization,
    recover_after_declined_fixed_view_probe, recover_after_fixed_view_copies, recover_with_reuse,
};
use register_homes::{
    PostAllocationOptimizationManifestError, PostAllocationSelectedTransformation,
};
use selected_instruction_analyses::{
    AllocationLegalityError, LiveRangeError, LivenessError, SelectedOptimizationRecord,
    SelectedProgramRef, StagedOptimizedAllocationLegality, ValidatedAllocationLegality,
    ValidatedLiveRanges, ValidatedLiveness,
};
use selected_instructions::{SelectedInstructionPlan, StagedOptimizedCustodyCore};

#[derive(Debug)]
pub(crate) struct RuntimeSpillAllocation {
    pub(crate) source: RuntimeSpillSource,
    pub(crate) last: RuntimeSpillStep,
    pub(crate) facts: RuntimeSpillFacts,
    pub(crate) homes: AssignedRegisterHomes,
    pub(crate) manifest: ValidatedPostAllocationOptimizationManifest,
}

#[derive(Debug)]
pub(crate) enum RuntimeSpillSource {
    Legality(StagedOptimizedAllocationLegality),
    DeclinedFixedView(StagedOptimizedAllocationLegality),
    FixedViewCopies(StagedOptimizedSelectedReanalysis),
    ActiveResidentRematerialization(
        crate::allocation::StagedOptimizedActiveResidentRematerializationPressure,
    ),
}

/// What every runtime-spill manifest starts from: the legality stage's
/// custody (its unit, selections and budget), the program's Omega 04
/// history, and the recovery rewrites allocation applied before it started
/// spilling.
#[derive(Debug)]
pub(crate) struct RuntimeSpillManifestBase {
    pub(crate) upstream: StagedOptimizedCustodyCore,
    pub(crate) history: SelectedOptimizationRecord,
    pub(crate) prefix: Vec<PostAllocationSelectedTransformation>,
}

pub(crate) struct ResolvedSpillSource<'source> {
    pub(crate) legality_stage: &'source StagedOptimizedAllocationLegality,
    pub(crate) base: SelectedProgramRef<'source>,
    pub(crate) liveness: &'source ValidatedLiveness,
    pub(crate) ranges: &'source ValidatedLiveRanges,
    pub(crate) legality: &'source ValidatedAllocationLegality,
    pub(crate) manifest: RuntimeSpillManifestBase,
}

impl RuntimeSpillSource {
    fn legality_stage(&self) -> &StagedOptimizedAllocationLegality {
        match self {
            Self::Legality(source) | Self::DeclinedFixedView(source) => source,
            Self::FixedViewCopies(reanalysis) => {
                reanalysis.transformation_stage().source_legality_stage()
            }
            Self::ActiveResidentRematerialization(pressure) => pressure.source(),
        }
    }

    admitted_stage_accessors!(fn pub(crate), legality_stage);

    pub(crate) fn history(&self) -> &SelectedOptimizationRecord {
        self.legality_stage().record()
    }

    pub(crate) fn resolve(&self) -> ResolvedSpillSource<'_> {
        let legality_stage = self.legality_stage();
        let manifest = |prefix| RuntimeSpillManifestBase {
            upstream: legality_stage.custody().core(),
            history: legality_stage.record().clone(),
            prefix,
        };
        match self {
            Self::Legality(legality) | Self::DeclinedFixedView(legality) => ResolvedSpillSource {
                legality_stage,
                base: SelectedProgramRef::new(legality.selected()),
                liveness: legality.liveness(),
                ranges: legality.ranges(),
                legality: legality.legality(),
                manifest: manifest(Vec::new()),
            },
            Self::FixedViewCopies(reanalysis) => ResolvedSpillSource {
                legality_stage,
                base: SelectedProgramRef::new(reanalysis.transformation_stage().copies()),
                liveness: reanalysis.liveness(),
                ranges: reanalysis.ranges(),
                legality: reanalysis.legality(),
                manifest: manifest(vec![PostAllocationSelectedTransformation::FixedViewCopy]),
            },
            Self::ActiveResidentRematerialization(pressure) => ResolvedSpillSource {
                legality_stage,
                base: SelectedProgramRef::new(pressure.rematerialization()),
                liveness: pressure.liveness(),
                ranges: pressure.ranges(),
                legality: pressure.legality(),
                manifest: manifest(vec![
                    PostAllocationSelectedTransformation::PressureRematerialization,
                ]),
            },
        }
    }
}

#[derive(Debug)]
pub(crate) struct RuntimeSpillStep {
    pub(crate) rewrite: RuntimeSpillStepRewrite,
}

#[derive(Debug, Clone)]
pub(crate) enum RuntimeSpillStepRewrite {
    FixedOccurrences(ValidatedFixedOccurrences),
    Split(ValidatedRuntimeSplit),
    Spill(ValidatedRuntimeSpill),
    Rematerialization(ValidatedRuntimeRematerialization),
    Merged(selected_instructions::SelectedProgram),
}

impl RuntimeSpillStepRewrite {
    pub(crate) fn transformation(&self) -> PostAllocationSelectedTransformation {
        match self {
            Self::FixedOccurrences(_) => PostAllocationSelectedTransformation::FixedOccurrences,
            Self::Split(_) => PostAllocationSelectedTransformation::RuntimeSplit,
            Self::Spill(_) => PostAllocationSelectedTransformation::RuntimeSpill,
            Self::Rematerialization(_) => {
                PostAllocationSelectedTransformation::RuntimeRematerialization
            }
            Self::Merged(_) => unreachable!("merged recovery records per-step transformations"),
        }
    }

    pub(crate) fn transformed(&self) -> &SelectedInstructionPlan {
        match self {
            Self::FixedOccurrences(rewrite) => rewrite.transformed(),
            Self::Split(rewrite) => rewrite.transformed(),
            Self::Spill(rewrite) => rewrite.transformed(),
            Self::Rematerialization(rewrite) => rewrite.transformed(),
            Self::Merged(program) => program.plan(),
        }
    }

    pub(crate) fn selected(&self) -> SelectedProgramRef<'_> {
        match self {
            Self::FixedOccurrences(rewrite) => SelectedProgramRef::new(rewrite),
            Self::Split(rewrite) => SelectedProgramRef::new(rewrite),
            Self::Spill(rewrite) => SelectedProgramRef::new(rewrite),
            Self::Rematerialization(rewrite) => SelectedProgramRef::new(rewrite),
            Self::Merged(program) => SelectedProgramRef::new(program),
        }
    }
}

#[derive(Debug)]
pub(crate) struct RuntimeSpillFacts {
    pub(crate) liveness: ValidatedLiveness,
    pub(crate) ranges: ValidatedLiveRanges,
    pub(crate) legality: ValidatedAllocationLegality,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RuntimeSpillAllocationError {
    FixedOccurrences(FixedOccurrencesError),
    Rewrite(RuntimeSpillError),
    Rematerialization(RuntimeRematerializationError),
    Split(RuntimeSplitError),
    Liveness(LivenessError),
    Ranges(LiveRangeError),
    Legality(AllocationLegalityError),
    Homes(crate::allocation::RegisterHomeError),
    Manifest(PostAllocationOptimizationManifestError),
    RecoveryNotRequired,
}

failed_display!(
    RuntimeSpillAllocationError,
    "runtime spill allocation failed"
);
