// Runtime spill recovery: types, source normalization, and entry points for
// resolving register-home allocation pressure and pre-legality
// `NoCandidateViews` failures.
//
// When direct home assignment fails because too many live values compete for
// physical registers (or a register has no legal candidate views before
// legality seals), recovery iteratively rewrites the selected instruction plan
// — via fixed-occurrence copies, live-range splits, rematerializations, or
// stack spills — and reanalyzes liveness, live ranges, and allocation legality
// until every function receives a valid `AssignedRegisterHomes`.
//
// Allocation can enter recovery from five upstream states (`RuntimeSpillSource`):
// an ordinary legality stage, a declined fixed-view probe, a post-fixed-view-copy
// reanalysis, an active-resident rematerialization pass, or pre-legality live
// ranges. `RuntimeSpillSource::resolve` normalizes all five into one
// `ResolvedSpillSource` carrying the starting custody core, Omega 04
// optimization history, and any transformation prefix already applied so the
// resulting `ValidatedPostAllocationOptimizationManifest` stays continuous.

// Scope boundary: this module owns the recovery data model, source resolution,
// and orchestration entry points (delegated to `recovery/`). It does not
// implement the underlying IR rewrites (see `allocation/rewrites/`) or the
// home-assignment solver itself (see `allocation/home_assignment/`).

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
    recover_after_declined_fixed_view_probe, recover_after_fixed_view_copies,
    recover_before_legality, recover_with_reuse,
};
use register_homes::{
    PostAllocationOptimizationManifestError, PostAllocationSelectedTransformation,
};
use selected_instruction_analyses::{
    AllocationLegalityAnchorCounts, AllocationLegalityError, LiveRangeAnchorCounts, LiveRangeError,
    LivenessError, SelectedOptimizationRecord, SelectedProgramRef,
    StagedOptimizedAllocationLegality, StagedOptimizedLiveRanges, ValidatedAllocationLegality,
    ValidatedAllocatorAvailability, ValidatedLiveRanges, ValidatedLiveness,
};
use selected_instructions::{SelectedInstructionPlan, StagedOptimizedCustodyCore};

/// Lightweight metadata retained after the dead pre-recovery selected program,
/// liveness, live ranges, and legality tables have been released.
#[derive(Debug)]
pub(crate) struct ReleasedSpillSource {
    pub(crate) environment: register_environment::ValidatedTargetRegisterEnvironment,
    pub(crate) availability: ValidatedAllocatorAvailability,
    pub(crate) selections: optimization_core::OptimizationSelections,
    pub(crate) budget: optimization_core::OptimizationWorkBudget,
    pub(crate) manifest: RuntimeSpillManifestBase,
    pub(crate) anchor_range_counts: LiveRangeAnchorCounts,
    pub(crate) anchor_legality_counts: Option<AllocationLegalityAnchorCounts>,
}

impl ReleasedSpillSource {
    pub(crate) fn register_environment(
        &self,
    ) -> &register_environment::ValidatedTargetRegisterEnvironment {
        &self.environment
    }

    pub(crate) fn selections(&self) -> &optimization_core::OptimizationSelections {
        &self.selections
    }

    pub(crate) fn budget_per_pass(&self) -> optimization_core::OptimizationWorkBudget {
        self.budget
    }

    pub(crate) fn history(&self) -> &SelectedOptimizationRecord {
        &self.manifest.history
    }
}

#[derive(Debug)]
pub(crate) struct RuntimeSpillAllocation {
    pub(crate) source: ReleasedSpillSource,
    pub(crate) last: RuntimeSpillStep, // Final rewritten selected program that achieved valid homes.
    pub(crate) facts: RuntimeSpillFacts, // Reanalyzed liveness, live ranges, and legality matching `last`.
    pub(crate) homes: AssignedRegisterHomes,
    pub(crate) manifest: ValidatedPostAllocationOptimizationManifest,
}

impl RuntimeSpillAllocation {
    pub(crate) fn parallel_drop(self) {
        let Self {
            source,
            last,
            facts,
            homes,
            manifest,
        } = self;
        if worker_budget::current_workers() <= 1 {
            drop(manifest);
            drop(homes);
            drop(facts);
            drop(last);
            drop(source);
            return;
        }
        worker_budget::join(
            || {
                worker_budget::join(|| drop(source), || last.rewrite.parallel_drop());
            },
            || {
                worker_budget::join(
                    || {
                        worker_budget::join(
                            || homes.parallel_drop(),
                            || facts.legality.parallel_drop(),
                        );
                    },
                    || {
                        worker_budget::join(
                            || {
                                worker_budget::join(
                                    || facts.ranges.parallel_drop(),
                                    || facts.liveness.parallel_drop(),
                                );
                            },
                            || drop(manifest),
                        );
                    },
                );
            },
        );
    }
}

#[derive(Debug)]
pub(crate) enum RuntimeSpillSource {
    Legality(StagedOptimizedAllocationLegality),
    DeclinedFixedView(StagedOptimizedAllocationLegality),
    FixedViewCopies(StagedOptimizedSelectedReanalysis),
    ActiveResidentRematerialization(
        crate::allocation::StagedOptimizedActiveResidentRematerializationPressure,
    ),
    PreLegalityLiveRanges {
        ranges: StagedOptimizedLiveRanges,
        availability: ValidatedAllocatorAvailability, // Legality has not sealed yet; `resolve()` yields `legality: None`.
    },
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
    pub(crate) environment: &'source register_environment::ValidatedTargetRegisterEnvironment,
    pub(crate) availability: &'source ValidatedAllocatorAvailability,
    pub(crate) budget: optimization_core::OptimizationWorkBudget,
    pub(crate) base: SelectedProgramRef<'source>,
    pub(crate) liveness: &'source ValidatedLiveness,
    pub(crate) ranges: &'source ValidatedLiveRanges,
    pub(crate) legality: Option<&'source ValidatedAllocationLegality>,
    pub(crate) manifest: RuntimeSpillManifestBase,
}

impl RuntimeSpillSource {
    /// Extract the lightweight metadata and anchor validation counts needed to
    /// seal recovery, then immediately drop the dead pre-recovery IR and
    /// analysis tables in parallel so peak memory stays bounded during recovery
    /// and machine-effect admission.
    pub(crate) fn into_released(self) -> ReleasedSpillSource {
        let released = {
            let resolved = self.resolve();
            ReleasedSpillSource {
                environment: resolved.environment.clone(),
                availability: resolved.availability.clone(),
                selections: self.selections().clone(),
                budget: resolved.budget,
                manifest: resolved.manifest,
                anchor_range_counts: resolved.ranges.anchor_counts(),
                anchor_legality_counts: resolved
                    .legality
                    .map(ValidatedAllocationLegality::anchor_counts),
            }
        };
        self.parallel_drop();
        released
    }

    pub(crate) fn parallel_drop(self) {
        match self {
            Self::Legality(legality) | Self::DeclinedFixedView(legality) => {
                legality.parallel_drop();
            }
            Self::PreLegalityLiveRanges { ranges, .. } => {
                ranges.parallel_drop();
            }
            Self::FixedViewCopies(_) | Self::ActiveResidentRematerialization(_) => {}
        }
    }

    fn legality_stage(&self) -> Option<&StagedOptimizedAllocationLegality> {
        match self {
            Self::Legality(source) | Self::DeclinedFixedView(source) => Some(source),
            Self::FixedViewCopies(reanalysis) => {
                Some(reanalysis.transformation_stage().source_legality_stage())
            }
            Self::ActiveResidentRematerialization(pressure) => Some(pressure.source()),
            Self::PreLegalityLiveRanges { .. } => None,
        }
    }

    pub(crate) fn selections(&self) -> &optimization_core::OptimizationSelections {
        match self {
            Self::PreLegalityLiveRanges { ranges, .. } => ranges.selections(),
            Self::Legality(_)
            | Self::DeclinedFixedView(_)
            | Self::FixedViewCopies(_)
            | Self::ActiveResidentRematerialization(_) => self
                .legality_stage()
                .expect("legality-backed spill source")
                .selections(),
        }
    }

    pub(crate) fn resolve(&self) -> ResolvedSpillSource<'_> {
        let manifest = |upstream: StagedOptimizedCustodyCore,
                        history: &SelectedOptimizationRecord,
                        prefix| RuntimeSpillManifestBase {
            upstream,
            history: history.clone(),
            prefix,
        };
        match self {
            Self::Legality(legality) | Self::DeclinedFixedView(legality) => ResolvedSpillSource {
                environment: legality.register_environment(),
                availability: legality.allocator_availability(),
                budget: legality.budget_per_pass(),
                base: SelectedProgramRef::new(legality.selected()),
                liveness: legality.liveness(),
                ranges: legality.ranges(),
                legality: Some(legality.legality()),
                manifest: manifest(legality.custody().core(), legality.record(), Vec::new()),
            },
            Self::FixedViewCopies(reanalysis) => {
                let legality_stage = reanalysis.transformation_stage().source_legality_stage();
                ResolvedSpillSource {
                    environment: legality_stage.register_environment(),
                    availability: legality_stage.allocator_availability(),
                    budget: legality_stage.budget_per_pass(),
                    base: SelectedProgramRef::new(reanalysis.transformation_stage().copies()),
                    liveness: reanalysis.liveness(),
                    ranges: reanalysis.ranges(),
                    legality: Some(reanalysis.legality()),
                    manifest: manifest(
                        legality_stage.custody().core(),
                        legality_stage.record(),
                        vec![PostAllocationSelectedTransformation::FixedViewCopy],
                    ),
                }
            }
            Self::ActiveResidentRematerialization(pressure) => {
                let legality_stage = pressure.source();
                ResolvedSpillSource {
                    environment: legality_stage.register_environment(),
                    availability: legality_stage.allocator_availability(),
                    budget: legality_stage.budget_per_pass(),
                    base: SelectedProgramRef::new(pressure.rematerialization()),
                    liveness: pressure.liveness(),
                    ranges: pressure.ranges(),
                    legality: Some(pressure.legality()),
                    manifest: manifest(
                        legality_stage.custody().core(),
                        legality_stage.record(),
                        vec![PostAllocationSelectedTransformation::PressureRematerialization],
                    ),
                }
            }
            Self::PreLegalityLiveRanges {
                ranges,
                availability,
            } => ResolvedSpillSource {
                environment: ranges.register_environment(),
                availability,
                budget: ranges.budget_per_pass(),
                base: SelectedProgramRef::new(ranges.selected()),
                liveness: ranges.liveness(),
                ranges: ranges.ranges(),
                legality: None,
                manifest: manifest(ranges.custody().core(), ranges.record(), Vec::new()),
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
    Merged(selected_instructions::SelectedProgram), // Multi-step or batched rewrite; per-step transformations are recorded separately, so `transformation()` must never be called on this variant.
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

    /// Release a rewrite whose program has been superseded. Functions still
    /// shared with another plan only lose this reference.
    pub(crate) fn parallel_drop(self) {
        use std::sync::Arc;
        let (source_plan, transformed_plan) = match &self {
            Self::FixedOccurrences(rewrite) => (
                Some(Arc::clone(rewrite.receipt().source_selected())),
                rewrite.shared_transformed(),
            ),
            Self::Split(rewrite) => (
                Some(Arc::clone(rewrite.receipt().source_selected())),
                rewrite.shared_transformed(),
            ),
            Self::Spill(rewrite) => (
                Some(Arc::clone(rewrite.receipt().source_selected())),
                rewrite.shared_transformed(),
            ),
            Self::Rematerialization(rewrite) => (
                Some(Arc::clone(rewrite.receipt().source_selected())),
                rewrite.shared_transformed(),
            ),
            Self::Merged(program) => (None, program.shared_plan()),
        };
        let source_plan = source_plan.filter(|src| !Arc::ptr_eq(src, &transformed_plan));
        drop(self);
        let drop_plan = |shared: Arc<SelectedInstructionPlan>| {
            if let Some(mut plan) = Arc::into_inner(shared) {
                if worker_budget::current_workers() > 1 {
                    use worker_budget::prelude::*;
                    plan.functions
                        .take_owned_entries()
                        .into_par_iter()
                        .with_min_len(64)
                        .for_each(drop);
                } else {
                    drop(plan);
                }
            }
        };
        if let Some(src) = source_plan {
            worker_budget::join(|| drop_plan(src), || drop_plan(transformed_plan));
        } else {
            drop_plan(transformed_plan);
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
}

failed_display!(
    RuntimeSpillAllocationError,
    "runtime spill allocation failed"
);
