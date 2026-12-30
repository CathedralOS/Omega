// Orchestrate iterative runtime spill, split, and rematerialization recovery
// when register-home assignment hits register pressure or pre-legality
// `NoCandidateViews` sites, then reanalyze and publish the final allocation.
//
// Callers enter through the source-specific entry points (`recover_with_reuse`,
// `recover_after_fixed_view_copies`, `recover_after_declined_fixed_view_probe`,
// `recover_after_active_resident_rematerialization`, and
// `recover_before_legality`). Each entry materializes fixed occurrences,
// delegates multi-function parallel recovery or sequential fallback to
// `batch_loop` (which in turn runs `single_function` per failing function),
// incrementally reanalyzes only changed functions through
// `UnsealedRecoveryFacts`, and seals the final liveness/ranges/legality,
// register homes, and `PostAllocationOptimizationManifest` in
// `publish_recovery`.
//
// This anchor owns the recovery entry points, incremental reanalysis glue, and
// publication. Candidate enumeration and loop topology live in `candidates.rs`,
// victim selection in `selection.rs`, loop-local MIN distances in `next_use.rs`,
// and clique-shortage frontier trials in `frontier.rs`.
//
// Candidate ranking and loop-depth unit tests live in `candidate_tests.rs`.

mod batch_loop;
mod candidates;
pub(crate) use candidates::{LoopTopologyScratch, compute_loop_depths_into};
mod next_use;
mod selection;
mod single_function;

fn pressure_function(error: &crate::allocation::RegisterHomeError) -> Option<usize> {
    match error {
        crate::allocation::RegisterHomeError::NoCompatibleHome { function, .. }
        | crate::allocation::RegisterHomeError::NoCommonCandidate { function, .. }
        | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions { function, .. } => {
            Some(*function)
        }
        crate::allocation::RegisterHomeError::RootMismatch
        | crate::allocation::RegisterHomeError::FunctionMismatch { .. }
        | crate::allocation::RegisterHomeError::VirtualRegisterMismatch { .. }
        | crate::allocation::RegisterHomeError::NoLivePoints { .. }
        | crate::allocation::RegisterHomeError::IntervalOverflow { .. }
        | crate::allocation::RegisterHomeError::UnknownOrIncompatibleView { .. }
        | crate::allocation::RegisterHomeError::UnsupportedTiedTopology { .. }
        | crate::allocation::RegisterHomeError::UnsupportedEdgeTransfer { .. }
        | crate::allocation::RegisterHomeError::TiedRegistersInterfere { .. }
        | crate::allocation::RegisterHomeError::NoCommonTiedComponent { .. } => None,
    }
}
use batch_loop::{recover_before_legality as recover_before_legality_loop, recover_over};
use candidates::is_recovery_candidate;
pub(crate) use candidates::{BatchFunctionIndex, candidates, transformations};
pub(crate) use selection::FailedDomain;
use selection::{
    FunctionRoster, admissible_rematerialization, admissible_split,
    select_cold_headroom_candidates, select_spill, step_dominance,
};
#[cfg(test)]
use selection::{candidate_position, select_roster_candidate};
pub(crate) use single_function::{
    SingleFunctionRecovered, SingleFunctionRecoveryInput, SingleFunctionRecoveryScratch,
    recover_single_function_no_candidate_views, recover_with_callees,
};
#[cfg(test)]
pub(crate) use single_function::{recover_single_function, recover_single_function_with_search};

use super::{
    ReleasedSpillSource, RuntimeSpillAllocation, RuntimeSpillAllocationError, RuntimeSpillFacts,
    RuntimeSpillManifestBase, RuntimeSpillSource, RuntimeSpillStep, RuntimeSpillStepRewrite,
};
use crate::allocation::assignment::home_assignment::compute::FunctionHomeReuse;
use crate::allocation::{
    BlockDominance, RuntimeSpillError, RuntimeSpillSpanPolicy, StagedOptimizedSelectedReanalysis,
    materialize_selected_fixed_occurrences, rematerialize_selected_runtime_value,
    spill_selected_runtime_value_with_crossing_status, split_selected_runtime_value,
};
use crate::allocation::{
    ValidatedRuntimeRematerialization, ValidatedRuntimeSpill, ValidatedRuntimeSplit,
    ValidatedSelectedAnalysis,
};
use optimization_core::OptimizationWorkBudget;
use register_homes::PostAllocationSelectedTransformation;
use selected_instruction_analyses::SelectedProgramView;
use selected_instruction_analyses::{
    NoCandidateViewsSite, PartialLegalityRecoveryFacts, RecoveryReanalysisError,
    SelectedProgramRef, StagedOptimizedAllocationLegality, StagedOptimizedLiveRanges,
    UnsealedRecoveryFacts, ValidatedAllocationLegality, ValidatedAllocatorAvailability,
    ValidatedLiveRanges, reanalyze_single_function_legality,
};
use selected_instructions::{FunctionLiveRanges, SelectedInstructionPlan, VirtualRegisterId};

pub(crate) fn assign_source_reusing(
    source: &StagedOptimizedAllocationLegality,
    reuse: &mut FunctionHomeReuse,
) -> Result<crate::allocation::AssignedRegisterHomes, crate::allocation::RegisterHomeError> {
    assign_reusing(
        source.register_environment(),
        source.ranges(),
        source.legality(),
        Some(reuse),
    )
}

const BATCH_THRESHOLD: usize = 8;

#[derive(Clone, Copy)]
enum RewriteScope {
    FailedDomain,
    InterferingDomains,
}

fn assign_reusing(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    reuse: Option<&mut FunctionHomeReuse>,
) -> Result<crate::allocation::AssignedRegisterHomes, crate::allocation::RegisterHomeError> {
    crate::allocation::assignment::home_assignment::assign_register_homes_reusing(
        legality,
        ranges,
        environment,
        reuse,
    )
}

pub(crate) fn map_reanalysis_error(error: RecoveryReanalysisError) -> RuntimeSpillAllocationError {
    match error {
        RecoveryReanalysisError::Liveness(error) => RuntimeSpillAllocationError::Liveness(error),
        RecoveryReanalysisError::Ranges(error) => RuntimeSpillAllocationError::Ranges(error),
        RecoveryReanalysisError::Legality(error) => RuntimeSpillAllocationError::Legality(error),
    }
}

fn reanalyze_unsealed(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    availability: &ValidatedAllocatorAvailability,
    previous: &impl ValidatedSelectedAnalysis,
    current_facts: &UnsealedRecoveryFacts,
    selected: &impl ValidatedSelectedAnalysis,
) -> Result<UnsealedRecoveryFacts, RuntimeSpillAllocationError> {
    let mut scratch = selected_instruction_analyses::ReanalysisScratch::default();
    reanalyze_unsealed_with_scratch(
        environment,
        availability,
        previous,
        current_facts,
        selected,
        &mut scratch,
    )
}

fn reanalyze_unsealed_with_scratch(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    availability: &ValidatedAllocatorAvailability,
    previous: &impl ValidatedSelectedAnalysis,
    current_facts: &UnsealedRecoveryFacts,
    selected: &impl ValidatedSelectedAnalysis,
    scratch: &mut selected_instruction_analyses::ReanalysisScratch,
) -> Result<UnsealedRecoveryFacts, RuntimeSpillAllocationError> {
    scratch
        .reanalyze_changed_functions(
            current_facts,
            previous,
            selected,
            availability,
            environment.physical(),
            environment.reservations(),
        )
        .map_err(map_reanalysis_error)
}

fn seal_recovery_facts(
    source: &ReleasedSpillSource,
    unsealed: UnsealedRecoveryFacts,
    selected: &impl ValidatedSelectedAnalysis,
    retain_liveness: bool,
) -> Result<RuntimeSpillFacts, RuntimeSpillAllocationError> {
    let (_liveness, ranges, legality) = unsealed
        .seal_from_anchor_counts(
            &source.anchor_range_counts,
            source.anchor_legality_counts.as_ref(),
            selected_instruction_analyses::RecoverySealTarget {
                selected,
                availability: &source.availability,
                register_environment: source.environment.identity(),
                materialize_liveness: retain_liveness,
            },
        )
        .map_err(RuntimeSpillAllocationError::Legality)?;
    Ok(RuntimeSpillFacts {
        #[cfg(test)]
        liveness: _liveness,
        ranges,
        legality,
    })
}

struct SpillPressureProbe {
    rewrite: ValidatedRuntimeSpill, // Crossing-span spill already reanalyzed during a single-failure probe.
    facts: UnsealedRecoveryFacts, // Unsealed facts from that probe, reused if the fallback spill produces the identical rewrite.
    failure: crate::allocation::RegisterHomeError, // First remaining home-assignment failure observed by the probe.
}

impl SpillPressureProbe {
    fn reuse_for(
        self,
        bounded: &ValidatedRuntimeSpill,
    ) -> Option<(UnsealedRecoveryFacts, crate::allocation::RegisterHomeError)> {
        (self.rewrite.receipt() == bounded.receipt()
            && self.rewrite.transformed() == bounded.transformed())
        .then_some((self.facts, self.failure))
    }
}

pub(crate) fn recover_with_reuse(
    source: StagedOptimizedAllocationLegality,
    home_reuse: FunctionHomeReuse,
    search: selected_instruction_analyses::RecoverySearch,
    retain_liveness: bool,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(
        RuntimeSpillSource::Legality(source),
        home_reuse,
        search,
        retain_liveness,
    )
}

pub(crate) fn recover_after_fixed_view_copies(
    reanalysis: StagedOptimizedSelectedReanalysis,
    retain_liveness: bool,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(
        RuntimeSpillSource::FixedViewCopies(reanalysis),
        FunctionHomeReuse::default(),
        Default::default(),
        retain_liveness,
    )
}

pub(crate) fn recover_after_declined_fixed_view_probe(
    legality: StagedOptimizedAllocationLegality,
    retain_liveness: bool,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(
        RuntimeSpillSource::DeclinedFixedView(legality),
        FunctionHomeReuse::default(),
        Default::default(),
        retain_liveness,
    )
}

pub(crate) fn recover_after_active_resident_rematerialization(
    pressure: crate::allocation::StagedOptimizedActiveResidentRematerializationPressure,
    reuse: FunctionHomeReuse,
    search: selected_instruction_analyses::RecoverySearch,
    retain_liveness: bool,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(
        RuntimeSpillSource::ActiveResidentRematerialization(pressure),
        reuse,
        search,
        retain_liveness,
    )
}

pub(crate) fn recover_before_legality(
    ranges: StagedOptimizedLiveRanges,
    availability: ValidatedAllocatorAvailability,
    cached_legality: Vec<Option<std::sync::Arc<register_homes::FunctionAllocationLegality>>>,
    search: selected_instruction_analyses::RecoverySearch,
    retain_liveness: bool,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_before_legality_loop(
        ranges,
        availability,
        cached_legality,
        search,
        retain_liveness,
    )
}

fn project_recovery_manifest(
    base: &RuntimeSpillManifestBase,
    recorded: &[PostAllocationSelectedTransformation],
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    homes: &crate::allocation::AssignedRegisterHomes,
) -> Result<
    crate::allocation::ValidatedPostAllocationOptimizationManifest,
    RuntimeSpillAllocationError,
> {
    crate::allocation::assignment::post_allocation_manifest::project_post_allocation_optimization_manifest(
        base.upstream,
        &base.history,
        &transformations(&base.prefix, recorded),
        ranges,
        legality,
        homes,
    )
    .map_err(RuntimeSpillAllocationError::Manifest)
}

fn publish_recovery(
    source: ReleasedSpillSource,
    rewrite: RuntimeSpillStepRewrite,
    facts: UnsealedRecoveryFacts,
    home_reuse: &mut FunctionHomeReuse,
    recorded: &[PostAllocationSelectedTransformation],
    retain_liveness: bool,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    let facts = seal_recovery_facts(&source, facts, &rewrite.selected(), retain_liveness)?;
    let homes = crate::allocation::assignment::home_assignment::assign_register_homes_taking(
        &facts.legality,
        &facts.ranges,
        &source.environment,
        home_reuse,
    )
    .map_err(RuntimeSpillAllocationError::Homes)?;
    let manifest = project_recovery_manifest(
        &source.manifest,
        recorded,
        &facts.ranges,
        &facts.legality,
        &homes,
    )?;
    Ok(RuntimeSpillAllocation {
        #[cfg(test)]
        source,
        last: RuntimeSpillStep { rewrite },
        facts,
        homes,
        manifest,
    })
}

pub(crate) fn remap_home_error_function(
    error: crate::allocation::RegisterHomeError,
    function: usize,
) -> crate::allocation::RegisterHomeError {
    use crate::allocation::RegisterHomeError;
    match error {
        RegisterHomeError::RootMismatch => RegisterHomeError::RootMismatch,
        RegisterHomeError::FunctionMismatch { .. } => {
            RegisterHomeError::FunctionMismatch { function }
        }
        RegisterHomeError::VirtualRegisterMismatch { register, .. } => {
            RegisterHomeError::VirtualRegisterMismatch { function, register }
        }
        RegisterHomeError::UnresolvedEntryTransitions {
            register, count, ..
        } => RegisterHomeError::UnresolvedEntryTransitions {
            function,
            register,
            count,
        },
        RegisterHomeError::NoLivePoints { register, .. } => {
            RegisterHomeError::NoLivePoints { function, register }
        }
        RegisterHomeError::IntervalOverflow { register, .. } => {
            RegisterHomeError::IntervalOverflow { function, register }
        }
        RegisterHomeError::NoCommonCandidate { register, .. } => {
            RegisterHomeError::NoCommonCandidate { function, register }
        }
        RegisterHomeError::UnknownOrIncompatibleView { register, view, .. } => {
            RegisterHomeError::UnknownOrIncompatibleView {
                function,
                register,
                view,
            }
        }
        RegisterHomeError::NoCompatibleHome { register, .. } => {
            RegisterHomeError::NoCompatibleHome { function, register }
        }
        RegisterHomeError::UnsupportedTiedTopology { instruction, .. } => {
            RegisterHomeError::UnsupportedTiedTopology {
                function,
                instruction,
            }
        }
        RegisterHomeError::UnsupportedEdgeTransfer { edge, .. } => {
            RegisterHomeError::UnsupportedEdgeTransfer { function, edge }
        }
        RegisterHomeError::TiedRegistersInterfere { lower, higher, .. } => {
            RegisterHomeError::TiedRegistersInterfere {
                function,
                lower,
                higher,
            }
        }
        RegisterHomeError::NoCommonTiedComponent {
            leader,
            member_count,
            ..
        } => RegisterHomeError::NoCommonTiedComponent {
            function,
            leader,
            member_count,
        },
    }
}

fn inadmissible(error: &RuntimeSpillError) -> bool {
    matches!(
        error,
        RuntimeSpillError::UnsupportedValue
            | RuntimeSpillError::UnsupportedUse
            | RuntimeSpillError::UnsupportedControlFlow
    )
}

#[cfg(test)]
pub(crate) mod candidate_tests;
