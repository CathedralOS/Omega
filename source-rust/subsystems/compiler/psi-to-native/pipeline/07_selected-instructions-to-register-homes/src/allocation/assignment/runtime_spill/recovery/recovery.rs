//! Runtime spill/split/rematerialization recovery entry points, reanalysis helpers, and publication.

mod batch_loop;
mod candidates;
mod selection;
mod single_function;

use batch_loop::recover_over;
use candidates::is_recovery_candidate;
pub(crate) use candidates::{BatchFunctionIndex, candidates, transformations};
pub(crate) use selection::FailedDomain;
#[cfg(test)]
use selection::candidate_position;
use selection::{
    FunctionRoster, admissible_split_indexed, select_roster_candidate, step_dominance,
};
use single_function::SingleFunctionRecovered;
#[cfg(test)]
pub(crate) use single_function::recover_single_function;
#[cfg(not(test))]
use single_function::recover_single_function;

use super::{
    RuntimeSpillAllocation, RuntimeSpillAllocationError, RuntimeSpillFacts,
    RuntimeSpillManifestBase, RuntimeSpillSource, RuntimeSpillStep, RuntimeSpillStepRewrite,
};
use crate::allocation::assignment::home_assignment::compute::FunctionHomeReuse;
use crate::allocation::{
    BlockDominance, RuntimeSpillError, RuntimeSpillSpanPolicy, StagedOptimizedSelectedReanalysis,
    materialize_selected_fixed_occurrences, rematerialize_selected_runtime_value,
    spill_selected_runtime_value, spill_selected_runtime_value_with_crossing_status,
    split_selected_runtime_value,
};
use crate::allocation::{ValidatedRuntimeSpill, ValidatedRuntimeSplit, ValidatedSelectedAnalysis};
use optimization_core::OptimizationWorkBudget;
use register_homes::PostAllocationSelectedTransformation;
use selected_instruction_analyses::SelectedProgramView;
use selected_instruction_analyses::{
    RecoveryReanalysisError, SelectedProgramRef, StagedOptimizedAllocationLegality,
    UnsealedRecoveryFacts, ValidatedAllocationLegality, ValidatedAllocatorAvailability,
    ValidatedLiveRanges,
};
use selected_instructions::{FunctionLiveRanges, SelectedInstructionPlan, VirtualRegisterId};

fn pressure_trace_enabled(function: usize) -> bool {
    std::env::var("OMEGA_TRACE_ALLOCATOR_FUNCTION")
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
        == Some(function)
}

fn trace_pressure_register(
    body: &selected_instructions::SelectedFunction,
    register: VirtualRegisterId,
) {
    let Some(register) = body.virtual_registers.get(register.0 as usize) else {
        return;
    };
    eprintln!(
        "allocator pressure machine {:?}: {register:?}",
        body.machine
    );
    for block in body.blocks.iter() {
        for instruction in &block.instructions {
            if instruction
                .operands
                .iter()
                .any(|operand| operand.virtual_register == register.id)
            {
                eprintln!(
                    "  {:?} {:?} {:?} {:?}",
                    block.id, instruction.id, instruction.kind, instruction.operands
                );
            }
        }
    }
}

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

fn reanalyze_unsealed(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    availability: &ValidatedAllocatorAvailability,
    previous: &impl ValidatedSelectedAnalysis,
    current_facts: &UnsealedRecoveryFacts,
    selected: &impl ValidatedSelectedAnalysis,
) -> Result<UnsealedRecoveryFacts, RuntimeSpillAllocationError> {
    current_facts
        .reanalyze_changed_functions(
            previous,
            selected,
            availability,
            environment.physical(),
            environment.reservations(),
        )
        .map_err(|error| match error {
            RecoveryReanalysisError::Liveness(error) => {
                RuntimeSpillAllocationError::Liveness(error)
            }
            RecoveryReanalysisError::Ranges(error) => RuntimeSpillAllocationError::Ranges(error),
            RecoveryReanalysisError::Legality(error) => {
                RuntimeSpillAllocationError::Legality(error)
            }
        })
}

#[allow(clippy::too_many_arguments)]
fn seal_recovery_facts(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    availability: &ValidatedAllocatorAvailability,
    anchor_selected: &impl ValidatedSelectedAnalysis,
    anchor_ranges: &ValidatedLiveRanges,
    anchor_legality: &ValidatedAllocationLegality,
    unsealed: UnsealedRecoveryFacts,
    selected: &impl ValidatedSelectedAnalysis,
) -> Result<RuntimeSpillFacts, RuntimeSpillAllocationError> {
    let (liveness, ranges, legality) = unsealed
        .seal(
            anchor_selected,
            anchor_ranges,
            anchor_legality,
            selected,
            availability,
            environment.identity(),
        )
        .map_err(RuntimeSpillAllocationError::Legality)?;
    Ok(RuntimeSpillFacts {
        liveness,
        ranges,
        legality,
    })
}

struct SpillPressureProbe {
    rewrite: ValidatedRuntimeSpill,
    facts: UnsealedRecoveryFacts,
    failure: crate::allocation::RegisterHomeError,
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
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(RuntimeSpillSource::Legality(source), home_reuse)
}

pub(crate) fn recover_after_fixed_view_copies(
    reanalysis: StagedOptimizedSelectedReanalysis,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(
        RuntimeSpillSource::FixedViewCopies(reanalysis),
        FunctionHomeReuse::default(),
    )
}

pub(crate) fn recover_after_declined_fixed_view_probe(
    legality: StagedOptimizedAllocationLegality,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(
        RuntimeSpillSource::DeclinedFixedView(legality),
        FunctionHomeReuse::default(),
    )
}

pub(crate) fn recover_after_active_resident_rematerialization(
    pressure: crate::allocation::StagedOptimizedActiveResidentRematerializationPressure,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    recover_over(
        RuntimeSpillSource::ActiveResidentRematerialization(pressure),
        FunctionHomeReuse::default(),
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
    source: RuntimeSpillSource,
    rewrite: RuntimeSpillStepRewrite,
    facts: UnsealedRecoveryFacts,
    home_reuse: &mut FunctionHomeReuse,
    recorded: &[PostAllocationSelectedTransformation],
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    let resolved = source.resolve();
    let environment = resolved.legality_stage.register_environment();
    let availability = resolved.legality_stage.allocator_availability();
    let facts = seal_recovery_facts(
        environment,
        availability,
        &resolved.base,
        resolved.ranges,
        resolved.legality,
        facts,
        &rewrite.selected(),
    )?;
    let homes = assign_reusing(
        environment,
        &facts.ranges,
        &facts.legality,
        Some(home_reuse),
    )
    .map_err(RuntimeSpillAllocationError::Homes)?;
    let manifest = project_recovery_manifest(
        &resolved.manifest,
        recorded,
        &facts.ranges,
        &facts.legality,
        &homes,
    )?;
    Ok(RuntimeSpillAllocation {
        source,
        last: RuntimeSpillStep { rewrite },
        facts,
        homes,
        manifest,
    })
}

fn remap_home_error_function(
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
