// Drives per-function recovery for pre-legality `NoCandidateViews` and
// post-legality register-home pressure via rematerialization, splitting,
// cold-call splitting, and batched runtime spills.

use super::*;
use crate::register_mask::RegisterMask;

#[path = "frontier.rs"]
mod frontier;
#[path = "shortage.rs"]
mod shortage;

pub(crate) struct SingleFunctionNoCandidateRecovered {
    pub(super) func_idx: usize,
    pub(crate) function: std::sync::Arc<selected_instructions::SelectedFunction>,
    pub(super) liveness: std::sync::Arc<selected_instructions::FunctionLiveness>,
    pub(super) materialized: bool,
    pub(crate) ranges: std::sync::Arc<selected_instructions::FunctionLiveRanges>,
    pub(super) legality: std::sync::Arc<register_homes::FunctionAllocationLegality>,
    pub(super) recorded: Vec<PostAllocationSelectedTransformation>,
}

pub(crate) fn recover_single_function_no_candidate_views(
    func_idx: usize,
    initial_program: selected_instructions::SelectedProgram,
    initial_site: NoCandidateViewsSite,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    availability: &ValidatedAllocatorAvailability,
    budget: OptimizationWorkBudget,
) -> Result<SingleFunctionNoCandidateRecovered, RuntimeSpillAllocationError> {
    // Per-register attempt bitmask: first try rematerialization, crossing
    // spill, or split; if the same register still fails legality after
    // reanalysis, fall back to a per-use spill before giving up.
    const ATTEMPTED_STANDARD: u8 = 1;
    const ATTEMPTED_PER_USE: u8 = 2;
    let mut current = RuntimeSpillStepRewrite::Merged(initial_program);
    let mut recorded = Vec::new();
    let mut dominance = None;
    let mut attempted: Vec<u8> = Vec::new();
    let mut current_site = initial_site;
    let mut first_iteration = true;
    loop {
        if !first_iteration {
            match reanalyze_single_function_legality(
                &current.selected(),
                availability,
                environment.physical(),
                environment.reservations(),
            ) {
                Ok(Ok(unsealed)) => {
                    let function = current
                        .transformed()
                        .functions
                        .shared_at(0)
                        .expect("single-function recovery plan holds one function");
                    let (liveness, materialized, ranges, legality) =
                        unsealed.into_single_function();
                    return Ok(SingleFunctionNoCandidateRecovered {
                        func_idx,
                        function,
                        liveness,
                        materialized,
                        ranges,
                        legality,
                        recorded,
                    });
                }
                Ok(Err(site)) => {
                    current_site = site;
                }
                Err(error) => {
                    return Err(map_reanalysis_error(error));
                }
            }
        }
        first_iteration = false;
        let selected = current.selected();
        let register = VirtualRegisterId(current_site.register);
        let reg_idx = register.0 as usize;
        if reg_idx >= attempted.len() {
            attempted.resize(reg_idx + 1, 0);
        }
        let step = if (attempted[reg_idx] & ATTEMPTED_STANDARD) == 0 {
            attempted[reg_idx] |= ATTEMPTED_STANDARD;
            let step_dom = step_dominance(&mut dominance, &selected, 0)?;
            match rematerialize_selected_runtime_value(
                &selected,
                0,
                register,
                environment,
                budget,
                step_dom,
            ) {
                Ok(rewrite) => Some(RuntimeSpillStepRewrite::Rematerialization(rewrite)),
                Err(_) => match spill_selected_runtime_value_with_crossing_status(
                    &selected,
                    0,
                    register,
                    environment,
                    budget,
                    RuntimeSpillSpanPolicy::UnitWriteCrossing,
                    step_dom,
                ) {
                    Ok((rewrite, _)) => Some(RuntimeSpillStepRewrite::Spill(rewrite)),
                    Err(error) if inadmissible(&error) => {
                        match ValidatedRuntimeSplit::before_fixed_use(
                            &selected,
                            0,
                            register,
                            environment,
                            budget,
                        ) {
                            Ok(split) => Some(RuntimeSpillStepRewrite::Split(split)),
                            Err(error) if error.is_inadmissible() => {
                                match split_selected_runtime_value(
                                    &selected,
                                    0,
                                    register,
                                    environment,
                                    budget,
                                    step_dom,
                                ) {
                                    Ok(split) => Some(RuntimeSpillStepRewrite::Split(split)),
                                    Err(error) if error.is_inadmissible() => None,
                                    Err(error) => {
                                        return Err(RuntimeSpillAllocationError::Split(error));
                                    }
                                }
                            }
                            Err(error) => return Err(RuntimeSpillAllocationError::Split(error)),
                        }
                    }
                    Err(error) => return Err(RuntimeSpillAllocationError::Rewrite(error)),
                },
            }
        } else if (attempted[reg_idx] & ATTEMPTED_PER_USE) == 0 {
            attempted[reg_idx] |= ATTEMPTED_PER_USE;
            let step_dom = step_dominance(&mut dominance, &selected, 0)?;
            match spill_selected_runtime_value_with_crossing_status(
                &selected,
                0,
                register,
                environment,
                budget,
                RuntimeSpillSpanPolicy::PerUse,
                step_dom,
            ) {
                Ok((rewrite, _)) => Some(RuntimeSpillStepRewrite::Spill(rewrite)),
                Err(error) if inadmissible(&error) => None,
                Err(error) => return Err(RuntimeSpillAllocationError::Rewrite(error)),
            }
        } else {
            None
        };
        let Some(rewrite) = step else {
            return Err(RuntimeSpillAllocationError::Legality(
                selected_instruction_analyses::AllocationLegalityError::NoCandidateViews {
                    function: func_idx,
                    register: current_site.register,
                    block: current_site.block,
                    point: current_site.point,
                },
            ));
        };
        recorded.push(rewrite.transformation());
        current = rewrite;
    }
}

pub(crate) struct SingleFunctionRecovered {
    pub(super) func_idx: usize,
    pub(crate) function: std::sync::Arc<selected_instructions::SelectedFunction>,
    pub(super) liveness: std::sync::Arc<selected_instructions::FunctionLiveness>,
    pub(super) materialized: bool,
    pub(crate) ranges: std::sync::Arc<selected_instructions::FunctionLiveRanges>,
    pub(super) legality: std::sync::Arc<register_homes::FunctionAllocationLegality>,
    pub(crate) homes: crate::allocation::FunctionRegisterHomes,
    pub(super) recorded: Vec<PostAllocationSelectedTransformation>,
}

#[derive(Clone)]
pub(crate) struct SingleFunctionRecoveryInput<'a> {
    pub(crate) function_index: usize,
    pub(crate) initial_program: selected_instructions::SelectedProgram,
    pub(crate) initial_facts: UnsealedRecoveryFacts,
    pub(crate) initial_failure: crate::allocation::RegisterHomeError,
    pub(crate) pending_pressure: Vec<crate::allocation::RegisterHomeError>,
    pub(crate) environment: &'a register_environment::ValidatedTargetRegisterEnvironment,
    pub(crate) availability: &'a ValidatedAllocatorAvailability,
    pub(crate) budget: OptimizationWorkBudget,
}

#[derive(Clone, Copy)]
struct RecoveryPassOptions<'a> {
    scope: RewriteScope,
    callees: Callees<'a>,
    allow_shared: bool, // False on the final fallback retry so every spilled value gets a private slot.
    priorities: &'a [VirtualRegisterId], // Non-empty only during frontier-search trials, which also activates `trial_limit`.
    search: selected_instruction_analyses::RecoverySearch,
}

#[cfg(test)]
pub(crate) fn recover_single_function(
    input: SingleFunctionRecoveryInput<'_>,
) -> Result<SingleFunctionRecovered, RuntimeSpillAllocationError> {
    recover_single_function_with_search(input, Default::default())
}

#[cfg(test)]
pub(crate) fn recover_single_function_with_search(
    input: SingleFunctionRecoveryInput<'_>,
    search: selected_instruction_analyses::RecoverySearch,
) -> Result<SingleFunctionRecovered, RuntimeSpillAllocationError> {
    let mut scratch = SingleFunctionRecoveryScratch::default();
    recover_with_callees(input, None, search, &mut scratch)
}

type Callees<'batch> = Option<(
    &'batch crate::allocation::home_assignment::compute::ipra::IpraContext,
    &'batch crate::allocation::home_assignment::compute::ipra::IpraClobberTable,
)>;

/// Reusable high-water scratch buffers hoisted across consecutive failing
/// functions and retry passes so `recover_single_function_pass` avoids
/// reallocating placement, reanalysis, index, and rewrite buffers per call.
#[derive(Default)]
pub(super) struct SingleFunctionRecoveryScratch {
    home_reuse: FunctionHomeReuse,
    batch_index_scratch: super::candidates::BatchFunctionIndexScratch,
    reanalysis_scratch: selected_instruction_analyses::ReanalysisScratch,
    cold_split_state:
        crate::allocation::runtime_spill_and_split::cold_call_split::ColdCallSplitState,
    slot_reuse_scratch: crate::allocation::rewrites::runtime_spill::slot::BatchSlotReuseScratch,
    constants: crate::allocation::rewrites::runtime_rematerialization::constants::ConstantBatch,
    pending_remats:
        crate::allocation::rewrites::runtime_rematerialization::rewrite::PendingRematBatch,
}

impl SingleFunctionRecoveryScratch {
    fn reset_for_pass(&mut self, ipra: bool, post_coloring_coalescing: bool) {
        self.home_reuse
            .reset_for_single_function(ipra, post_coloring_coalescing);
        self.cold_split_state.clear_for_next_function();
        self.slot_reuse_scratch.clear_for_next_function();
        self.constants.clear_for_next_function();
        self.pending_remats.clear_for_next_function();
    }
}

pub(super) fn recover_with_callees(
    input: SingleFunctionRecoveryInput<'_>,
    callees: Callees<'_>,
    search: selected_instruction_analyses::RecoverySearch,
    scratch: &mut SingleFunctionRecoveryScratch,
) -> Result<SingleFunctionRecovered, RuntimeSpillAllocationError> {
    // A shortage chooses which recovery to try next. It must never be
    // grounds for refusing a program. If no alternative works, run the
    // original search from the same input with pruning disabled.
    let mut skipped = false;
    let result = try_scopes(&input, callees, search, Some(&mut skipped), scratch);
    if result.is_err() && skipped {
        return try_scopes(&input, callees, search, None, scratch);
    }
    result
}

fn try_scopes(
    input: &SingleFunctionRecoveryInput<'_>,
    callees: Callees<'_>,
    search: selected_instruction_analyses::RecoverySearch,
    mut skipped: Option<&mut bool>,
    scratch: &mut SingleFunctionRecoveryScratch,
) -> Result<SingleFunctionRecovered, RuntimeSpillAllocationError> {
    let pending_pressure = &input.pending_pressure;
    let mut try_pass =
        |scope, allow_shared, priorities: &[VirtualRegisterId], skipped: Option<&mut bool>| {
            let mut spilled = false;
            let result = recover_single_function_pass(
                input.clone(),
                RecoveryPassOptions {
                    scope,
                    callees,
                    allow_shared,
                    priorities,
                    search,
                },
                &mut spilled,
                skipped,
                scratch,
            );
            (result, spilled)
        };
    let mut try_recovery = |scope, allow_shared, mut skipped: Option<&mut bool>| {
        // Large backlogs often need the interfering-domain retry. Each
        // scope must score its own ordinary run before considering a plan.
        if (matches!(scope, RewriteScope::FailedDomain)
            || pending_pressure.len() >= frontier::MAX_STEPS)
            && let Some(mode) = frontier::Mode::selected(search)
        {
            return frontier::compare(
                mode,
                scope,
                allow_shared,
                &input.initial_program,
                &input.initial_facts,
                &input.initial_failure,
                pending_pressure,
                input.environment,
                callees,
                |priorities| try_pass(scope, allow_shared, priorities, skipped.as_deref_mut()),
            );
        }
        try_pass(scope, allow_shared, &[], skipped)
    };
    // Rewriting neighbors of several failed homes can leave every original
    // failure in place. Try splitting or rematerializing their members first.
    // If that attempt fails, the full search starts from the original facts.
    #[cfg(feature = "allocation-research")]
    let try_local = !(super::trace::enabled() && std::env::var_os("OMEGA_RECOVERY_WIDE").is_some());
    #[cfg(not(feature = "allocation-research"))]
    let try_local = true;
    let mut local_shared_stalled = false;
    if !pending_pressure.is_empty() && try_local {
        let already_skipped = skipped.as_deref().copied().unwrap_or(false);
        if let (Ok(recovered), _) =
            try_recovery(RewriteScope::FailedDomain, true, skipped.as_deref_mut())
        {
            return Ok(recovered);
        }
        // When the local shared-slot search aborts due to an exhausted clique
        // or stalled spill loop, jump straight to private-slot recovery; if
        // that fails, `recover_with_callees` retries all scopes unpruned.
        local_shared_stalled = !already_skipped && skipped.as_deref().copied().unwrap_or(false);
    }
    if local_shared_stalled {
        return try_recovery(
            RewriteScope::InterferingDomains,
            false,
            skipped.as_deref_mut(),
        )
        .0;
    }
    match try_recovery(
        RewriteScope::InterferingDomains,
        true,
        skipped.as_deref_mut(),
    ) {
        (Ok(recovered), _) => Ok(recovered),
        (
            Err(RuntimeSpillAllocationError::Homes(
                crate::allocation::RegisterHomeError::NoCompatibleHome { .. },
            )),
            true,
        ) => try_recovery(RewriteScope::InterferingDomains, false, skipped).0,
        (Err(error), _) => Err(error),
    }
}

fn take_owned_selected_plan(
    step: RuntimeSpillStepRewrite,
) -> (
    SelectedInstructionPlan,
    optimization_core::OptimizationUnitIdentity,
    semantic_vocabulary::WorkScheduleIdentity,
) {
    match step {
        RuntimeSpillStepRewrite::Merged(program) => (
            std::sync::Arc::unwrap_or_clone(program.plan),
            program.optimization_unit,
            program.work_schedule,
        ),
        other @ RuntimeSpillStepRewrite::FixedOccurrences(_)
        | other @ RuntimeSpillStepRewrite::Split(_)
        | other @ RuntimeSpillStepRewrite::Spill(_)
        | other @ RuntimeSpillStepRewrite::Rematerialization(_) => {
            let selected = other.selected();
            (
                selected.selected_plan().clone(),
                selected.optimization_unit_identity(),
                selected.work_schedule_identity(),
            )
        }
    }
}

fn flush_pending_cold_splits(
    current: RuntimeSpillStepRewrite,
    pending_cold_splits_function: &mut Option<usize>,
    pending_cold_splits: &mut Vec<
        crate::allocation::runtime_spill_and_split::cold_call_split::PlannedColdCallSplit<'_>,
    >,
) -> RuntimeSpillStepRewrite {
    let Some(function) = pending_cold_splits_function.take() else {
        return current;
    };
    if pending_cold_splits.is_empty() {
        return current;
    }
    let batch = std::mem::take(pending_cold_splits);
    let (plan, optimization_unit, work_schedule) = take_owned_selected_plan(current);
    let transformed =
        crate::allocation::runtime_spill_and_split::cold_call_split::apply_cold_call_splits_batch(
            plan, function, batch,
        )
        .expect("planned cold-call split batch applies cleanly");
    RuntimeSpillStepRewrite::Merged(selected_instructions::SelectedProgram {
        plan: std::sync::Arc::new(transformed),
        optimization_unit,
        work_schedule,
    })
}

fn flush_pending_remats(
    current: RuntimeSpillStepRewrite,
    pending_remats: &mut crate::allocation::rewrites::runtime_rematerialization::rewrite::PendingRematBatch,
) -> Result<RuntimeSpillStepRewrite, RuntimeSpillAllocationError> {
    if pending_remats.is_empty() {
        return Ok(current);
    }
    let (plan, optimization_unit, work_schedule) = take_owned_selected_plan(current);
    let transformed = pending_remats
        .flush_into_plan(plan)
        .map_err(RuntimeSpillAllocationError::Rematerialization)?;
    Ok(RuntimeSpillStepRewrite::Merged(
        selected_instructions::SelectedProgram {
            plan: std::sync::Arc::new(transformed),
            optimization_unit,
            work_schedule,
        },
    ))
}

fn flush_pending_spills(
    current: RuntimeSpillStepRewrite,
    pending_spills_function: &mut Option<usize>,
    pending_spills: &mut Vec<(
        VirtualRegisterId,
        crate::allocation::rewrites::runtime_spill::RuntimeSpillDerivation<'_>,
    )>,
    claimed_shared_slots: &mut Vec<selected_instructions::LocalStorageSlotId>,
) -> Result<RuntimeSpillStepRewrite, RuntimeSpillAllocationError> {
    claimed_shared_slots.clear();
    let Some(function) = pending_spills_function.take() else {
        return Ok(current);
    };
    if pending_spills.is_empty() {
        return Ok(current);
    }
    let batch = std::mem::take(pending_spills);
    let (plan, optimization_unit, work_schedule) = take_owned_selected_plan(current);
    let transformed =
        crate::allocation::rewrites::runtime_spill::rewrite::apply_runtime_spills_batch(
            plan, function, batch,
        )
        .map_err(RuntimeSpillAllocationError::Rewrite)?;
    Ok(RuntimeSpillStepRewrite::Merged(
        selected_instructions::SelectedProgram {
            plan: std::sync::Arc::new(transformed),
            optimization_unit,
            work_schedule,
        },
    ))
}

fn record_claimed_shared_slots(
    admitted: &crate::allocation::rewrites::runtime_spill::RuntimeSpillDerivation<'_>,
    claimed: &mut Vec<selected_instructions::LocalStorageSlotId>,
) {
    let private = admitted.assignment.private;
    let mut push = |slot: selected_instructions::LocalStorageSlotId| {
        if slot != private && !claimed.contains(&slot) {
            claimed.push(slot);
        }
    };
    for &slot in &admitted.assignment.stores {
        push(slot);
    }
    admitted.assignment.for_each_load_slot(push);
}

/// Account for `victim` and pick the failure to relieve next. `None` ends the
/// round: every remaining failure needs fresh live ranges to judge.
fn advance_round(
    domain: Option<&FailedDomain<'_>>,
    victim: VirtualRegisterId,
    transformation: PostAllocationSelectedTransformation,
    pending_pressure: &mut Vec<crate::allocation::RegisterHomeError>,
    round: &mut shortage::RoundShortage,
    index: Option<&BatchFunctionIndex>,
    ranges: &FunctionLiveRanges,
    function: usize,
) -> Option<crate::allocation::RegisterHomeError> {
    if let Some(domain) = domain {
        domain.retain_unrelieved(victim, pending_pressure);
    } else {
        pending_pressure.clear();
    }
    let Some(index) = index else {
        return pending_pressure.pop();
    };
    round.retire(ranges, index, victim, transformation);
    pending_pressure
        .pop()
        .or_else(|| round.next(ranges, index, function))
}

fn recover_single_function_pass(
    input: SingleFunctionRecoveryInput<'_>,
    options: RecoveryPassOptions<'_>,
    performed_spill: &mut bool,
    mut skipped: Option<&mut bool>,
    scratch: &mut SingleFunctionRecoveryScratch,
) -> Result<SingleFunctionRecovered, RuntimeSpillAllocationError> {
    let SingleFunctionRecoveryInput {
        function_index: func_idx,
        initial_program,
        initial_facts,
        initial_failure,
        mut pending_pressure,
        environment,
        availability,
        budget,
    } = input;
    let RecoveryPassOptions {
        scope,
        callees,
        allow_shared,
        priorities,
        search,
    } = options;
    #[cfg(feature = "allocation-research")]
    super::trace::event(format_args!(
        "pass function={func_idx} local={} shared={allow_shared}",
        matches!(scope, RewriteScope::FailedDomain)
    ));
    scratch.reset_for_pass(search.ipra, search.post_coloring_coalescing);
    let home_reuse = &mut scratch.home_reuse;
    let mut recorded = Vec::new();
    // Allow a trial to resolve the initial backlog, but bound additional
    // rewrites. The ordinary pass remains the fallback.
    let trial_limit = frontier::MAX_STEPS + pending_pressure.len().min(512);
    let mut progress = frontier::SharedSpillProgress::default();
    let mut failure = initial_failure;
    let mut current = RuntimeSpillStepRewrite::Merged(initial_program);
    let mut analysis_source = current.clone();
    let mut current_facts = initial_facts;
    let mut batch_indices_buf: Vec<Option<BatchFunctionIndex>> = Vec::new();
    let batch_indices = &mut batch_indices_buf;
    let batch_index_scratch = &mut scratch.batch_index_scratch;
    let reanalysis_scratch = &mut scratch.reanalysis_scratch;
    let mut rosters_buf: Vec<Option<FunctionRoster>> = Vec::new();
    let rosters = &mut rosters_buf;
    // Spill, split, and rematerialization rewrites only change instructions
    // inside existing blocks, never blocks or CFG edges, so block dominance
    // and loop block depths stay invariant across every iteration of this
    // function's recovery loop.
    let mut dominance = None;
    let mut cached_topology: Option<std::sync::Arc<candidates::LoopTopology>> = None;
    let cold_split_state = &mut scratch.cold_split_state;
    let slot_reuse_scratch = &mut scratch.slot_reuse_scratch;
    let mut round_had_single_failure = pending_pressure.is_empty();
    let mut round = shortage::RoundShortage::default();
    let constants = &mut scratch.constants;
    let pending_remats = &mut scratch.pending_remats;
    let mut focus_buf: Vec<VirtualRegisterId> = Vec::new();
    let focus = &mut focus_buf;
    let mut batch_spills = 0usize;
    let mut direct_batch = true;
    let mut pending_spills: Vec<(
        VirtualRegisterId,
        crate::allocation::rewrites::runtime_spill::RuntimeSpillDerivation<'_>,
    )> = Vec::new();
    let mut pending_spills_function: Option<usize> = None;
    let mut claimed_shared_slots_buf: Vec<selected_instructions::LocalStorageSlotId> = Vec::new();
    let claimed_shared_slots = &mut claimed_shared_slots_buf;
    let mut pending_cold_splits: Vec<
        crate::allocation::runtime_spill_and_split::cold_call_split::PlannedColdCallSplit<'_>,
    > = Vec::new();
    let mut pending_cold_splits_function: Option<usize> = None;
    let finish = |rewrite: RuntimeSpillStepRewrite,
                  unsealed: UnsealedRecoveryFacts,
                  home_reuse: &mut FunctionHomeReuse,
                  recorded: Vec<PostAllocationSelectedTransformation>|
     -> Result<SingleFunctionRecovered, RuntimeSpillAllocationError> {
        let function = rewrite
            .transformed()
            .functions
            .shared_at(0)
            .expect("single-function recovery plan holds one function");
        let (liveness, materialized, ranges, legality) = unsealed.into_single_function();
        let homes = match home_reuse.take_cached(0) {
            Some(homes) => homes,
            None => crate::allocation::assignment::home_assignment::compute::place_function(
                crate::allocation::assignment::home_assignment::compute::PlacementInputs {
                    function: 0,
                    legality: &legality,
                    ranges: &ranges,
                    selected: Some(function.as_ref()),
                    physical: environment.physical(),
                    avoid_mask: RegisterMask::EMPTY,
                    avoid_views: &[],
                },
                None,
                home_reuse.scratch_mut(),
            )
            .map_err(|error| {
                RuntimeSpillAllocationError::Homes(remap_home_error_function(error, func_idx))
            })?,
        };
        Ok(SingleFunctionRecovered {
            func_idx,
            function,
            liveness,
            materialized,
            ranges,
            legality,
            homes,
            recorded,
        })
    };
    let mut refresh = false;
    loop {
        if std::mem::take(&mut refresh) {
            for index in batch_indices.drain(..).flatten() {
                batch_index_scratch.recycle(index);
            }
            let unsealed = reanalyze_unsealed_with_scratch(
                environment,
                availability,
                &analysis_source.selected(),
                &current_facts,
                &current.selected(),
                reanalysis_scratch,
            )?;
            match home_reuse.probe_all(
                environment.identity(),
                current.selected().selected_plan(),
                unsealed.legality_functions(),
                unsealed.range_functions(),
                environment.physical(),
                callees,
            ) {
                Ok(()) => return finish(current, unsealed, home_reuse, recorded),
                Err(error) if error.admits_runtime_recovery() => {
                    failure = error;
                    current_facts = unsealed;
                    analysis_source = current.clone();
                    // Reverse so `pop()` drains remaining failures in original order,
                    // and drop the first element already captured in `failure`.
                    pending_pressure = home_reuse.take_pressure();
                    pending_pressure.reverse();
                    pending_pressure.pop();
                    round_had_single_failure = pending_pressure.is_empty();
                    batch_spills = 0;
                    direct_batch = true;
                }
                Err(error) => {
                    return Err(RuntimeSpillAllocationError::Homes(
                        remap_home_error_function(error, func_idx),
                    ));
                }
            }
        }
        if !priorities.is_empty() && recorded.len() >= trial_limit {
            return Err(RuntimeSpillAllocationError::Homes(failure));
        }
        let selected = current.selected();
        let fresh_round = batch_indices.is_empty();
        let failure_function = match &failure {
            crate::allocation::RegisterHomeError::NoCompatibleHome { function, .. }
            | crate::allocation::RegisterHomeError::NoCommonCandidate { function, .. }
            | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions {
                function, ..
            } => Some(*function),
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
        };
        if let Some(failed_index) = failure_function
            && batch_indices.get(failed_index).is_none_or(Option::is_none)
            && let Some(func_ranges) = current_facts.range_functions().get(failed_index)
        {
            let func_body = selected.plan().functions.get(failed_index);
            let topology = cached_topology.get_or_insert_with(|| {
                std::sync::Arc::new(candidates::compute_loop_topology(func_ranges, func_body))
            });
            focus.clear();
            let push_failure = |home_error: &crate::allocation::RegisterHomeError,
                                out: &mut Vec<VirtualRegisterId>| {
                match home_error {
                    crate::allocation::RegisterHomeError::NoCompatibleHome {
                        function,
                        register,
                    }
                    | crate::allocation::RegisterHomeError::NoCommonCandidate {
                        function,
                        register,
                    }
                    | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions {
                        function,
                        register,
                        ..
                    } if *function == failed_index => out.push(VirtualRegisterId(*register)),
                    crate::allocation::RegisterHomeError::RootMismatch
                    | crate::allocation::RegisterHomeError::FunctionMismatch { .. }
                    | crate::allocation::RegisterHomeError::VirtualRegisterMismatch { .. }
                    | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions { .. }
                    | crate::allocation::RegisterHomeError::NoLivePoints { .. }
                    | crate::allocation::RegisterHomeError::IntervalOverflow { .. }
                    | crate::allocation::RegisterHomeError::NoCommonCandidate { .. }
                    | crate::allocation::RegisterHomeError::UnknownOrIncompatibleView { .. }
                    | crate::allocation::RegisterHomeError::NoCompatibleHome { .. }
                    | crate::allocation::RegisterHomeError::UnsupportedTiedTopology { .. }
                    | crate::allocation::RegisterHomeError::UnsupportedEdgeTransfer { .. }
                    | crate::allocation::RegisterHomeError::TiedRegistersInterfere { .. }
                    | crate::allocation::RegisterHomeError::NoCommonTiedComponent { .. } => {}
                }
            };
            push_failure(&failure, focus);
            for pending_error in &pending_pressure {
                push_failure(pending_error, focus);
            }
            if failed_index >= batch_indices.len() {
                batch_indices.resize_with(failed_index + 1, || None);
            }
            batch_indices[failed_index] = Some(BatchFunctionIndex::build_reusing(
                func_ranges,
                func_body,
                current_facts
                    .legality_functions()
                    .get(failed_index)
                    .map(|legality| legality.as_ref()),
                Some(environment.physical()),
                Some(topology),
                Some(focus),
                batch_index_scratch,
            ));
        }
        let domain = FailedDomain::of(&failure, current_facts.range_functions(), batch_indices);
        let Some(pressured) = domain.as_ref().map(FailedDomain::function).or({
            if let crate::allocation::RegisterHomeError::NoCommonCandidate { function, .. } =
                &failure
            {
                Some(*function)
            } else {
                None
            }
        }) else {
            break;
        };
        let old_vreg_len = selected
            .plan()
            .functions
            .get(pressured)
            .map_or(0, |body| body.virtual_registers.len());
        if pressured >= rosters.len() {
            rosters.resize_with(pressured + 1, || None);
        }
        let roster: &mut FunctionRoster = rosters[pressured].get_or_insert_with(|| {
            let can_prefilter = selected.plan().target == environment.target()
                && environment
                    .constraint(environment.selected_keys_ref().copy_i64)
                    .is_some();
            FunctionRoster::with_function(
                pressured,
                candidates(selected.plan(), pressured),
                can_prefilter
                    .then(|| selected.plan().functions.get(pressured))
                    .flatten(),
                environment.target().architecture,
            )
        });
        let round_index = batch_indices.get(pressured).and_then(Option::as_ref);
        let round_ranges: &FunctionLiveRanges = &current_facts.range_functions()[pressured];
        if fresh_round {
            round.begin(&failure, &pending_pressure);
        }
        // One victim cannot settle this failure, so the round stays open.
        let needs_more_victims = pending_pressure.is_empty()
            && round_index
                .zip(frontier::failed(&failure))
                .is_some_and(|(index, failed)| round.excess(round_ranges, index, failed) > 1);
        let needs_more_rematerializations =
            needs_more_victims || (pending_pressure.is_empty() && round.repeats_lone_failure());
        // Only compare fresh probes. Queued spills retire victims before
        // their rewrites change the interference graph.
        if fresh_round
            && allow_shared
            && *performed_spill
            && callees.is_none()
            && priorities.is_empty()
            && let Some(skipped) = skipped.as_deref_mut()
            && matches!(
                failure,
                crate::allocation::RegisterHomeError::NoCompatibleHome { .. }
            )
            && progress.should_retry(&failure, &pending_pressure, &recorded, || {
                batch_indices[pressured].as_ref().is_some_and(|index| {
                    frontier::exhausted_pressure(
                        &failure,
                        &pending_pressure,
                        roster,
                        index,
                        &current_facts.range_functions()[pressured],
                        &current_facts.legality_functions()[pressured],
                    )
                })
            })
        {
            *skipped = true;
            break;
        }
        if !priorities.is_empty() && roster.priorities.is_empty() {
            roster.priorities.extend_from_slice(priorities);
        }
        #[cfg(feature = "allocation-research")]
        super::trace::event(format_args!(
            "focus function={func_idx} virtuals={old_vreg_len} shared={allow_shared} recorded={} failure={failure:?} pending={} queued={} members={:?}",
            recorded.len(),
            pending_pressure.len(),
            pending_spills.len(),
            domain.as_ref().map(|domain| &domain.members)
        ));
        let regional = if allow_shared
            && recorded.is_empty()
            && pending_spills.is_empty()
            && pending_cold_splits.is_empty()
            && pending_remats.is_empty()
            && let Some(ranges) = current_facts.range_functions().get(pressured)
        {
            let tree = step_dominance(&mut dominance, &selected, pressured)?;
            crate::allocation::runtime_spill_and_split::cold_call_split::regions::split(
                &selected,
                pressured,
                ranges,
                roster.active_registers(),
                environment,
                tree,
            )
        } else {
            None
        };
        let batch = if regional.is_none()
            && recorded.is_empty()
            && pending_pressure.len() >= BATCH_THRESHOLD
            && matches!(scope, RewriteScope::FailedDomain)
        {
            let candidates = std::iter::once(&failure)
                .chain(&pending_pressure)
                .filter_map(|failure| match failure {
                    crate::allocation::RegisterHomeError::NoCompatibleHome {
                        function,
                        register,
                    } if *function == pressured => Some(VirtualRegisterId(*register)),
                    crate::allocation::RegisterHomeError::RootMismatch
                    | crate::allocation::RegisterHomeError::FunctionMismatch { .. }
                    | crate::allocation::RegisterHomeError::VirtualRegisterMismatch { .. }
                    | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions { .. }
                    | crate::allocation::RegisterHomeError::NoLivePoints { .. }
                    | crate::allocation::RegisterHomeError::IntervalOverflow { .. }
                    | crate::allocation::RegisterHomeError::NoCommonCandidate { .. }
                    | crate::allocation::RegisterHomeError::UnknownOrIncompatibleView { .. }
                    | crate::allocation::RegisterHomeError::NoCompatibleHome { .. }
                    | crate::allocation::RegisterHomeError::UnsupportedTiedTopology { .. }
                    | crate::allocation::RegisterHomeError::UnsupportedEdgeTransfer { .. }
                    | crate::allocation::RegisterHomeError::TiedRegistersInterfere { .. }
                    | crate::allocation::RegisterHomeError::NoCommonTiedComponent { .. } => None,
                });
            // Reserve up to 8 cold interfering local addresses as scratch
            // headroom so rematerialized address reloads and arithmetic
            // temporaries color in one pass without follow-up spill rounds.
            let headroom = domain
                .as_ref()
                .map(|failed_domain| {
                    select_cold_headroom_candidates(failed_domain, roster, usize::MAX)
                })
                .unwrap_or_default();
            let step_dom = step_dominance(&mut dominance, &selected, pressured)?;
            crate::allocation::rewrites::runtime_rematerialization::rewrite::rematerialize_local_batch_with_headroom(
                &selected,
                pressured,
                candidates,
                headroom.into_iter().map(|(_, reg)| reg),
                8,
                environment,
                budget,
                step_dom,
            )
        } else {
            None
        };
        // Pending constants do not affect the frozen pressure graph or
        // candidate ranks. Flush before any other rewrite can inspect uses.
        let mut completed_constants = None;
        if regional.is_none()
            && batch.is_none()
            && pending_spills.is_empty()
            && pending_cold_splits.is_empty()
            && pending_remats.is_empty()
            && (!pending_pressure.is_empty()
                || needs_more_rematerializations
                || !constants.is_empty())
            && let Some(pressure) = domain.as_ref()
            && !pressure.intrinsic
            && !selection::may_split(pressure, scope, roster)
            && let Some(&(_, (function, register))) = selection::ranked_rematerializations(
                domain.as_ref(),
                scope,
                roster,
                &selected,
                environment,
            )
            .first()
            && constants
                .try_push(
                    &selected,
                    function,
                    register,
                    environment,
                    budget,
                    step_dominance(&mut dominance, &selected, function)?,
                )
                .is_some()
        {
            if let Some(next) = advance_round(
                Some(pressure),
                register,
                PostAllocationSelectedTransformation::RuntimeRematerialization,
                &mut pending_pressure,
                &mut round,
                round_index,
                round_ranges,
                pressured,
            ) {
                roster.remove_register(register);
                recorded.push(PostAllocationSelectedTransformation::RuntimeRematerialization);
                failure = next;
                continue;
            }
            completed_constants =
                Some(((function, register), constants.finish(&selected, function)));
        } else if !constants.is_empty() {
            current =
                RuntimeSpillStepRewrite::Rematerialization(constants.finish(&selected, pressured));
            refresh = round.is_held_open();
            continue;
        }
        let split = if completed_constants.is_none() && regional.is_none() && batch.is_none() {
            admissible_split(
                domain.as_ref(),
                scope,
                roster,
                &selected,
                environment,
                budget,
                &mut dominance,
            )?
        } else {
            None
        };
        let before_use = if regional.is_none() && batch.is_none() && split.is_none() {
            if let crate::allocation::RegisterHomeError::NoCommonCandidate { function, register } =
                &failure
            {
                match ValidatedRuntimeSplit::before_fixed_use(
                    &selected,
                    *function,
                    VirtualRegisterId(*register),
                    environment,
                    budget,
                ) {
                    Ok(split) => Some(split),
                    Err(error) if error.is_inadmissible() => None,
                    Err(error) => return Err(RuntimeSpillAllocationError::Split(error)),
                }
            } else {
                None
            }
        } else {
            None
        };
        let remat = if let Some(completed) = completed_constants {
            Some(selection::RematChoice::Applied(completed.0, completed.1))
        } else if regional.is_none() && batch.is_none() && split.is_none() && before_use.is_none() {
            let allow_queue = pending_spills.is_empty()
                && pending_cold_splits.is_empty()
                && (!pending_pressure.is_empty()
                    || needs_more_rematerializations
                    || !pending_remats.is_empty());
            selection::admissible_rematerialization_batched(
                domain.as_ref(),
                scope,
                roster,
                &selected,
                environment,
                budget,
                &mut dominance,
                pending_remats,
                allow_queue,
            )?
        } else {
            None
        };
        if let Some(selection::RematChoice::Queued(candidate)) = remat {
            roster.remove_register(candidate.1);
            recorded.push(PostAllocationSelectedTransformation::RuntimeRematerialization);
            if let Some(next_failure) = advance_round(
                domain.as_ref(),
                candidate.1,
                PostAllocationSelectedTransformation::RuntimeRematerialization,
                &mut pending_pressure,
                &mut round,
                round_index,
                round_ranges,
                pressured,
            ) {
                failure = next_failure;
                continue;
            }
            drop(domain);
            current = flush_pending_remats(current, pending_remats)?;
            refresh = true;
            continue;
        }
        if remat.is_none() && round.is_held_open() && !pending_remats.is_empty() {
            drop(domain);
            current = flush_pending_remats(current, pending_remats)?;
            refresh = true;
            continue;
        }
        let remat = match remat {
            Some(selection::RematChoice::Applied(candidate, remat)) => Some((candidate, remat)),
            Some(selection::RematChoice::Queued(_)) => unreachable!("handled above"),
            None => None,
        };
        let planned_cold_split = if regional.is_none()
            && search.cold_call_split
            && allow_shared
            && batch.is_none()
            && split.is_none()
            && before_use.is_none()
            && remat.is_none()
            && let Some(dom) = domain.as_ref()
            && let Some(func_ranges) = current_facts.range_functions().get(pressured)
            && let Some(batch_index) = batch_indices.get(pressured).and_then(Option::as_ref)
        {
            let cold_candidates = || {
                // The score and register ID give a total order. Equal IDs become
                // adjacent, so forming the union needs no growing linear search.
                let mut candidates =
                    Vec::with_capacity(dom.members.len() + dom.direct_pressure.len());
                candidates.extend_from_slice(&dom.members);
                candidates.extend(dom.direct_pressure.iter().map(|&(register, _)| register));
                candidates.sort_unstable_by_key(|&register| {
                    (
                        std::cmp::Reverse(batch_index.loop_uses_of(func_ranges, register)),
                        register,
                    )
                });
                candidates.dedup();
                candidates
            };
            let step_dom = step_dominance(&mut dominance, &selected, pressured)?;
            cold_split_state.plan_split(
                &selected,
                &crate::allocation::runtime_spill_and_split::cold_call_split::ColdCallSplitInputs {
                    function_index: pressured,
                    ranges: func_ranges,
                    same_home: &batch_index.components,
                    environment,
                    dominance: step_dom,
                },
                cold_candidates,
            )
        } else {
            None
        };
        #[cfg(feature = "allocation-research")]
        super::trace::event(format_args!(
            "alternatives batch={:?} split={:?} before_use={} remat={:?} cold={:?}",
            batch.as_ref().map(|(_, victims)| victims),
            split.as_ref().map(|(candidate, _)| candidate.1),
            before_use.is_some(),
            remat.as_ref().map(|(candidate, _)| candidate.1),
            regional.as_ref().map(|(reg, _)| reg).or(planned_cold_split
                .as_ref()
                .map(|planned| &planned.candidate))
        ));
        if (batch.is_some()
            || split.is_some()
            || before_use.is_some()
            || remat.is_some()
            || regional.is_some()
            || planned_cold_split.is_some())
            && !pending_remats.is_empty()
        {
            drop(domain);
            current = flush_pending_remats(current, pending_remats)?;
            continue;
        }
        if (batch.is_some()
            || split.is_some()
            || before_use.is_some()
            || remat.is_some()
            || regional.is_some()
            || planned_cold_split.is_some())
            && !pending_spills.is_empty()
        {
            drop(domain);
            current = flush_pending_spills(
                current,
                &mut pending_spills_function,
                &mut pending_spills,
                claimed_shared_slots,
            )?;
            continue;
        }
        if (batch.is_some()
            || split.is_some()
            || before_use.is_some()
            || remat.is_some()
            || regional.is_some()
            || (planned_cold_split.is_none() && !pending_cold_splits.is_empty()))
            && !pending_cold_splits.is_empty()
        {
            drop(domain);
            current = flush_pending_cold_splits(
                current,
                &mut pending_cold_splits_function,
                &mut pending_cold_splits,
            );
            continue;
        }
        let mut failed_crossing = None;
        let rewritten_candidate;
        let (rewrite, step_transformation) = if let Some((batch, victims)) = batch {
            rewritten_candidate = (pressured, victims[0]);
            for victim in victims {
                roster.remove_register(victim);
            }
            pending_pressure.clear();
            round.end();
            (
                RuntimeSpillStepRewrite::Rematerialization(batch),
                PostAllocationSelectedTransformation::RuntimeRematerialization,
            )
        } else if let Some(split) = before_use {
            rewritten_candidate = if let crate::allocation::RegisterHomeError::NoCommonCandidate {
                function,
                register,
            } = failure
            {
                (function, VirtualRegisterId(register))
            } else {
                unreachable!("before-use split belongs to an intrinsic failure")
            };
            (
                RuntimeSpillStepRewrite::Split(split),
                PostAllocationSelectedTransformation::RuntimeSplit,
            )
        } else if let Some((candidate, split)) = split {
            rewritten_candidate = candidate;
            roster.remove_register(candidate.1);
            if let Some(body) = split.transformed().functions.get(pressured)
                && let Some(appended) = body.virtual_registers.get(old_vreg_len..)
            {
                roster.extend(
                    Some(body),
                    appended
                        .iter()
                        .filter(|register| is_recovery_candidate(body, register))
                        .map(|register| (pressured, register.id)),
                );
            }
            (
                RuntimeSpillStepRewrite::Split(split),
                PostAllocationSelectedTransformation::RuntimeSplit,
            )
        } else if let Some((candidate, remat)) = remat {
            rewritten_candidate = candidate;
            roster.remove_register(candidate.1);
            (
                RuntimeSpillStepRewrite::Rematerialization(remat),
                PostAllocationSelectedTransformation::RuntimeRematerialization,
            )
        } else if let Some((reg, rewritten)) = regional {
            *performed_spill = true;
            rewritten_candidate = (pressured, reg);
            pending_pressure.clear();
            round.end();
            (
                RuntimeSpillStepRewrite::Merged(rewritten),
                PostAllocationSelectedTransformation::RuntimeSplit,
            )
        } else if let Some(planned) = planned_cold_split {
            let candidate = planned.candidate;
            *performed_spill = true;
            rewritten_candidate = (pressured, candidate);
            // Planning proved that each save and reload clobbers only units
            // that are dead where it lands, so splits can share a rewrite.
            let can_batch_cold = (pending_cold_splits.is_empty()
                || pending_cold_splits_function == Some(pressured))
                && (!pending_pressure.is_empty()
                    || needs_more_victims
                    || !pending_cold_splits.is_empty());
            if can_batch_cold {
                pending_cold_splits_function = Some(pressured);
                pending_cold_splits.push(planned);
                recorded.push(PostAllocationSelectedTransformation::RuntimeSplit);
                if let Some(next_failure) = advance_round(
                    domain.as_ref(),
                    candidate,
                    PostAllocationSelectedTransformation::RuntimeSplit,
                    &mut pending_pressure,
                    &mut round,
                    round_index,
                    round_ranges,
                    pressured,
                ) {
                    failure = next_failure;
                    continue;
                }
                (current, PostAllocationSelectedTransformation::RuntimeSplit)
            } else {
                let current_after_flush = if !pending_cold_splits.is_empty() {
                    flush_pending_cold_splits(
                        current,
                        &mut pending_cold_splits_function,
                        &mut pending_cold_splits,
                    )
                } else {
                    current
                };
                let (plan, optimization_unit, work_schedule) =
                    take_owned_selected_plan(current_after_flush);
                let transformed =
                    crate::allocation::runtime_spill_and_split::cold_call_split::apply_cold_call_splits_batch(
                        plan,
                        pressured,
                        vec![planned],
                    )
                    .expect("planned cold-call split applies cleanly");
                pending_pressure.clear();
                round.end();
                (
                    RuntimeSpillStepRewrite::Merged(selected_instructions::SelectedProgram {
                        plan: std::sync::Arc::new(transformed),
                        optimization_unit,
                        work_schedule,
                    }),
                    PostAllocationSelectedTransformation::RuntimeSplit,
                )
            }
        } else {
            if !pending_remats.is_empty() {
                drop(domain);
                current = flush_pending_remats(current, pending_remats)?;
                continue;
            }
            let Some((function, register, pressure_block)) =
                select_spill(&failure, roster, domain.as_ref())
            else {
                if !pending_remats.is_empty() {
                    drop(domain);
                    current = flush_pending_remats(current, pending_remats)?;
                } else if !pending_spills.is_empty() {
                    drop(domain);
                    current = flush_pending_spills(
                        current,
                        &mut pending_spills_function,
                        &mut pending_spills,
                        claimed_shared_slots,
                    )?;
                } else {
                    drop(domain);
                }
                let selected = current.selected();
                if !std::ptr::eq(
                    selected.selected_plan(),
                    analysis_source.selected().selected_plan(),
                ) && *selected.selected_plan() != *analysis_source.selected().selected_plan()
                {
                    refresh = true;
                    continue;
                }
                break;
            };
            roster.remove_register(register);
            rewritten_candidate = (function, register);
            let dominance = step_dominance(&mut dominance, &selected, function)?;

            let remat_result = if roster.is_remat_inadmissible(register) {
                None
            } else if pending_spills.is_empty()
                && pending_cold_splits.is_empty()
                && (!pending_pressure.is_empty() || needs_more_rematerializations)
            {
                match crate::allocation::rewrites::runtime_rematerialization::admission::admit_with_context(
                    &selected,
                    function,
                    register,
                    environment,
                    budget,
                    dominance,
                    pending_remats.added_uses(),
                    None,
                ) {
                    Ok(admitted) if admitted.can_batch_zero_input() => {
                        pending_remats.push(function, admitted.into_owned_template());
                        recorded.push(
                            PostAllocationSelectedTransformation::RuntimeRematerialization,
                        );
                        if let Some(next_failure) = advance_round(
                            domain.as_ref(),
                            register,
                            PostAllocationSelectedTransformation::RuntimeRematerialization,
                            &mut pending_pressure,
                            &mut round,
                            round_index,
                            round_ranges,
                            pressured,
                        ) {
                            failure = next_failure;
                            continue;
                        }
                        drop(domain);
                        current = flush_pending_remats(current, pending_remats)?;
                        refresh = true;
                        continue;
                    }
                    Ok(_) => {
                        match rematerialize_selected_runtime_value(
                            &selected,
                            function,
                            register,
                            environment,
                            budget,
                            dominance,
                        ) {
                            Ok(rewrite) => Some(rewrite),
                            Err(_) => {
                                roster.mark_remat_inadmissible(register);
                                None
                            }
                        }
                    }
                    Err(_) => {
                        roster.mark_remat_inadmissible(register);
                        None
                    }
                }
            } else {
                match rematerialize_selected_runtime_value(
                    &selected,
                    function,
                    register,
                    environment,
                    budget,
                    dominance,
                ) {
                    Ok(rewrite) => Some(rewrite),
                    Err(_) => {
                        roster.mark_remat_inadmissible(register);
                        None
                    }
                }
            };
            if let Some(rewrite) = remat_result {
                if !pending_remats.is_empty() {
                    drop(domain);
                    current = flush_pending_remats(current, pending_remats)?;
                    continue;
                }
                if !pending_spills.is_empty() {
                    current = flush_pending_spills(
                        current,
                        &mut pending_spills_function,
                        &mut pending_spills,
                        claimed_shared_slots,
                    )?;
                    let flushed_selected = current.selected();
                    match rematerialize_selected_runtime_value(
                        &flushed_selected,
                        function,
                        register,
                        environment,
                        budget,
                        dominance,
                    ) {
                        Ok(flushed_remat) => (
                            RuntimeSpillStepRewrite::Rematerialization(flushed_remat),
                            PostAllocationSelectedTransformation::RuntimeRematerialization,
                        ),
                        Err(_) => {
                            roster.mark_remat_inadmissible(register);
                            continue;
                        }
                    }
                } else {
                    (
                        RuntimeSpillStepRewrite::Rematerialization(rewrite),
                        PostAllocationSelectedTransformation::RuntimeRematerialization,
                    )
                }
            } else {
                let function_ranges = selected
                    .selected_plan()
                    .functions
                    .shared_at(function)
                    .zip(
                        analysis_source
                            .selected()
                            .selected_plan()
                            .functions
                            .shared_at(function),
                    )
                    .filter(|(current_fn, analysis_fn)| {
                        std::sync::Arc::ptr_eq(current_fn, analysis_fn)
                    })
                    .and_then(|_| {
                        current_facts
                            .range_functions()
                            .get(function)
                            .map(AsRef::as_ref)
                    });
                let spill = |span_policy| {
                    crate::allocation::rewrites::runtime_spill::rewrite::spill_at_pressure(
                        &selected,
                        function,
                        register,
                        environment,
                        dominance,
                        crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions {
                            pressure_block,
                            ranges: function_ranges,
                            ..crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
                                span_policy,
                                budget,
                            )
                        },
                    )
                };
                let mut bounded_already = None;
                if allow_shared
                    && pending_pressure.is_empty()
                    && round_had_single_failure
                    && !needs_more_victims
                    && pending_spills.is_empty()
                {
                    match spill(RuntimeSpillSpanPolicy::UnitWriteCrossing) {
                        Ok((crossing, false)) => {
                            bounded_already = Some(crossing);
                        }
                        Ok((crossing, true)) => {
                            let probe = reanalyze_unsealed_with_scratch(
                                environment,
                                availability,
                                &analysis_source.selected(),
                                &current_facts,
                                &SelectedProgramRef::new(&crossing),
                                reanalysis_scratch,
                            )?;
                            match home_reuse.probe_all(
                                environment.identity(),
                                crossing.selected_plan(),
                                probe.legality_functions(),
                                probe.range_functions(),
                                environment.physical(),
                                callees,
                            ) {
                                Ok(()) => {
                                    let rewrite = RuntimeSpillStepRewrite::Spill(crossing);
                                    recorded.push(rewrite.transformation());
                                    return finish(rewrite, probe, home_reuse, recorded);
                                }
                                Err(error) if error.admits_runtime_recovery() => {
                                    failed_crossing = Some(SpillPressureProbe {
                                        rewrite: crossing,
                                        facts: probe,
                                        failure: error,
                                    });
                                }
                                Err(error) => {
                                    return Err(RuntimeSpillAllocationError::Homes(
                                        remap_home_error_function(error, func_idx),
                                    ));
                                }
                            }
                        }
                        Err(_) => {}
                    }
                }
                if let Some(rewrite) = bounded_already {
                    *performed_spill = true;
                    (
                        RuntimeSpillStepRewrite::Spill(rewrite),
                        PostAllocationSelectedTransformation::RuntimeSpill,
                    )
                } else if failed_crossing.is_some() {
                    let spill_result = spill(if allow_shared {
                        RuntimeSpillSpanPolicy::UnitWriteBounded
                    } else {
                        RuntimeSpillSpanPolicy::PerUse
                    })
                    .map(|(rewrite, _)| rewrite);
                    match spill_result {
                        Ok(rewrite) => {
                            *performed_spill = true;
                            (
                                RuntimeSpillStepRewrite::Spill(rewrite),
                                PostAllocationSelectedTransformation::RuntimeSpill,
                            )
                        }
                        Err(error) if inadmissible(&error) => continue,
                        Err(error) => {
                            return Err(RuntimeSpillAllocationError::Rewrite(error));
                        }
                    }
                } else {
                    let span_policy = if allow_shared {
                        RuntimeSpillSpanPolicy::UnitWriteBounded
                    } else {
                        RuntimeSpillSpanPolicy::PerUse
                    };
                    let can_stay_batched =
                        pending_spills.is_empty() || pending_spills_function == Some(function);
                    if !can_stay_batched {
                        current = flush_pending_spills(
                            current,
                            &mut pending_spills_function,
                            &mut pending_spills,
                            claimed_shared_slots,
                        )?;
                    }
                    let selected_for_spill = current.selected();
                    let spill_ranges = selected_for_spill
                        .selected_plan()
                        .functions
                        .shared_at(function)
                        .zip(
                            analysis_source
                                .selected()
                                .selected_plan()
                                .functions
                                .shared_at(function),
                        )
                        .filter(|(current_fn, analysis_fn)| {
                            std::sync::Arc::ptr_eq(current_fn, analysis_fn)
                        })
                        .and_then(|_| {
                            current_facts
                                .range_functions()
                                .get(function)
                                .map(AsRef::as_ref)
                        });
                    let admitted =
                        match crate::allocation::rewrites::runtime_spill::derive_runtime_spill(
                            &selected_for_spill,
                            function,
                            register,
                            environment,
                            dominance,
                            crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions {
                                span_policy,
                                budget,
                                pressure_block,
                                excluded_slots: claimed_shared_slots,
                                ranges: spill_ranges,
                                slot_scratch: Some(slot_reuse_scratch),
                            },
                        ) {
                            Ok(admitted) => admitted,
                            Err(error) if inadmissible(&error) => continue,
                            Err(error) => return Err(RuntimeSpillAllocationError::Rewrite(error)),
                        };
                    #[cfg(feature = "allocation-research")]
                    super::trace::event(format_args!(
                        "plan victim={} private={} elided_stores={:?} elided_instructions={:?}",
                        register.0,
                        admitted.assignment.declares_private,
                        admitted.assignment.elided_stores,
                        admitted.assignment.elided_instructions
                    ));
                    let batchable = selected_for_spill
                        .plan()
                        .functions
                        .get(function)
                        .is_some_and(|body| {
                            crate::allocation::rewrites::runtime_spill::rewrite::is_batchable_runtime_spill(
                                body,
                                &admitted,
                            )
                        });
                    if batchable
                        && (!pending_pressure.is_empty()
                            || needs_more_victims
                            || !pending_spills.is_empty())
                    {
                        record_claimed_shared_slots(&admitted, claimed_shared_slots);
                        pending_spills_function = Some(function);
                        #[cfg(feature = "allocation-research")]
                        super::trace::event(format_args!("enqueue victim={}", register.0));
                        direct_batch &= admitted.direct_frame_load && admitted.direct_frame_store;
                        pending_spills.push((register, admitted));
                        *performed_spill = true;
                        batch_spills += 1;
                        recorded.push(PostAllocationSelectedTransformation::RuntimeSpill);
                        if let Some(next_failure) = advance_round(
                            domain.as_ref(),
                            register,
                            PostAllocationSelectedTransformation::RuntimeSpill,
                            &mut pending_pressure,
                            &mut round,
                            round_index,
                            round_ranges,
                            pressured,
                        ) {
                            failure = next_failure;
                            continue;
                        }
                        (current, PostAllocationSelectedTransformation::RuntimeSpill)
                    } else {
                        let (current_after_flush, admitted) = if !pending_spills.is_empty() {
                            let flushed = flush_pending_spills(
                                current,
                                &mut pending_spills_function,
                                &mut pending_spills,
                                claimed_shared_slots,
                            )?;
                            let flushed_selected = flushed.selected();
                            let re_admitted = match crate::allocation::rewrites::runtime_spill::derive_runtime_spill(
                                &flushed_selected,
                                function,
                                register,
                                environment,
                                dominance,
                                crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions {
                                    pressure_block,
                                    ..crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
                                        span_policy,
                                        budget,
                                    )
                                },
                            ) {
                                Ok(admitted) => admitted,
                                Err(error) if inadmissible(&error) => {
                                    current = flushed;
                                    continue;
                                }
                                Err(error) => {
                                    return Err(RuntimeSpillAllocationError::Rewrite(error));
                                }
                            };
                            (flushed, re_admitted)
                        } else {
                            (current, admitted)
                        };
                        let (plan, optimization_unit, work_schedule) =
                            take_owned_selected_plan(current_after_flush);
                        let transformed =
                            match crate::allocation::rewrites::runtime_spill::rewrite::apply_runtime_spill(
                                plan,
                                function,
                                register,
                                admitted,
                            ) {
                                Ok(transformed) => transformed,
                                Err(error) => {
                                    return Err(RuntimeSpillAllocationError::Rewrite(error));
                                }
                            };
                        *performed_spill = true;
                        (
                            RuntimeSpillStepRewrite::Merged(
                                selected_instructions::SelectedProgram {
                                    plan: std::sync::Arc::new(transformed),
                                    optimization_unit,
                                    work_schedule,
                                },
                            ),
                            PostAllocationSelectedTransformation::RuntimeSpill,
                        )
                    }
                }
            }
        };
        #[cfg(feature = "allocation-research")]
        super::trace::event(format_args!(
            "step victim={} kind={step_transformation:?} queued={}",
            rewritten_candidate.1.0,
            pending_spills.len()
        ));
        if pending_spills.is_empty() && pending_cold_splits.is_empty() {
            if matches!(
                step_transformation,
                PostAllocationSelectedTransformation::RuntimeSpill
            ) {
                batch_spills += 1;
                direct_batch = false;
            }
            recorded.push(step_transformation);
            if let Some(next_failure) = advance_round(
                domain.as_ref(),
                rewritten_candidate.1,
                step_transformation,
                &mut pending_pressure,
                &mut round,
                round_index,
                round_ranges,
                pressured,
            ) {
                current = rewrite;
                failure = next_failure;
                continue;
            }
        }
        // A rematerialization may flush several direct spill batches in one
        // round. None of those transfers needs a scratch address. Only reserve
        // headroom if some spill in this round could need one.
        #[cfg(feature = "allocation-research")]
        let reserve_scratch = std::env::var_os("OMEGA_RESEARCH_RESERVE_DIRECT_SCRATCH").is_some();
        #[cfg(not(feature = "allocation-research"))]
        let reserve_scratch = false;
        let rewrite = if !pending_cold_splits.is_empty() {
            flush_pending_cold_splits(
                rewrite,
                &mut pending_cold_splits_function,
                &mut pending_cold_splits,
            )
        } else {
            rewrite
        };
        let mut rewrite = if !pending_spills.is_empty() {
            flush_pending_spills(
                rewrite,
                &mut pending_spills_function,
                &mut pending_spills,
                claimed_shared_slots,
            )?
        } else {
            rewrite
        };
        if batch_spills >= 8
            && (!direct_batch || reserve_scratch)
            && failed_crossing.is_none()
            && let Some(domain) = &domain
            && domain.direct_pressure_len() >= 12
        {
            if !priorities.is_empty() && recorded.len() >= trial_limit {
                return Err(RuntimeSpillAllocationError::Homes(failure));
            }
            let headroom_target = if batch_spills >= 16 { 3 } else { 2 };
            let headroom = select_cold_headroom_candidates(domain, roster, 16);
            let mut applied = 0usize;
            for (function, register) in headroom {
                if applied >= headroom_target {
                    break;
                }
                roster.remove_register(register);
                let selected = rewrite.selected();
                let step_dom = step_dominance(&mut dominance, &selected, function)?;
                if !roster.is_remat_inadmissible(register) {
                    match rematerialize_selected_runtime_value(
                        &selected,
                        function,
                        register,
                        environment,
                        budget,
                        step_dom,
                    ) {
                        Ok(remat) => {
                            rewrite = RuntimeSpillStepRewrite::Rematerialization(remat);
                            recorded.push(
                                PostAllocationSelectedTransformation::RuntimeRematerialization,
                            );
                            applied += 1;
                            continue;
                        }
                        Err(_) => {
                            roster.mark_remat_inadmissible(register);
                        }
                    }
                }
                let span_policy = if allow_shared {
                    RuntimeSpillSpanPolicy::UnitWriteBounded
                } else {
                    RuntimeSpillSpanPolicy::PerUse
                };
                let admitted =
                    match crate::allocation::rewrites::runtime_spill::derive_runtime_spill(
                        &selected,
                        function,
                        register,
                        environment,
                        step_dom,
                        crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
                            span_policy,
                            budget,
                        ),
                    ) {
                        Ok(admitted) => admitted,
                        Err(error) if inadmissible(&error) => continue,
                        Err(error) => return Err(RuntimeSpillAllocationError::Rewrite(error)),
                    };
                #[cfg(feature = "allocation-research")]
                super::trace::event(format_args!("headroom victim={}", register.0));
                let (plan, optimization_unit, work_schedule) = take_owned_selected_plan(rewrite);
                let transformed =
                    match crate::allocation::rewrites::runtime_spill::rewrite::apply_runtime_spill(
                        plan, function, register, admitted,
                    ) {
                        Ok(transformed) => transformed,
                        Err(error) => return Err(RuntimeSpillAllocationError::Rewrite(error)),
                    };
                *performed_spill = true;
                rewrite = RuntimeSpillStepRewrite::Merged(selected_instructions::SelectedProgram {
                    plan: std::sync::Arc::new(transformed),
                    optimization_unit,
                    work_schedule,
                });
                recorded.push(PostAllocationSelectedTransformation::RuntimeSpill);
                applied += 1;
            }
        }
        drop(domain);
        for index in batch_indices.drain(..).flatten() {
            batch_index_scratch.recycle(index);
        }
        let reused_pressure = match &rewrite {
            RuntimeSpillStepRewrite::Spill(bounded) => {
                failed_crossing.and_then(|probe| probe.reuse_for(bounded))
            }
            RuntimeSpillStepRewrite::FixedOccurrences(_)
            | RuntimeSpillStepRewrite::Split(_)
            | RuntimeSpillStepRewrite::Rematerialization(_)
            | RuntimeSpillStepRewrite::Merged(_) => None,
        };
        #[cfg(feature = "allocation-research")]
        super::trace::event(format_args!(
            "probe function={func_idx} virtuals={} recorded={} reused={}",
            rewrite.selected().selected_plan().functions[pressured]
                .virtual_registers
                .len(),
            recorded.len(),
            reused_pressure.is_some()
        ));
        let (unsealed, probe_result) = if let Some((unsealed, pressure)) = reused_pressure {
            (unsealed, Err(pressure))
        } else {
            let unsealed = reanalyze_unsealed_with_scratch(
                environment,
                availability,
                &analysis_source.selected(),
                &current_facts,
                &rewrite.selected(),
                reanalysis_scratch,
            )?;
            let probe_result = home_reuse.probe_all(
                environment.identity(),
                rewrite.selected().selected_plan(),
                unsealed.legality_functions(),
                unsealed.range_functions(),
                environment.physical(),
                callees,
            );
            (unsealed, probe_result)
        };
        match probe_result {
            Ok(()) => {
                return finish(rewrite, unsealed, home_reuse, recorded);
            }
            Err(error) if error.admits_runtime_recovery() => {
                failure = error;
                current_facts = unsealed;
                current = rewrite;
                analysis_source = current.clone();
                pending_pressure = home_reuse.take_pressure();
                pending_pressure.reverse();
                pending_pressure.pop();
                round_had_single_failure = pending_pressure.is_empty();
                batch_spills = 0;
                direct_batch = true;
            }
            Err(error) => {
                return Err(RuntimeSpillAllocationError::Homes(
                    remap_home_error_function(error, func_idx),
                ));
            }
        }
    }
    Err(RuntimeSpillAllocationError::Homes(
        remap_home_error_function(failure, func_idx),
    ))
}
