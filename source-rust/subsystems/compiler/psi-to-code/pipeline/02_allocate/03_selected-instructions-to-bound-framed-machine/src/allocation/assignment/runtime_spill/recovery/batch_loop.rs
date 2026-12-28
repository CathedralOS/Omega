// Support submodule for `runtime_spill::recovery`: coordinates multi-function
// parallel single-function recovery, pre-legality `NoCandidateViews` recovery,
// and the sequential single-function fallback loop.

use super::*;
use crate::allocation::home_assignment::compute::{
    PlacementInputs, PlacementScratch, place_function,
};
use crate::allocation::{FunctionRegisterHomes, RegisterHomeError};
use crate::register_mask::RegisterMask;

type PressureSite = (usize, RegisterHomeError, Vec<RegisterHomeError>);

pub(crate) fn probe_placement(
    scratch: &mut PlacementScratch,
    inputs: PlacementInputs<'_>,
) -> (
    Result<FunctionRegisterHomes, RegisterHomeError>,
    Vec<RegisterHomeError>,
) {
    let mut pressure = Vec::new();
    let result = place_function(inputs, Some(&mut pressure), scratch);
    (result, pressure)
}

fn collect_placement(
    index: usize,
    (result, mut pressure): (
        Result<FunctionRegisterHomes, RegisterHomeError>,
        Vec<RegisterHomeError>,
    ),
    failing: &mut Vec<PressureSite>,
) -> Result<Option<FunctionRegisterHomes>, RuntimeSpillAllocationError> {
    match result {
        Ok(homes) => Ok(Some(homes)),
        Err(error) if error.admits_runtime_recovery() => {
            pressure.reverse();
            pressure.pop();
            failing.push((index, error, pressure));
            Ok(None)
        }
        Err(error) => Err(RuntimeSpillAllocationError::Homes(
            remap_home_error_function(error, index),
        )),
    }
}

fn single_function_program(
    base_plan: &SelectedInstructionPlan,
    opt_unit: optimization_core::OptimizationUnitIdentity,
    work_sched: semantic_vocabulary::WorkScheduleIdentity,
    function_index: usize,
) -> selected_instructions::SelectedProgram {
    let function_arc = base_plan
        .functions
        .shared_at(function_index)
        .expect("failing function index in bounds");
    let single_plan = std::sync::Arc::new(SelectedInstructionPlan {
        contracts: std::sync::Arc::clone(&base_plan.contracts),
        psi: base_plan.psi,
        work_schedule: base_plan.work_schedule,
        target: base_plan.target,
        entry: base_plan.entry,
        functions: selected_instructions::SelectedFunctions::from_single_shared(function_arc),
    });
    selected_instructions::SelectedProgram {
        plan: single_plan,
        optimization_unit: opt_unit,
        work_schedule: work_sched,
    }
}

pub(super) fn recover_before_legality(
    ranges: StagedOptimizedLiveRanges,
    availability: ValidatedAllocatorAvailability,
    cached_legality: Vec<Option<std::sync::Arc<register_homes::FunctionAllocationLegality>>>,
    search: selected_instruction_analyses::RecoverySearch,
    retain_liveness: bool,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    let base_flows = ranges.compact_flows().cloned();
    let source = RuntimeSpillSource::PreLegalityLiveRanges {
        ranges,
        availability,
    };
    let (rewrite, partial, recorded) = {
        let resolved = source.resolve();
        let environment = resolved.environment;
        let availability = resolved.availability;
        let budget = resolved.budget;
        let rewrite = materialize_selected_fixed_occurrences(&resolved.base, environment, budget)
            .map(RuntimeSpillStepRewrite::FixedOccurrences)
            .map_err(RuntimeSpillAllocationError::FixedOccurrences)?;
        let recorded = vec![rewrite.transformation()];
        let partial = PartialLegalityRecoveryFacts::analyze_from_live_ranges(
            selected_instruction_analyses::RecoveryReanalysisInputs {
                base_liveness: resolved.liveness,
                base_ranges: resolved.ranges,
                previous: &resolved.base,
                selected: &rewrite.selected(),
                availability,
                physical: environment.physical(),
                reservations: environment.reservations(),
                cached_legality: &cached_legality,
                base_flows: base_flows.as_ref(),
            },
        )
        .map_err(map_reanalysis_error)?;
        (rewrite, partial, recorded)
    };
    drop(base_flows);
    let released = source.released();
    crate::allocation::while_releasing(
        || {
            drop(cached_legality);
            source.parallel_drop();
        },
        || {
            recover_from_partial_legality(
                released,
                rewrite,
                partial,
                recorded,
                search,
                retain_liveness,
            )
        },
    )
}

fn recover_from_partial_legality(
    source: ReleasedSpillSource,
    rewrite: RuntimeSpillStepRewrite,
    partial: PartialLegalityRecoveryFacts,
    recorded: Vec<PostAllocationSelectedTransformation>,
    search: selected_instruction_analyses::RecoverySearch,
    retain_liveness: bool,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    let sites = partial.no_candidate_views();
    if sites.is_empty() {
        let initial_facts = partial
            .into_unsealed(
                rewrite.selected().shared_selected_plan(),
                std::iter::empty(),
            )
            .map_err(RuntimeSpillAllocationError::Legality)?;
        return recover_over_unsealed(
            source,
            rewrite,
            initial_facts,
            FunctionHomeReuse::with_options(search.ipra, search.post_coloring_coalescing),
            recorded,
            search,
            retain_liveness,
        );
    }
    let environment = &source.environment;
    let availability = &source.availability;
    let budget = source.budget;
    let base_selected = rewrite.selected();
    let base_plan = base_selected.selected_plan();
    let opt_unit = base_selected.optimization_unit_identity();
    let work_sched = base_selected.work_schedule_identity();
    let recover_site = |site: NoCandidateViewsSite| {
        let program = single_function_program(base_plan, opt_unit, work_sched, site.function);
        recover_single_function_no_candidate_views(
            site.function,
            program,
            site,
            &mut selected_instruction_analyses::ReanalysisScratch::default(),
            environment,
            availability,
            budget,
        )
    };
    use worker_budget::prelude::*;
    let recovered_sites: Vec<_> = sites.par_iter().copied().map(recover_site).collect();
    let mut merged_plan = base_plan.clone();
    let mut recorded = recorded;
    let mut fact_updates = Vec::with_capacity(recovered_sites.len());
    for item in recovered_sites {
        let item = item?;
        let function = item
            .program
            .plan
            .functions
            .shared_at(0)
            .expect("one recovered function");
        merged_plan
            .functions
            .replace_shared(item.func_idx, function);
        recorded.extend(item.recorded);
        let (liveness, materialized, ranges, legality) = item.facts.into_single_function();
        fact_updates.push((item.func_idx, liveness, materialized, ranges, legality));
    }
    let merged_plan_arc = std::sync::Arc::new(merged_plan);
    let merged_facts = partial
        .into_unsealed(std::sync::Arc::clone(&merged_plan_arc), fact_updates)
        .map_err(RuntimeSpillAllocationError::Legality)?;
    let merged_program = selected_instructions::SelectedProgram {
        plan: merged_plan_arc,
        optimization_unit: opt_unit,
        work_schedule: work_sched,
    };

    recover_over_unsealed(
        source,
        RuntimeSpillStepRewrite::Merged(merged_program),
        merged_facts,
        FunctionHomeReuse::with_options(search.ipra, search.post_coloring_coalescing),
        recorded,
        search,
        retain_liveness,
    )
}

pub(super) fn recover_over(
    source: RuntimeSpillSource,
    home_reuse: FunctionHomeReuse,
    search: selected_instruction_analyses::RecoverySearch,
    retain_liveness: bool,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    let (rewrite, initial_facts, recorded, fixed_changed) = {
        let resolved = source.resolve();
        let environment = resolved.environment;
        let availability = resolved.availability;
        let budget = resolved.budget;
        let rewrite = materialize_selected_fixed_occurrences(&resolved.base, environment, budget)
            .map(RuntimeSpillStepRewrite::FixedOccurrences)
            .map_err(RuntimeSpillAllocationError::FixedOccurrences)?;
        let fixed_changed = !std::ptr::eq(
            resolved.base.selected_plan(),
            rewrite.selected().selected_plan(),
        ) && {
            let base_fns = &resolved.base.selected_plan().functions;
            let next_selected = rewrite.selected();
            let next_fns = &next_selected.selected_plan().functions;
            base_fns.len() != next_fns.len()
                || (0..base_fns.len()).any(|function_index| {
                    !base_fns.shares_function_storage(next_fns, function_index)
                        && base_fns[function_index] != next_fns[function_index]
                })
        };
        let anchor_legality = resolved
            .legality
            .expect("recover_over requires legality-backed spill source");
        let initial_facts = {
            let base_facts = UnsealedRecoveryFacts::from_validated(
                resolved.liveness,
                resolved.ranges,
                anchor_legality,
            );
            reanalyze_unsealed(
                environment,
                availability,
                &resolved.base,
                &base_facts,
                &rewrite.selected(),
            )
        }?;
        let recorded = vec![rewrite.transformation()];
        (rewrite, initial_facts, recorded, fixed_changed)
    };
    let released = source.released();
    let mut home_reuse = home_reuse;
    if fixed_changed {
        home_reuse.ipra_mut().clear();
    }
    crate::allocation::while_releasing(
        || source.parallel_drop(),
        || {
            recover_over_unsealed(
                released,
                rewrite,
                initial_facts,
                home_reuse,
                recorded,
                search,
                retain_liveness,
            )
        },
    )
}

fn recover_over_unsealed(
    source: ReleasedSpillSource,
    rewrite: RuntimeSpillStepRewrite,
    initial_facts: UnsealedRecoveryFacts,
    mut home_reuse: FunctionHomeReuse,
    mut recorded: Vec<PostAllocationSelectedTransformation>,
    search: selected_instruction_analyses::RecoverySearch,
    retain_liveness: bool,
) -> Result<RuntimeSpillAllocation, RuntimeSpillAllocationError> {
    let environment = &source.environment;
    let availability = &source.availability;
    let budget = source.budget;
    let count = initial_facts.legality_functions().len();
    if count >= 2 {
        let legality_functions = initial_facts.legality_functions();
        let range_functions = initial_facts.range_functions();
        if legality_functions.len() != range_functions.len() {
            return Err(RuntimeSpillAllocationError::Homes(
                crate::allocation::RegisterHomeError::RootMismatch,
            ));
        }
        let selected_ref = rewrite.selected();
        let selected_plan = selected_ref.selected_plan();
        let physical = environment.physical();
        let ipra_ctx = (search.ipra && selected_plan.functions.len() == count)
            .then(|| {
                crate::allocation::assignment::home_assignment::compute::ipra::IpraContext::with_availability(
                    environment,
                    availability,
                )
            })
            .flatten();
        let env_id = environment.identity();
        let mut failing = Vec::new();
        let mut independent = Vec::with_capacity(if ipra_ctx.is_none() { count } else { 0 });
        let inputs = |index: usize| PlacementInputs {
            function: 0,
            legality: &legality_functions[index],
            ranges: &range_functions[index],
            selected: selected_plan.functions.get(index),
            physical,
            avoid_mask: RegisterMask::EMPTY,
            avoid_views: &[],
        };
        let mut probe_function = |index: usize,
                                  ipra_eligible: bool,
                                  preserve_arg_regs: bool|
         -> Result<(), RuntimeSpillAllocationError> {
            let (avoid_mask, avoid_views) = if preserve_arg_regs && let Some(context) = &ipra_ctx {
                context.argument_views(selected_plan, legality_functions[index].machine)
            } else {
                (RegisterMask::EMPTY, &[][..])
            };
            let legality = &legality_functions[index];
            let ranges = &range_functions[index];
            if legality.machine != ranges.machine {
                return Err(RuntimeSpillAllocationError::Homes(
                    crate::allocation::RegisterHomeError::FunctionMismatch { function: index },
                ));
            }
            let selected = selected_plan.functions.get(index);
            let refined = ipra_ctx.as_ref().zip(selected).and_then(|(context, sel)| {
                match crate::allocation::assignment::home_assignment::compute::ipra::refine_caller_legality(
                    sel,
                    legality,
                    ranges,
                    physical,
                    context,
                    home_reuse.ipra(),
                ) {
                    std::borrow::Cow::Owned(refined) => Some(refined),
                    std::borrow::Cow::Borrowed(_) => None,
                }
            });
            if home_reuse.has_matching(env_id, index, legality, refined.as_ref(), ranges) {
                if ipra_eligible
                    && let (Some(context), Some(sel)) = (&ipra_ctx, selected)
                    && home_reuse.ipra().get(sel.machine).is_none()
                    && let Some(homes) = home_reuse.cached_homes(index).cloned()
                {
                    home_reuse.ipra_mut().record_function(
                        sel,
                        &homes,
                        physical,
                        context,
                        selected_plan.uses_private_windows_x64(sel.machine),
                    );
                }
                return Ok(());
            }
            if let Some((error, mut local_pressure)) =
                home_reuse.take_matching_failure(env_id, index, legality, refined.as_ref(), ranges)
            {
                let remapped_err = remap_home_error_function(error, 0);
                local_pressure.reverse();
                local_pressure.pop();
                for item in &mut local_pressure {
                    let prev =
                        std::mem::replace(item, crate::allocation::RegisterHomeError::RootMismatch);
                    *item = remap_home_error_function(prev, 0);
                }
                failing.push((index, remapped_err, local_pressure));
                return Ok(());
            }
            // Callees publish their clobbers before dependent callers. All
            // other placements read only the frozen legality and range rows.
            if ipra_ctx.is_none() {
                independent.push(index);
                return Ok(());
            }
            let placement = probe_placement(
                home_reuse.scratch_mut(),
                PlacementInputs {
                    legality: refined.as_ref().unwrap_or(legality),
                    avoid_mask,
                    avoid_views,
                    ..inputs(index)
                },
            );
            if let Some(homes) = collect_placement(index, placement, &mut failing)? {
                if ipra_eligible && let (Some(context), Some(sel)) = (&ipra_ctx, selected) {
                    home_reuse.ipra_mut().record_function(
                        sel,
                        &homes,
                        physical,
                        context,
                        selected_plan.uses_private_windows_x64(sel.machine),
                    );
                }
                home_reuse.insert_cached(
                    env_id,
                    index,
                    std::sync::Arc::clone(legality),
                    refined.map(std::sync::Arc::new),
                    std::sync::Arc::clone(ranges),
                    homes,
                );
            }
            Ok(())
        };
        if ipra_ctx.is_some() {
            let call_order =
                crate::allocation::assignment::home_assignment::compute::ipra::CallGraphOrder::compute(
                    selected_plan,
                );
            for entry in call_order.entries {
                probe_function(entry.index, entry.ipra_eligible, entry.preserve_arg_regs)?;
            }
        } else {
            let prepared = (0..count).try_for_each(|index| probe_function(index, false, false));
            let placements = crate::allocation::map_function_tiles(
                independent.len(),
                |position| {
                    let ranges = &range_functions[independent[position]];
                    std::mem::size_of_val(ranges.virtual_registers.as_slice())
                        + ranges.interference.len() * size_of::<[u32; 2]>()
                },
                || {
                    let mut scratch = PlacementScratch::default();
                    scratch.post_coloring_coalescing = search.post_coloring_coalescing;
                    scratch
                },
                |scratch, position| {
                    let index = independent[position];
                    (index, probe_placement(scratch, inputs(index)))
                },
            );
            // Consume in source order so a worker finishing early cannot
            // change the first diagnostic or pressure backlog.
            for (index, placement) in placements {
                if let Some(homes) = collect_placement(index, placement, &mut failing)? {
                    home_reuse.insert_cached(
                        env_id,
                        index,
                        std::sync::Arc::clone(&legality_functions[index]),
                        None,
                        std::sync::Arc::clone(&range_functions[index]),
                        homes,
                    );
                }
            }
            prepared?;
        }
        if failing.is_empty() {
            return publish_recovery(
                source,
                rewrite,
                initial_facts,
                &mut home_reuse,
                &recorded,
                retain_liveness,
            );
        }
        let base_selected = rewrite.selected();
        let base_plan = base_selected.selected_plan();
        let opt_unit = base_selected.optimization_unit_identity();
        let work_sched = base_selected.work_schedule_identity();
        let build_job = |(func_idx, error, pending): (
            usize,
            crate::allocation::RegisterHomeError,
            Vec<crate::allocation::RegisterHomeError>,
        )| {
            let prog = single_function_program(base_plan, opt_unit, work_sched, func_idx);
            let single_facts =
                initial_facts.single_function(std::sync::Arc::clone(&prog.plan), func_idx);
            (func_idx, prog, single_facts, error, pending)
        };
        let callees = ipra_ctx
            .as_ref()
            .map(|context| (context, home_reuse.ipra()));
        failing.sort_unstable_by_key(|(function_index, _, _)| *function_index);
        use worker_budget::prelude::*;
        // Call summaries are frozen before recovery. Build each single-function
        // view on the worker so its temporary facts die before the next job.
        let recovered: Vec<(
            usize,
            Result<SingleFunctionRecovered, RuntimeSpillAllocationError>,
        )> = failing
            .into_par_iter()
            .map_init(
                single_function::SingleFunctionRecoveryScratch::default,
                |recovery_scratch, job| {
                    let (func_idx, prog, facts, error, pending) = build_job(job);
                    let recovery_result = single_function::recover_with_callees(
                        single_function::SingleFunctionRecoveryInput {
                            function_index: func_idx,
                            initial_program: prog,
                            initial_facts: facts,
                            initial_failure: error,
                            pending_pressure: pending,
                            environment,
                            availability,
                            budget,
                        },
                        callees,
                        search,
                        recovery_scratch,
                    );
                    (func_idx, recovery_result)
                },
            )
            .collect();
        let mut merged_plan = base_plan.clone();
        let mut fact_updates = Vec::with_capacity(recovered.len());
        for (_, item) in recovered {
            let mut item = item?;
            // Use the same finalized direct callees as the recovery probes.
            // Do not change a function whose summary a caller may have used.
            let item_refined = ipra_ctx.as_ref().and_then(|context| {
                match crate::allocation::home_assignment::compute::ipra::refine_caller_legality(
                    &item.function,
                    &item.legality,
                    &item.ranges,
                    physical,
                    context,
                    home_reuse.ipra(),
                ) {
                    std::borrow::Cow::Owned(refined) => Some(std::sync::Arc::new(refined)),
                    std::borrow::Cow::Borrowed(_) => None,
                }
            });
            if let Some(refined) = item_refined.as_deref()
                && search.post_coloring_coalescing
                && home_reuse.ipra().get(item.legality.machine).is_none()
            {
                crate::allocation::home_assignment::compute::placement::reuse_caller_scratch(
                    item.func_idx,
                    refined,
                    &item.ranges,
                    physical,
                    &mut item.homes,
                )
                .map_err(RuntimeSpillAllocationError::Homes)?;
            }
            merged_plan
                .functions
                .replace_shared(item.func_idx, item.function);
            home_reuse.insert_cached(
                env_id,
                item.func_idx,
                std::sync::Arc::clone(&item.legality),
                item_refined,
                std::sync::Arc::clone(&item.ranges),
                item.homes,
            );
            recorded.extend(item.recorded);
            fact_updates.push((
                item.func_idx,
                item.liveness,
                item.materialized,
                item.ranges,
                item.legality,
            ));
        }
        let merged_plan_arc = std::sync::Arc::new(merged_plan);
        let (merged_facts, replaced_facts) =
            initial_facts.replace_functions(std::sync::Arc::clone(&merged_plan_arc), fact_updates);
        let merged_program = selected_instructions::SelectedProgram {
            plan: merged_plan_arc,
            optimization_unit: opt_unit,
            work_schedule: work_sched,
        };
        // The replaced bodies and tables are dead from here on.
        rewrite.parallel_drop();
        replaced_facts.parallel_drop();
        return publish_recovery(
            source,
            RuntimeSpillStepRewrite::Merged(merged_program),
            merged_facts,
            &mut home_reuse,
            &recorded,
            retain_liveness,
        );
    }
    let initial_failure = match home_reuse.probe_all(
        environment.identity(),
        rewrite.selected().selected_plan(),
        initial_facts.legality_functions(),
        initial_facts.range_functions(),
        environment.physical(),
        None,
    ) {
        Ok(()) => {
            return publish_recovery(
                source,
                rewrite,
                initial_facts,
                &mut home_reuse,
                &recorded,
                retain_liveness,
            );
        }
        Err(error) if error.admits_runtime_recovery() => error,
        Err(error) => return Err(RuntimeSpillAllocationError::Homes(error)),
    };
    let initial_rewrite = rewrite;
    // `take_pressure` yields failures in discovery order with the primary failure
    // first; reversing and popping puts the remaining backlog in LIFO discovery order.
    let mut initial_pending_pressure = home_reuse.take_pressure();
    initial_pending_pressure.reverse();
    initial_pending_pressure.pop();
    let initial_recorded_len = recorded.len();
    let mut allow_shared = true;
    let mut performed_spill = false;
    let mut failure = initial_failure.clone();
    let mut current = initial_rewrite.clone();
    let mut analysis_source = current.clone();
    let mut pending_pressure = initial_pending_pressure.clone();
    let mut current_facts = initial_facts.clone();
    let mut batch_indices: Vec<Option<BatchFunctionIndex>> = Vec::new();
    let mut rosters: Vec<Option<FunctionRoster>> = Vec::new();
    let mut dominance = None;
    let mut round_had_single_failure = pending_pressure.is_empty();
    loop {
        let selected = current.selected();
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
        if let Some(func_idx) = failure_function
            && batch_indices.get(func_idx).is_none_or(Option::is_none)
            && let Some(func_ranges) = current_facts.range_functions().get(func_idx)
        {
            if func_idx >= batch_indices.len() {
                batch_indices.resize_with(func_idx + 1, || None);
            }
            let function_body = selected.plan().functions.get(func_idx);
            batch_indices[func_idx] =
                Some(BatchFunctionIndex::with_function_legality_depths_and_focus(
                    func_ranges,
                    function_body,
                    current_facts
                        .legality_functions()
                        .get(func_idx)
                        .map(|legality| legality.as_ref()),
                    Some(environment.physical()),
                    None,
                    None,
                ));
        }
        let domain = FailedDomain::of(&failure, current_facts.range_functions(), &batch_indices);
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
            FunctionRoster::new(pressured, candidates(selected.plan(), pressured))
                .for_target(environment.target().architecture)
        });
        let split = admissible_split(
            domain.as_ref(),
            RewriteScope::InterferingDomains,
            roster,
            &selected,
            environment,
            budget,
            &mut dominance,
        )?;
        let before_use = if split.is_none() {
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
        let remat = if split.is_none() && before_use.is_none() {
            admissible_rematerialization(
                domain.as_ref(),
                RewriteScope::InterferingDomains,
                roster,
                &selected,
                environment,
                budget,
                &mut dominance,
            )?
        } else {
            None
        };
        let mut failed_crossing = None;
        let rewritten_candidate;
        let rewrite = if let Some(split) = before_use {
            rewritten_candidate = if let crate::allocation::RegisterHomeError::NoCommonCandidate {
                function,
                register,
            } = failure
            {
                (function, VirtualRegisterId(register))
            } else {
                unreachable!("before-use split belongs to an intrinsic failure")
            };
            RuntimeSpillStepRewrite::Split(split)
        } else if let Some((candidate, split)) = split {
            rewritten_candidate = candidate;
            roster.remove_register(candidate.1);
            if let Some(body) = split.transformed().functions.get(pressured)
                && let Some(appended) = body.virtual_registers.get(old_vreg_len..)
            {
                roster.extend(
                    None,
                    appended
                        .iter()
                        .filter(|register| is_recovery_candidate(body, register))
                        .map(|register| (pressured, register.id)),
                );
            }
            RuntimeSpillStepRewrite::Split(split)
        } else if let Some((candidate, remat)) = remat {
            rewritten_candidate = candidate;
            roster.remove_register(candidate.1);
            RuntimeSpillStepRewrite::Rematerialization(remat)
        } else {
            let Some((function, register, pressure_block)) =
                select_spill(&failure, roster, domain.as_ref())
            else {
                if !std::ptr::eq(
                    selected.selected_plan(),
                    analysis_source.selected().selected_plan(),
                ) && *selected.selected_plan() != *analysis_source.selected().selected_plan()
                {
                    drop(domain);
                    batch_indices.clear();
                    let unsealed = reanalyze_unsealed(
                        environment,
                        availability,
                        &analysis_source.selected(),
                        &current_facts,
                        &selected,
                    )?;
                    match home_reuse.probe_all(
                        environment.identity(),
                        selected.selected_plan(),
                        unsealed.legality_functions(),
                        unsealed.range_functions(),
                        environment.physical(),
                        None,
                    ) {
                        Ok(()) => {
                            return publish_recovery(
                                source,
                                current,
                                unsealed,
                                &mut home_reuse,
                                &recorded,
                                retain_liveness,
                            );
                        }
                        Err(error) if error.admits_runtime_recovery() => {
                            failure = error;
                            current_facts = unsealed;
                            analysis_source = current.clone();
                            pending_pressure = home_reuse.take_pressure();
                            pending_pressure.reverse();
                            pending_pressure.pop();
                            round_had_single_failure = pending_pressure.is_empty();
                            continue;
                        }
                        Err(error) => {
                            return Err(RuntimeSpillAllocationError::Homes(error));
                        }
                    }
                }
                // If shared-slot spilling exhausts candidates without relieving
                // `NoCompatibleHome`, restart from the initial rewrite with `PerUse`
                // spilling so each reload gets its own short live range.
                if allow_shared
                    && performed_spill
                    && matches!(
                        failure,
                        crate::allocation::RegisterHomeError::NoCompatibleHome { .. }
                    )
                {
                    drop(domain);
                    allow_shared = false;
                    performed_spill = false;
                    failure = initial_failure.clone();
                    current = initial_rewrite.clone();
                    analysis_source = current.clone();
                    pending_pressure = initial_pending_pressure.clone();
                    round_had_single_failure = pending_pressure.is_empty();
                    current_facts = initial_facts.clone();
                    batch_indices.clear();
                    rosters.clear();
                    recorded.truncate(initial_recorded_len);
                    continue;
                }
                break;
            };
            roster.remove_register(register);
            rewritten_candidate = (function, register);
            let dominance = step_dominance(&mut dominance, &selected, function)?;

            match rematerialize_selected_runtime_value(
                &selected,
                function,
                register,
                environment,
                budget,
                dominance,
            ) {
                Ok(rewrite) => RuntimeSpillStepRewrite::Rematerialization(rewrite),
                Err(_) => {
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
                    if allow_shared && pending_pressure.is_empty() && round_had_single_failure {
                        match spill(RuntimeSpillSpanPolicy::UnitWriteCrossing) {
                            Ok((crossing, false)) => {
                                bounded_already = Some(crossing);
                            }
                            Ok((crossing, true)) => {
                                let probe = reanalyze_unsealed(
                                    environment,
                                    availability,
                                    &analysis_source.selected(),
                                    &current_facts,
                                    &SelectedProgramRef::new(&crossing),
                                )?;
                                match home_reuse.probe_all(
                                    environment.identity(),
                                    crossing.selected_plan(),
                                    probe.legality_functions(),
                                    probe.range_functions(),
                                    environment.physical(),
                                    None,
                                ) {
                                    Ok(()) => {
                                        let rewrite = RuntimeSpillStepRewrite::Spill(crossing);
                                        recorded.push(rewrite.transformation());
                                        return publish_recovery(
                                            source,
                                            rewrite,
                                            probe,
                                            &mut home_reuse,
                                            &recorded,
                                            retain_liveness,
                                        );
                                    }
                                    Err(error) if error.admits_runtime_recovery() => {
                                        failed_crossing = Some(SpillPressureProbe {
                                            rewrite: crossing,
                                            facts: probe,
                                            failure: error,
                                        });
                                    }
                                    Err(error) => {
                                        return Err(RuntimeSpillAllocationError::Homes(error));
                                    }
                                }
                            }
                            Err(_) => {}
                        }
                    }
                    if let Some(rewrite) = bounded_already {
                        performed_spill = true;
                        RuntimeSpillStepRewrite::Spill(rewrite)
                    } else {
                        let spill_result = spill(if allow_shared {
                            RuntimeSpillSpanPolicy::UnitWriteBounded
                        } else {
                            RuntimeSpillSpanPolicy::PerUse
                        })
                        .map(|(rewrite, _)| rewrite);
                        match spill_result {
                            Ok(rewrite) => {
                                performed_spill = true;
                                RuntimeSpillStepRewrite::Spill(rewrite)
                            }
                            Err(error) if inadmissible(&error) => continue,
                            Err(error) => {
                                return Err(RuntimeSpillAllocationError::Rewrite(error));
                            }
                        }
                    }
                }
            }
        };
        if let Some(domain) = &domain {
            domain.retain_unrelieved(rewritten_candidate.1, &mut pending_pressure);
        } else {
            pending_pressure.clear();
        }
        if let Some(next_failure) = pending_pressure.pop() {
            recorded.push(rewrite.transformation());
            current = rewrite;
            failure = next_failure;
            continue;
        }
        drop(domain);
        batch_indices.clear();
        let reused_pressure = match &rewrite {
            RuntimeSpillStepRewrite::Spill(bounded) => {
                failed_crossing.and_then(|probe| probe.reuse_for(bounded))
            }
            RuntimeSpillStepRewrite::FixedOccurrences(_)
            | RuntimeSpillStepRewrite::Split(_)
            | RuntimeSpillStepRewrite::Rematerialization(_)
            | RuntimeSpillStepRewrite::Merged(_) => None,
        };
        let (unsealed, probe_result) = if let Some((unsealed, pressure)) = reused_pressure {
            (unsealed, Err(pressure))
        } else {
            let unsealed = reanalyze_unsealed(
                environment,
                availability,
                &analysis_source.selected(),
                &current_facts,
                &rewrite.selected(),
            )?;
            let probe_result = home_reuse.probe_all(
                environment.identity(),
                rewrite.selected().selected_plan(),
                unsealed.legality_functions(),
                unsealed.range_functions(),
                environment.physical(),
                None,
            );
            (unsealed, probe_result)
        };
        recorded.push(rewrite.transformation());
        match probe_result {
            Ok(()) => {
                return publish_recovery(
                    source,
                    rewrite,
                    unsealed,
                    &mut home_reuse,
                    &recorded,
                    retain_liveness,
                );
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
            }
            Err(error) => return Err(RuntimeSpillAllocationError::Homes(error)),
        }
    }
    Err(RuntimeSpillAllocationError::Homes(failure))
}

#[cfg(test)]
#[test]
fn spill_and_rematerialization_keep_proved_ranges_through_home_assignment() {
    use crate::allocation::analyses::{
        analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
        materialize_allocator_availability,
    };
    use crate::allocation::rewrites::instruction;
    use crate::allocation::{
        assign_register_homes, spill_selected_runtime_value, verify_post_allocation_invariants,
    };
    use operation_evidence::value_ranges::ValueRange;
    use register_environment::baseline_target_register_environment;
    use register_homes::AllocatorAvailabilityPolicy;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
        SelectedFunctionContracts, SelectedInstructionId, SelectedInstructionKind,
        SelectedProgramContracts, SelectedTerminator, SelectedValueRanges, VirtualRegister,
        VirtualRegisterOrigin, test_support::placeholder_plan,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, ScalarType,
    };
    use std::sync::Arc;

    let mut plan = Arc::unwrap_or_clone(placeholder_plan(1));
    let environment = baseline_target_register_environment(plan.target).unwrap();
    let keys = environment.selected_keys();
    let materialize = environment.constraint(keys.materialize_i64).unwrap();
    let victim = VirtualRegisterId(0);
    let copy = VirtualRegisterId(1);
    let entry = SelectedBlockId(0);
    let register = |id, instruction, operand| VirtualRegister {
        id,
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        class: materialize.operands[0].class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(instruction),
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    plan.functions = vec![SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: plan.entry,
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![register(victim, 0, 0), register(copy, 1, 1)],
        }),
        entry_block: entry,
        blocks: vec![SelectedBlock {
            id: entry,
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                instruction(
                    SelectedInstructionId(0),
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(37),
                    },
                    materialize,
                    &[victim],
                ),
                instruction(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::CopyI64,
                    environment.constraint(keys.copy_i64).unwrap(),
                    &[victim, copy],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: instruction(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ReturnUnit,
                    environment.constraint(keys.return_unit).unwrap(),
                    &[],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    }]
    .into();
    let interval = ValueRange::new(0, 63).unwrap();
    let exact = ValueRange::new(37, 37).unwrap();
    let ranges = SelectedValueRanges {
        register_ranges: Arc::from([(victim, exact), (copy, interval)]),
        block_offsets: Arc::from([0, 1]),
        block_entries: Arc::from([(copy, exact)]),
    };
    plan.contracts = Arc::new(
        SelectedProgramContracts::default()
            .with_selected_value_ranges(vec![(plan.entry, Arc::new(ranges))]),
    );
    let selected = single_function_program(
        &plan,
        optimization_core::OptimizationUnitIdentity::from_bytes([3; 32]),
        plan.work_schedule,
        0,
    );
    let dominance = BlockDominance::of_function(0, &plan.functions[0]).unwrap();
    let budget = OptimizationWorkBudget::new(1 << 20, 1 << 20, 1 << 30, 1 << 20, 1 << 20).unwrap();
    let spill =
        spill_selected_runtime_value(&selected, 0, victim, &environment, budget, &dominance)
            .unwrap();
    let rematerialization = rematerialize_selected_runtime_value(
        &selected,
        0,
        victim,
        &environment,
        budget,
        &dominance,
    )
    .unwrap();
    let constraints = environment.allocation_constraint_keys();
    let availability = materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &constraints,
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap();
    for rewrite in [
        RuntimeSpillStepRewrite::Spill(spill),
        RuntimeSpillStepRewrite::Rematerialization(rematerialization),
    ] {
        let selected = rewrite.selected();
        let liveness = analyze_liveness(&selected).unwrap();
        let live_ranges = analyze_live_ranges(&selected, &liveness).unwrap();
        let legality = analyze_allocation_legality(
            &live_ranges,
            &availability,
            environment.identity(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &constraints,
        )
        .unwrap();
        let homes = assign_register_homes(&legality, &live_ranges, &environment).unwrap();
        let allocated = &homes.plan().selected;
        verify_post_allocation_invariants(
            allocated,
            live_ranges.plan(),
            homes.plan(),
            &environment,
        )
        .unwrap();
        let ranges = allocated
            .contracts
            .selected_value_ranges(plan.entry)
            .unwrap();
        assert_eq!(ranges.register_range(victim), Some(exact));
        assert_eq!(ranges.register_range(copy), Some(interval));
        assert_eq!(ranges.range_at_block(copy, entry), Some(exact));
        // Recovery appends fresh temporaries. Neither operation recycles an old ID.
        assert!(allocated.functions[0].virtual_registers.len() > 2);
        assert_eq!(ranges.range_at_block(VirtualRegisterId(2), entry), None);
    }
}
