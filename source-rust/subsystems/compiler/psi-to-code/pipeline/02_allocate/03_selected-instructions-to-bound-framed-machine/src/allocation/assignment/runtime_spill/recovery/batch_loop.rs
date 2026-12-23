// Support submodule for `runtime_spill::recovery`: coordinates multi-function
// parallel single-function recovery, pre-legality `NoCandidateViews` recovery,
// and the sequential single-function fallback loop.

use super::*;
use crate::allocation::home_assignment::compute::{
    PlacementInputs, PlacementScratch, compute_function_with_avoided_views_and_scratch,
};
use crate::allocation::{FunctionRegisterHomes, RegisterHomeError};
use crate::register_mask::RegisterMask;

type PressureSite = (usize, RegisterHomeError, Vec<RegisterHomeError>);

fn probe_placement(
    scratch: &mut PlacementScratch,
    inputs: PlacementInputs<'_>,
) -> (
    Result<FunctionRegisterHomes, RegisterHomeError>,
    Vec<RegisterHomeError>,
) {
    let mut pressure = Vec::new();
    let result =
        compute_function_with_avoided_views_and_scratch(inputs, Some(&mut pressure), scratch);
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
    func_idx: usize,
) -> selected_instructions::SelectedProgram {
    let func_arc = base_plan
        .functions
        .shared_at(func_idx)
        .expect("failing function index in bounds");
    let single_plan = std::sync::Arc::new(SelectedInstructionPlan {
        contracts: std::sync::Arc::clone(&base_plan.contracts),
        psi: base_plan.psi,
        work_schedule: base_plan.work_schedule,
        target: base_plan.target,
        entry: base_plan.entry,
        functions: selected_instructions::SelectedFunctions::from_single_shared(func_arc),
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
        let partial = PartialLegalityRecoveryFacts::analyze_from_live_ranges_reusing(
            resolved.liveness,
            resolved.ranges,
            &resolved.base,
            &rewrite.selected(),
            availability,
            environment.physical(),
            environment.reservations(),
            &cached_legality,
        )
        .map_err(map_reanalysis_error)?;
        (rewrite, partial, recorded)
    };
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
            environment,
            availability,
            budget,
        )
    };
    let recovered_sites: Vec<_> = if worker_budget::current_workers() > 1 && sites.len() >= 2 {
        use worker_budget::prelude::*;
        sites
            .par_iter()
            .with_max_len(1)
            .copied()
            .map(recover_site)
            .collect()
    } else {
        sites.iter().copied().map(recover_site).collect()
    };
    let mut merged_plan = base_plan.clone();
    let mut recorded = recorded;
    let mut fact_updates = Vec::with_capacity(recovered_sites.len());
    for item in recovered_sites {
        let item = item?;
        merged_plan
            .functions
            .replace_shared(item.func_idx, item.function);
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
                || (0..base_fns.len()).any(|idx| {
                    !base_fns.shares_function_storage(next_fns, idx)
                        && base_fns[idx] != next_fns[idx]
                })
        };
        #[cfg(feature = "allocation-research")]
        super::trace::event(format_args!("fixed changed={fixed_changed}"));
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
        // Only interprocedural allocation reads previously placed callees.
        // Otherwise queue the misses after checking both kinds of reuse.
        let parallel = ipra_ctx.is_none() && worker_budget::current_workers() > 1;
        let mut pending = Vec::new();
        let mut failing = Vec::new();
        let mut probe_function = |index: usize,
                                  ipra_eligible: bool,
                                  preserve_arg_regs: bool|
         -> Result<(), RuntimeSpillAllocationError> {
            let (avoid_mask, avoid_views) = if preserve_arg_regs && let Some(ctx) = &ipra_ctx {
                ctx.argument_views(selected_plan, legality_functions[index].machine)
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
            let refined = ipra_ctx.as_ref().zip(selected).and_then(|(ctx, sel)| {
                match crate::allocation::assignment::home_assignment::compute::ipra::refine_caller_legality(
                    sel,
                    legality,
                    ranges,
                    physical,
                    ctx,
                    home_reuse.ipra(),
                ) {
                    std::borrow::Cow::Owned(refined) => Some(refined),
                    std::borrow::Cow::Borrowed(_) => None,
                }
            });
            if home_reuse.has_matching(env_id, index, legality, refined.as_ref(), ranges) {
                if ipra_eligible
                    && let (Some(ctx), Some(sel)) = (&ipra_ctx, selected)
                    && home_reuse.ipra().get(sel.machine).is_none()
                    && let Some(homes) = home_reuse.cached_homes(index).cloned()
                {
                    home_reuse.ipra_mut().record_function(
                        sel,
                        &homes,
                        physical,
                        ctx,
                        selected_plan.uses_private_windows_x64(sel.machine),
                    );
                }
                return Ok(());
            }
            if let Some((err, mut local_pressure)) =
                home_reuse.take_matching_failure(env_id, index, legality, refined.as_ref(), ranges)
            {
                let remapped_err = remap_home_error_function(err, 0);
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
            if parallel {
                pending.push(index);
                return Ok(());
            }
            let placement = probe_placement(
                home_reuse.scratch_mut(),
                PlacementInputs {
                    function: 0,
                    legality: refined.as_ref().unwrap_or(legality),
                    ranges,
                    selected,
                    physical,
                    avoid_mask,
                    avoid_views,
                },
            );
            if let Some(homes) = collect_placement(index, placement, &mut failing)? {
                if ipra_eligible && let (Some(ctx), Some(sel)) = (&ipra_ctx, selected) {
                    home_reuse.ipra_mut().record_function(
                        sel,
                        &homes,
                        physical,
                        ctx,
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
            let checked = (0..count).try_for_each(|index| probe_function(index, false, false));
            if !pending.is_empty() {
                use worker_budget::prelude::*;
                let coalesce = home_reuse.scratch_mut().post_coloring_coalescing;
                pending.sort_unstable_by(|&left, &right| {
                    let left_regs = range_functions[left].virtual_registers.len();
                    let right_regs = range_functions[right].virtual_registers.len();
                    let left_work = (left_regs as u64)
                        .saturating_mul(range_functions[left].block_domains.len().max(1) as u64);
                    let right_work = (right_regs as u64)
                        .saturating_mul(range_functions[right].block_domains.len().max(1) as u64);
                    (right_work, right_regs, left).cmp(&(left_work, left_regs, right))
                });
                let placements: Vec<_> = pending
                    .into_par_iter()
                    .with_max_len(1)
                    .map_init(
                        || {
                            let mut scratch = PlacementScratch::default();
                            scratch.post_coloring_coalescing = coalesce;
                            scratch
                        },
                        |scratch, index| {
                            let placement = probe_placement(
                                scratch,
                                PlacementInputs {
                                    function: 0,
                                    legality: &legality_functions[index],
                                    ranges: &range_functions[index],
                                    selected: selected_plan.functions.get(index),
                                    physical,
                                    avoid_mask: RegisterMask::EMPTY,
                                    avoid_views: &[],
                                },
                            );
                            (index, placement)
                        },
                    )
                    .collect();
                // Publish in roster order, including errors before a later
                // machine mismatch that stopped the scan above.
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
            }
            checked?;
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
        let build_job = |(func_idx, err, pending): (
            usize,
            crate::allocation::RegisterHomeError,
            Vec<crate::allocation::RegisterHomeError>,
        )| {
            let prog = single_function_program(base_plan, opt_unit, work_sched, func_idx);
            let single_facts =
                initial_facts.single_function(std::sync::Arc::clone(&prog.plan), func_idx);
            (func_idx, prog, single_facts, err, pending)
        };
        let callees = ipra_ctx
            .as_ref()
            .map(|context| (context, home_reuse.ipra()));
        #[cfg(feature = "allocation-research")]
        let callees =
            callees.filter(|_| std::env::var_os("OMEGA_RESEARCH_ISOLATED_RECOVERY").is_none());
        let mut recovered: Vec<(
            usize,
            Result<SingleFunctionRecovered, RuntimeSpillAllocationError>,
        )> = if worker_budget::current_workers() > 1 && failing.len() >= 2 {
            use worker_budget::prelude::*;
            // Schedule largest virtual-register counts first (LPT) so heavy functions
            // start immediately and do not form a long tail on the worker pool.
            failing.sort_unstable_by(|a, b| {
                let a_len = range_functions[a.0].virtual_registers.len();
                let b_len = range_functions[b.0].virtual_registers.len();
                let a_work = (a_len as u64)
                    .saturating_mul(range_functions[a.0].block_domains.len().max(1) as u64);
                let b_work = (b_len as u64)
                    .saturating_mul(range_functions[b.0].block_domains.len().max(1) as u64);
                (b_work, b_len, a.0).cmp(&(a_work, a_len, b.0))
            });
            failing
                .into_par_iter()
                .with_max_len(1)
                .map(build_job)
                .map(|(func_idx, prog, facts, err, pending)| {
                    (
                        func_idx,
                        single_function::recover_with_callees(
                            single_function::SingleFunctionRecoveryInput {
                                function_index: func_idx,
                                initial_program: prog,
                                initial_facts: facts,
                                initial_failure: err,
                                pending_pressure: pending,
                                environment,
                                availability,
                                budget,
                            },
                            callees,
                            search,
                        ),
                    )
                })
                .collect()
        } else {
            failing.sort_unstable_by_key(|(idx, _, _)| *idx);
            failing
                .into_iter()
                .map(build_job)
                .map(|(func_idx, prog, facts, err, pending)| {
                    (
                        func_idx,
                        single_function::recover_with_callees(
                            single_function::SingleFunctionRecoveryInput {
                                function_index: func_idx,
                                initial_program: prog,
                                initial_facts: facts,
                                initial_failure: err,
                                pending_pressure: pending,
                                environment,
                                availability,
                                budget,
                            },
                            callees,
                            search,
                        ),
                    )
                })
                .collect()
        };
        recovered.sort_unstable_by_key(|(func_idx, _)| *func_idx);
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
                && crate::allocation::home_assignment::compute::placement::exchanges_enabled()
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
        return crate::allocation::while_releasing(
            || {
                worker_budget::join(
                    || rewrite.parallel_drop(),
                    || replaced_facts.parallel_drop(),
                );
            },
            || {
                publish_recovery(
                    source,
                    RuntimeSpillStepRewrite::Merged(merged_program),
                    merged_facts,
                    &mut home_reuse,
                    &recorded,
                    retain_liveness,
                )
            },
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
            let func_body = selected.plan().functions.get(func_idx);
            batch_indices[func_idx] =
                Some(BatchFunctionIndex::with_function_legality_depths_and_focus(
                    func_ranges,
                    func_body,
                    current_facts
                        .legality_functions()
                        .get(func_idx)
                        .map(|legality| legality.as_ref()),
                    Some(environment.physical()),
                    None,
                    None,
                ));
        }
        let domain =
            FailedDomain::of_indexed(&failure, current_facts.range_functions(), &batch_indices);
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
        #[cfg(feature = "allocation-research")]
        super::trace::event(format_args!(
            "global function={pressured} virtuals={old_vreg_len} failure={failure:?} pending={}",
            pending_pressure.len()
        ));
        let split = admissible_split_indexed(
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
            admissible_rematerialization_indexed(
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
                                span_policy,
                                budget,
                                pressure_block,
                                excluded_slots: &[],
                                ranges: function_ranges,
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
        #[cfg(feature = "allocation-research")]
        super::trace::event(format_args!(
            "global_step victim={} kind={:?}",
            rewritten_candidate.1.0,
            rewrite.transformation()
        ));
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
