//! Single-function spill/split/rematerialization recovery loop.

use super::*;

pub(crate) struct SingleFunctionRecovered {
    pub(super) func_idx: usize,
    pub(super) function: std::sync::Arc<selected_instructions::SelectedFunction>,
    pub(super) liveness: std::sync::Arc<selected_instructions::FunctionLiveness>,
    pub(super) materialized: bool,
    pub(super) ranges: std::sync::Arc<selected_instructions::FunctionLiveRanges>,
    pub(super) legality: std::sync::Arc<register_homes::FunctionAllocationLegality>,
    pub(super) homes: crate::allocation::FunctionRegisterHomes,
    pub(super) recorded: Vec<PostAllocationSelectedTransformation>,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn recover_single_function(
    func_idx: usize,
    initial_program: selected_instructions::SelectedProgram,
    initial_facts: UnsealedRecoveryFacts,
    initial_failure: crate::allocation::RegisterHomeError,
    pending_pressure: Vec<crate::allocation::RegisterHomeError>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    availability: &ValidatedAllocatorAvailability,
    budget: OptimizationWorkBudget,
) -> Result<SingleFunctionRecovered, RuntimeSpillAllocationError> {
    let mut performed_spill = false;
    match recover_single_function_pass(
        func_idx,
        initial_program.clone(),
        initial_facts.clone(),
        initial_failure.clone(),
        pending_pressure.clone(),
        environment,
        availability,
        budget,
        true,
        &mut performed_spill,
    ) {
        Ok(recovered) => Ok(recovered),
        Err(RuntimeSpillAllocationError::Homes(
            crate::allocation::RegisterHomeError::NoCompatibleHome { .. },
        )) if performed_spill => {
            let mut retry_spilled = false;
            recover_single_function_pass(
                func_idx,
                initial_program,
                initial_facts,
                initial_failure.clone(),
                pending_pressure,
                environment,
                availability,
                budget,
                false,
                &mut retry_spilled,
            )
        }
        Err(error) => Err(error),
    }
}

#[allow(clippy::too_many_arguments)]
fn recover_single_function_pass(
    func_idx: usize,
    initial_program: selected_instructions::SelectedProgram,
    initial_facts: UnsealedRecoveryFacts,
    initial_failure: crate::allocation::RegisterHomeError,
    mut pending_pressure: Vec<crate::allocation::RegisterHomeError>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    availability: &ValidatedAllocatorAvailability,
    budget: OptimizationWorkBudget,
    allow_shared: bool,
    performed_spill: &mut bool,
) -> Result<SingleFunctionRecovered, RuntimeSpillAllocationError> {
    let mut home_reuse = FunctionHomeReuse::default();
    let mut recorded = Vec::new();
    let mut failure = initial_failure;
    let mut current = RuntimeSpillStepRewrite::Merged(initial_program);
    let mut analysis_source = current.clone();
    let mut current_facts = initial_facts;
    let mut batch_indices: std::collections::BTreeMap<usize, BatchFunctionIndex> =
        std::collections::BTreeMap::new();
    let mut rosters: std::collections::BTreeMap<usize, FunctionRoster> =
        std::collections::BTreeMap::new();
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
            None => crate::allocation::assignment::home_assignment::compute::compute_function(
                0,
                &legality,
                &ranges,
                environment.physical(),
                None,
            )
            .map_err(|err| {
                RuntimeSpillAllocationError::Homes(remap_home_error_function(err, func_idx))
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
    loop {
        let selected = current.selected();
        let failure_function = match &failure {
            crate::allocation::RegisterHomeError::NoCompatibleHome { function, .. }
            | crate::allocation::RegisterHomeError::NoCommonCandidate { function, .. }
            | crate::allocation::RegisterHomeError::UnresolvedEntryTransitions {
                function, ..
            } => Some(*function),
            _ => None,
        };
        if let Some(f) = failure_function
            && !batch_indices.contains_key(&f)
            && let Some(func_ranges) = current_facts.range_functions().get(f)
        {
            let func_body = selected.plan().functions.get(f);
            batch_indices.insert(f, BatchFunctionIndex::with_function(func_ranges, func_body));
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
        let roster: &mut FunctionRoster = rosters.entry(pressured).or_insert_with(|| {
            FunctionRoster::new(pressured, candidates(selected.plan(), pressured))
        });
        let trace = pressure_trace_enabled(func_idx);
        if trace {
            eprintln!("allocation for function {}: {failure:?}", func_idx);
            if let Some(body) = selected.plan().functions.get(pressured)
                && let Some(domain) = &domain
            {
                for &register in &domain.members {
                    trace_pressure_register(body, register);
                }
            }
        }
        let mut dominance = None;
        let split = admissible_split_indexed(
            domain.as_ref(),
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
        } else {
            let Some((function, register)) =
                select_roster_candidate(&failure, roster, domain.as_ref())
            else {
                if *selected.selected_plan() != *analysis_source.selected().selected_plan() {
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
                        unsealed.legality_functions(),
                        unsealed.range_functions(),
                        environment.physical(),
                    ) {
                        Ok(()) => {
                            return finish(current, unsealed, &mut home_reuse, recorded);
                        }
                        Err(error) if error.admits_runtime_recovery() => {
                            failure = error;
                            current_facts = unsealed;
                            analysis_source = current.clone();
                            pending_pressure = home_reuse.take_pressure();
                            pending_pressure.reverse();
                            pending_pressure.pop();
                            continue;
                        }
                        Err(error) => {
                            return Err(RuntimeSpillAllocationError::Homes(
                                remap_home_error_function(error, func_idx),
                            ));
                        }
                    }
                }
                break;
            };
            if trace {
                eprintln!("  trying {register:?}");
            }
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
                    let mut bounded_already = None;
                    if allow_shared && pending_pressure.is_empty() {
                        match spill_selected_runtime_value_with_crossing_status(
                            &selected,
                            function,
                            register,
                            environment,
                            budget,
                            RuntimeSpillSpanPolicy::UnitWriteCrossing,
                            dominance,
                        ) {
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
                                    probe.legality_functions(),
                                    probe.range_functions(),
                                    environment.physical(),
                                ) {
                                    Ok(()) => {
                                        let rewrite = RuntimeSpillStepRewrite::Spill(crossing);
                                        recorded.push(rewrite.transformation());
                                        return finish(rewrite, probe, &mut home_reuse, recorded);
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
                        RuntimeSpillStepRewrite::Spill(rewrite)
                    } else {
                        let spill_result = if allow_shared {
                            spill_selected_runtime_value(
                                &selected,
                                function,
                                register,
                                environment,
                                budget,
                                dominance,
                            )
                        } else {
                            spill_selected_runtime_value_with_crossing_status(
                                &selected,
                                function,
                                register,
                                environment,
                                budget,
                                RuntimeSpillSpanPolicy::PerUse,
                                dominance,
                            )
                            .map(|(rewrite, _)| rewrite)
                        };
                        match spill_result {
                            Ok(rewrite) => {
                                *performed_spill = true;
                                RuntimeSpillStepRewrite::Spill(rewrite)
                            }
                            Err(error) if inadmissible(&error) => {
                                if trace {
                                    eprintln!("  refused {register:?}: {error:?}");
                                }
                                continue;
                            }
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
            _ => None,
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
                unsealed.legality_functions(),
                unsealed.range_functions(),
                environment.physical(),
            );
            (unsealed, probe_result)
        };
        recorded.push(rewrite.transformation());
        match probe_result {
            Ok(()) => {
                return finish(rewrite, unsealed, &mut home_reuse, recorded);
            }
            Err(error) if error.admits_runtime_recovery() => {
                failure = error;
                current_facts = unsealed;
                current = rewrite;
                analysis_source = current.clone();
                pending_pressure = home_reuse.take_pressure();
                pending_pressure.reverse();
                pending_pressure.pop();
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
