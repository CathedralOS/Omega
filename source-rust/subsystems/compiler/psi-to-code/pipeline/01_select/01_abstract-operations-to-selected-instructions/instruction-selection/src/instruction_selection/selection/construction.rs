// Anchor for assembling a `SelectedInstructionPlan` from a `BoundExecutionPlan`.
// We validate the target environment and baseline constraint keys, build
// shared native geometries and foreign-scalar backing indices, lower every
// legalized scalar function into a `SelectedFunctionBundle` (in parallel via
// `worker_budget` when multiple workers and functions are available), sort the
// resulting bundles by `machine` for deterministic order, and run
// `caller_ranges::refine` to narrow closed direct-call parameter ranges before
// packaging the final `SelectedInstructionPlan`.
//
// Each worker thread constructs its own `NativeGeometries` in `map_init` so
// per-function selection runs without cross-thread contention on geometry
// caches, while `ForeignScalarBackingsIndex` is shared read-only via `Arc`.

// Scope boundary: `collect_external_entry_machines` marks the program entry,
// installation handlers, callbacks, and address-taken machines as external
// entries so `base_contracts` enforces entry integer normalization on them and
// `caller_ranges::refine` never assumes closed direct-call visibility for them.

pub(crate) use super::scalar_graph;
pub(crate) use crate::input::BoundExecutionPlan;
pub(crate) use crate::instruction_selection::selection::model::SelectedInstructionError;
pub(crate) use selected_instructions::SelectedInstructionPlan;

pub(crate) use crate::instruction_selection::selection::constraints::require_key_rows;

mod caller_ranges;

pub(super) fn build_plan(
    legalized: &BoundExecutionPlan<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<SelectedInstructionPlan, SelectedInstructionError> {
    let target = legalized.plan();
    if target.target != environment.target() {
        return Err(SelectedInstructionError::custody());
    }
    let catalog = environment.constraints();
    let constraints = &environment.selected_keys();
    require_key_rows(constraints, catalog)?;
    // Deduplicate borrowed catalog slice descriptors once so worker `map_init`
    // builds per-thread `NativeGeometries` from the unique catalog set instead
    // of rescanning every function on every thread.
    let mut unique_catalogs = Vec::new();
    for source in &target.scalar_functions {
        let entry = source.native_layout_inputs();
        let key = (
            entry.0.as_ptr() as usize,
            entry.0.len(),
            entry.1.owned_sequences.as_ptr() as usize,
            entry.1.owned_sequences.len(),
            entry.1.package_witnesses.as_ptr() as usize,
            entry.1.package_witnesses.len(),
            entry.1.execution_owners.as_ptr() as usize,
            entry.1.execution_owners.len(),
            entry.1.disable_x86_64_internal_vector128,
        );
        if unique_catalogs
            .last()
            .is_some_and(|&(prev_key, _)| prev_key == key)
        {
            continue;
        }
        unique_catalogs.push((key, entry));
    }
    if unique_catalogs.len() > 1 {
        unique_catalogs.sort_unstable_by_key(|&(key, _)| key);
        unique_catalogs.dedup_by_key(|(key, _)| *key);
    }
    let native_geometry = crate::instruction_selection::native_geometry::NativeGeometries::new(
        unique_catalogs.iter().map(|&(_, entry)| entry),
        target.target,
    )
    .map_err(|_| SelectedInstructionError::custody())?;
    let ((backings_result, call_key_index), ((dispatch, external_entries), contracts_result)) =
        if worker_budget::current_workers() > 1 && target.scalar_functions.len() >= 128 {
            worker_budget::join(
                || {
                    worker_budget::join(
                        || {
                            super::foreign_scalar_backings::ForeignScalarBackingsIndex::new(
                                target,
                                legalized.callable_invocations(),
                            )
                        },
                        || super::call_abi::key_index::CallKeyIndex::new(environment),
                    )
                },
                || {
                    worker_budget::join(
                        || scan_entry_and_dispatch_facts(legalized),
                        || {
                            selected_instructions::SelectedProgramContracts::new(
                                target.borrowed_storage_layouts.clone(),
                                target.profile,
                                std::sync::Arc::clone(&target.function_abis),
                                target.publication.clone(),
                                target.execution.clone(),
                            )
                            .map_err(SelectedInstructionError::custody_because)
                        },
                    )
                },
            )
        } else {
            (
                (
                    super::foreign_scalar_backings::ForeignScalarBackingsIndex::new(
                        target,
                        legalized.callable_invocations(),
                    ),
                    super::call_abi::key_index::CallKeyIndex::new(environment),
                ),
                (
                    scan_entry_and_dispatch_facts(legalized),
                    selected_instructions::SelectedProgramContracts::new(
                        target.borrowed_storage_layouts.clone(),
                        target.profile,
                        std::sync::Arc::clone(&target.function_abis),
                        target.publication.clone(),
                        target.execution.clone(),
                    )
                    .map_err(SelectedInstructionError::custody_because),
                ),
            )
        };
    let backings_index = backings_result?;
    let base_contracts = contracts_result?
        .with_opportunistic_vector_registers(legalized.allow_opportunistic_vector_registers)
        .with_x86_deployment_features(legalized.x86_deployment_features)
        .with_auto_vectorization(legalized.allow_auto_vectorize)
        .with_proved_value_ranges(target.proved_value_ranges.clone())
        .with_entry_exclusions(external_entries, legalized.callable_invocations());
    let mut selection = *legalized;
    let defer_loops = dispatch
        && legalized.allow_auto_vectorize
        && legalized.allow_opportunistic_vector_registers;
    selection.allow_auto_vectorize &= !defer_loops;
    let workers = worker_budget::current_workers();
    let mut bundles = if workers > 1 && target.scalar_functions.len() >= 2 {
        use worker_budget::prelude::*;
        let mut ranked: Vec<(usize, usize)> = target
            .scalar_functions
            .iter()
            .enumerate()
            .map(|(index, source)| {
                let weight: usize = source
                    .blocks
                    .iter()
                    .map(|block| block.instructions.len() + 1)
                    .sum();
                (weight, index)
            })
            .collect();
        ranked.sort_unstable_by(|left, right| {
            right.0.cmp(&left.0).then_with(|| left.1.cmp(&right.1))
        });
        let total_weight: usize = ranked.iter().map(|&(weight, _)| weight).sum();
        let batch_target = (total_weight / (workers * 16)).max(64);
        let mut batches: Vec<Vec<usize>> = Vec::new();
        let mut current_batch: Vec<usize> = Vec::new();
        let mut current_weight = 0usize;
        for (weight, index) in ranked {
            if weight >= batch_target {
                if !current_batch.is_empty() {
                    batches.push(std::mem::take(&mut current_batch));
                    current_weight = 0;
                }
                batches.push(vec![index]);
                continue;
            }
            if !current_batch.is_empty()
                && (current_weight + weight > batch_target || current_batch.len() >= 64)
            {
                batches.push(std::mem::take(&mut current_batch));
                current_weight = 0;
            }
            current_batch.push(index);
            current_weight += weight;
        }
        if !current_batch.is_empty() {
            batches.push(current_batch);
        }
        let nested = batches
            .into_par_iter()
            .with_max_len(1)
            .map_init(
                || {
                    (
                        crate::instruction_selection::native_geometry::NativeGeometries::new(
                            unique_catalogs.iter().map(|&(_, entry)| entry),
                            target.target,
                        )
                        .expect("native geometries already validated"),
                        super::view_descriptor_loads::CleanupScratch::new(),
                    )
                },
                |(geometries, cleanup_scratch), batch| {
                    let backings =
                        super::foreign_scalar_backings::ForeignScalarBackings::with_index(
                            std::sync::Arc::clone(&backings_index),
                            geometries,
                        );
                    let mut out = Vec::with_capacity(batch.len());
                    for index in batch {
                        let source = &target.scalar_functions[index];
                        let (declarations, inputs) = source.native_layout_inputs();
                        let normalize_entry_integers =
                            base_contracts.requires_entry_integer_normalization(source.machine);
                        out.push(scalar_graph::build_with_environment(
                            index,
                            source,
                            geometries
                                .get(declarations, inputs)
                                .ok_or_else(SelectedInstructionError::custody)?,
                            constraints,
                            environment,
                            &call_key_index,
                            &backings,
                            &selection,
                            None,
                            normalize_entry_integers,
                            cleanup_scratch,
                        )?);
                    }
                    Ok::<_, SelectedInstructionError>(out)
                },
            )
            .collect::<Result<Vec<_>, _>>()?;
        let mut flat = Vec::with_capacity(target.scalar_functions.len());
        for mut part in nested {
            flat.append(&mut part);
        }
        flat
    } else {
        let backings = super::foreign_scalar_backings::ForeignScalarBackings::with_index(
            std::sync::Arc::clone(&backings_index),
            &native_geometry,
        );
        let mut cleanup_scratch = super::view_descriptor_loads::CleanupScratch::new();
        target
            .scalar_functions
            .iter()
            .enumerate()
            .map(|(index, source)| {
                let (declarations, inputs) = source.native_layout_inputs();
                let normalize_entry_integers =
                    base_contracts.requires_entry_integer_normalization(source.machine);
                scalar_graph::build_with_environment(
                    index,
                    source,
                    native_geometry
                        .get(declarations, inputs)
                        .ok_or_else(SelectedInstructionError::custody)?,
                    constraints,
                    environment,
                    &call_key_index,
                    &backings,
                    &selection,
                    None,
                    normalize_entry_integers,
                    &mut cleanup_scratch,
                )
            })
            .collect::<Result<Vec<_>, _>>()?
    };
    bundles.sort_unstable_by_key(|bundle| bundle.function.machine);
    let mut entries = Vec::new();
    let mut reselect_scratch = super::view_descriptor_loads::CleanupScratch::new();
    if dispatch {
        use selected_instruction_analyses::feature_availability::compute_x86_entry_feature;
        use target::X86TargetFeature::{Avx, Avx2, Avx512Vnni, Avx512bw, Avx512f};
        let functions: Vec<_> = bundles.iter().map(|bundle| &bundle.function).collect();
        entries.resize(
            functions.len(),
            legalized.x86_deployment_features.with_implied(),
        );
        for feature in [Avx, Avx2, Avx512f, Avx512bw, Avx512Vnni] {
            let proven = compute_x86_entry_feature(&functions, &base_contracts, feature);
            for (entry, established) in entries.iter_mut().zip(proven) {
                if established {
                    *entry = entry.with(feature);
                }
            }
        }
        let backings = super::foreign_scalar_backings::ForeignScalarBackings::with_index(
            backings_index,
            &native_geometry,
        );
        // Rebuild the complete bundle before refining ranges. A different register
        // width changes scratch registers, instruction identities and projections.
        for (index, source) in target.scalar_functions.iter().enumerate() {
            let position = bundles
                .binary_search_by_key(&source.machine, |bundle| bundle.function.machine)
                .map_err(|_| SelectedInstructionError::custody())?;
            let proof = scalar_graph::WideFeatures {
                entry: entries[position],
                blocks: &bundles[position].local_wide_features,
            };
            let deployment = legalized.x86_deployment_features.with_implied();
            let needs_wide_reselect = source.blocks.iter().enumerate().any(|(source_index, block)| {
                let features = proof.at(source_index).with_implied();
                if features == deployment {
                    return false;
                }
                let newly_avx = !deployment.contains(Avx) && features.contains(Avx);
                block.instructions.iter().any(|row| {
                    scalar_graph::wide_x86_feature(&row.kind).is_some_and(|feature| {
                        !deployment.contains(feature) && features.contains(feature)
                    }) || (newly_avx
                        && (super::scalar_graph::structural::scalars::packed_int256::is_int256_op(&row.kind)
                            || super::scalar_graph::structural::scalars::packed_f32x8::is_f32x8_op(&row.kind)))
                }) || (newly_avx && !block.structural_parameters.is_empty())
            });
            if !needs_wide_reselect {
                continue;
            }
            let (declarations, inputs) = source.native_layout_inputs();
            bundles[position] = scalar_graph::build_with_environment(
                index,
                source,
                native_geometry
                    .get(declarations, inputs)
                    .ok_or_else(SelectedInstructionError::custody)?,
                constraints,
                environment,
                &call_key_index,
                &backings,
                &selection,
                Some(proof),
                base_contracts.requires_entry_integer_normalization(source.machine),
                &mut reselect_scratch,
            )?;
        }
    }
    caller_ranges::refine(&mut bundles, &base_contracts, legalized, environment);
    let mut selected_value_ranges = Vec::new();
    let mut functions = Vec::with_capacity(bundles.len());
    for bundle in bundles {
        if let Some(ranges) = bundle.transport.selected_value_ranges {
            selected_value_ranges.push((bundle.function.machine, ranges));
        }
        functions.push(bundle.function);
    }
    if defer_loops {
        let mut changed = Vec::new();
        for (function, entry) in functions.iter_mut().zip(entries) {
            let mut input = *legalized;
            input.x86_deployment_features = entry;
            let original_blocks = function.blocks.len();
            scalar_graph::vectorize_selected_loops(function, &input, constraints, environment)?;
            // A vector loop adds blocks and invalidates the old scalar range projection.
            if function.blocks.len() != original_blocks {
                changed.push(function.machine);
            }
        }
        selected_value_ranges.retain(|(machine, _)| changed.binary_search(machine).is_err());
    }
    let contracts =
        std::sync::Arc::new(base_contracts.with_selected_value_ranges(selected_value_ranges));
    Ok(SelectedInstructionPlan {
        contracts,
        psi: target.psi,
        work_schedule: target.work_schedule,
        target: target.target,
        entry: target.entry,
        functions: functions.into(),
    })
}

/// Selection also excludes installation handlers and address-taken machines
/// from the direct-call convention, and checks whether explicit AVX feature
/// probes require caller proofs before wide reselection.
fn scan_entry_and_dispatch_facts(
    legalized: &BoundExecutionPlan<'_>,
) -> (bool, Vec<semantic_vocabulary::MachineId>) {
    use legalized_operations::LegalizedScalarInstructionKind;
    let target = legalized.plan();
    let check_avx_probe = target.target.architecture == target::Architecture::X86_64;
    let mut entries = vec![target.entry];
    let installations = legalized.installations();
    if let Some(entry) = installations.installed_entry {
        entries.push(entry.machine);
    }
    for installation in &installations.installations {
        entries.push(installation.machine);
        entries.push(installation.validator);
    }
    for entry in &installations.entries {
        entries.push(entry.machine);
        entries.push(entry.callback.machine);
    }
    for &(machine, _) in &target.installation_operations {
        entries.push(machine);
    }
    let scan_function = |function: &legalized_operations::LegalizedScalarFunction| {
        let mut has_avx_probe = false;
        let mut local_entries = Vec::new();
        for block in &function.blocks {
            for instruction in &block.instructions {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                match instruction.kind {
                    LegalizedScalarInstructionKind::MachineAddress { machine }
                    | LegalizedScalarInstructionKind::EstablishNativeCodeLayout {
                        machine, ..
                    } => {
                        local_entries.push(machine);
                    }
                    LegalizedScalarInstructionKind::RegisterAccess { event, .. }
                        if check_avx_probe && !has_avx_probe =>
                    {
                        if matches!(
                            event.operation(),
                            terminal_psi::RegisterOperation::CpuFeatureProbe(
                                target::CpuFeature::X86_64(feature)
                            ) if target::X86FeatureSet::from_feature(feature)
                                .with_implied()
                                .contains(target::X86TargetFeature::Avx)
                        ) {
                            has_avx_probe = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        (has_avx_probe, local_entries)
    };
    let mut has_avx_probe = false;
    if worker_budget::current_workers() > 1 && target.scalar_functions.len() >= 2 {
        use worker_budget::prelude::*;
        let results: Vec<_> = target
            .scalar_functions
            .par_iter()
            .map(scan_function)
            .collect();
        for (found_probe, local_entries) in results {
            has_avx_probe |= found_probe;
            entries.extend(local_entries);
        }
    } else {
        for function in &target.scalar_functions {
            let (found_probe, local_entries) = scan_function(function);
            has_avx_probe |= found_probe;
            entries.extend(local_entries);
        }
    }
    (has_avx_probe, entries)
}
