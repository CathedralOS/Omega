// Selection resolves caller backing proofs before consuming any blocks. Each contiguous
// function range owns its layout resolver (which caches through RefCell)
// and recyclable CFG scratch. Join in source order before caller proofs.
// Scope boundary: `collect_external_entry_machines` marks the program entry,
// installation handlers, callbacks, and address-taken machines as external
// entries so `base_contracts` enforces entry integer normalization on them and
// `caller_ranges::resolve` never assumes closed direct-call visibility for them.

pub(crate) use super::scalar_graph;
pub(crate) use crate::input::BoundExecutionPlan;
pub(crate) use crate::instruction_selection::selection::model::SelectedInstructionError;
pub(crate) use selected_instructions::SelectedInstructionPlan;

pub(crate) use crate::instruction_selection::selection::constraints::require_key_rows;

pub(crate) mod caller_ranges;

#[cfg(feature = "test-support")]
pub(super) fn build_plan(
    legalized: &BoundExecutionPlan<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<SelectedInstructionPlan, SelectedInstructionError> {
    let mut sources = legalized
        .plan()
        .scalar_functions
        .iter()
        .map(crate::input::FunctionSource::Retained)
        .collect::<Vec<_>>();
    build_plan_with_deferral::<crate::SingleRange>(legalized, &mut sources, environment, false)
        .map(|(plan, _)| plan)
}

pub(super) fn build_plan_with_deferral<Workers: crate::FunctionRanges>(
    legalized: &BoundExecutionPlan<'_>,
    sources: &mut [crate::input::FunctionSource<'_>],
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    allow_defer_contracts: bool,
) -> Result<(SelectedInstructionPlan, scalar_graph::ContractDeferral), SelectedInstructionError> {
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
    for source in sources.iter() {
        let source = source.function();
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
        // A catalog handle shares immutable declarations. No borrowed
        // function row has to outlive its last selection pass.
        unique_catalogs.push((
            key,
            source
                .structural
                .as_ref()
                .map(|contract| contract.structural_types.clone()),
        ));
    }
    if unique_catalogs.len() > 1 {
        unique_catalogs.sort_unstable_by_key(|&(key, _)| key);
        unique_catalogs.dedup_by_key(|(key, _)| *key);
    }
    let geometry = || {
        crate::instruction_selection::native_geometry::NativeGeometries::new(
            unique_catalogs.iter().map(|(_, catalog)| {
                catalog
                    .as_ref()
                    .map_or((&[][..], Default::default()), |catalog| {
                        (catalog.as_slice(), catalog.storage_inputs())
                    })
            }),
            target.target,
        )
        .map_err(|_| SelectedInstructionError::custody())
    };
    let call_key_index = super::call_abi::key_index::CallKeyIndex::new(environment);
    let (dispatch, external_entries) = scan_entry_and_dispatch_facts(legalized, sources);
    let backings_result = super::foreign_scalar_backings::ForeignScalarBackingsIndex::new(
        target,
        sources
            .iter()
            .map(crate::input::FunctionSource::function)
            .collect(),
        legalized.callable_invocations(),
        &external_entries,
    );
    let contracts_result = selected_instructions::SelectedProgramContracts::new(
        target.borrowed_storage_layouts.clone(),
        target.profile,
        std::sync::Arc::clone(&target.function_abis),
        target.publication.clone(),
        target.execution.clone(),
    )
    .map_err(SelectedInstructionError::custody_because);
    let proofs = {
        let index = backings_result?;
        let parts = legalized_operations::function_ranges::map_ranges::<Workers, _>(
            sources.len(),
            |range| {
                let layouts = geometry()?;
                let analysis = super::foreign_scalar_backings::BackingAnalysis::with_index(
                    std::sync::Arc::clone(&index),
                    &layouts,
                );
                range
                    .map(|index| analysis.proofs(index))
                    .collect::<Result<Vec<_>, _>>()
            },
        );
        let mut proofs = Vec::with_capacity(sources.len());
        for part in parts {
            proofs.extend(part?);
        }
        proofs
    };
    let base_contracts = contracts_result?
        .with_opportunistic_vector_registers(legalized.allow_opportunistic_vector_registers)
        .with_x86_deployment_features(legalized.x86_deployment_features)
        .with_optional_microarch_profile(legalized.microarch_profile)
        .with_pgo_profile(legalized.pgo_profile.cloned().unwrap_or_default())
        .with_auto_vectorization(legalized.allow_auto_vectorize)
        .with_proved_value_ranges(target.proved_value_ranges.clone())
        .with_inlined_origins(std::sync::Arc::clone(&target.inlined_origins))
        .with_entry_exclusions(external_entries, legalized.callable_invocations());
    let mut selection = *legalized;
    let defer_loops = dispatch
        && legalized.allow_auto_vectorize
        && legalized.allow_opportunistic_vector_registers;
    let defer_contracts = scalar_graph::ContractDeferral {
        provenance: allow_defer_contracts,
        structural: allow_defer_contracts && !defer_loops,
    };
    selection.allow_auto_vectorize &= !defer_loops;
    use selected_instruction_analyses::feature_availability::{
        X86DispatchAnalysis, dispatch_entries,
    };
    let catalog = environment.constraints();
    let materialize_class = scalar_graph::row(catalog, constraints.materialize_i64)
        .map_err(|_| SelectedInstructionError::custody())?
        .operands
        .first()
        .map(|operand| operand.class)
        .ok_or_else(SelectedInstructionError::custody)?;
    let target_facts = scalar_graph::TargetSelectionFacts {
        materialize_class,
        immediate_capabilities: scalar_graph::integer_arithmetic::ImmediateCapabilities {
            architecture: environment.target().architecture,
            add_i64_immediate: catalog.constraint(constraints.add_i64_immediate).is_some(),
            subtract_i64_immediate: catalog
                .constraint(constraints.subtract_i64_immediate)
                .is_some(),
            compare_i64_immediate: catalog
                .constraint(constraints.compare_i64_immediate)
                .is_some(),
        },
        float_reg_keys: scalar_graph::ieee_float_arithmetic::NativeFloatRegKeys::resolve(
            environment.target().architecture,
            constraints,
            catalog,
        ),
    };
    let expected = caller_ranges::expected_sites(&base_contracts, legalized);
    let record = |facts: &mut caller_ranges::CallerFacts,
                  bundle: &scalar_graph::fact_transport::SelectedFunctionBundle| {
        if !expected.is_empty() {
            facts.record(bundle, &base_contracts, legalized, environment);
        }
    };
    let analysis = dispatch.then(|| X86DispatchAnalysis::new(Some(&base_contracts), None));
    let mut jobs: Vec<_> = sources.iter_mut().enumerate().collect();
    let parts = legalized_operations::function_ranges::map_chunks_mut::<Workers, _, _>(
        &mut jobs,
        |chunk| {
            let native_geometry = geometry()?;
            let mut instructions = Vec::new();
            let mut cleanup_scratch = super::view_descriptor_loads::CleanupScratch::new();
            let mut summaries = Vec::new();
            let mut callers = caller_ranges::CallerFacts::default();
            let bundles = chunk
                .iter_mut()
                .map(|(ordinal, input)| {
                    let index = *ordinal;
                    let source = input.function();
                    let backings =
                        super::foreign_scalar_backings::ForeignScalarBackings(&proofs[index]);
                    let (declarations, inputs) = source.native_layout_inputs();
                    let normalize_entry_integers =
                        base_contracts.requires_entry_integer_normalization(source.machine);
                    let bundle = scalar_graph::build(
                        index,
                        source,
                        native_geometry
                            .get(declarations, inputs)
                            .ok_or_else(SelectedInstructionError::custody)?,
                        scalar_graph::SelectionContext {
                            constraints,
                            environment,
                            call_key_index: &call_key_index,
                            backings: &backings,
                            input: &selection,
                            wide_features: None,
                            normalize_entry_integers,
                            defer_contracts,
                            target_facts,
                        },
                        &mut cleanup_scratch,
                        &mut instructions,
                    )?;
                    if let Some(analysis) = &analysis {
                        summaries.push(analysis.summarize(&bundle.function));
                    } else {
                        record(&mut callers, &bundle);
                    }
                    // Retain only blocks that could need a second width
                    // selection after the caller feature proofs arrive.
                    if !dispatch
                        || !needs_wide_reselect(source, legalized.x86_deployment_features, None)
                    {
                        input.release_blocks();
                    }
                    Ok::<_, SelectedInstructionError>(bundle)
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok::<_, SelectedInstructionError>((bundles, summaries, callers))
        },
    );
    drop(jobs);
    let mut bundles = Vec::with_capacity(sources.len());
    let mut summaries = Vec::new();
    let mut facts = Vec::new();
    for part in parts {
        let (functions, dispatch_facts, callers) = part?;
        if !dispatch {
            facts.push(callers);
        }
        bundles.extend(functions);
        summaries.extend(dispatch_facts);
    }
    bundles.sort_unstable_by_key(|bundle| bundle.function.machine);
    let mut entries = Vec::new();
    if dispatch {
        summaries.sort_unstable_by_key(|summary| summary.machine());
        entries = dispatch_entries(&summaries, &base_contracts);
        drop(summaries);
        // Feature proofs are in machine order. Reassociate the mutable slots
        // with source ordinals so failures stay in source order and replacement
        // drops the old graph immediately, even if every function changes.
        let mut inputs: Vec<_> = sources.iter_mut().enumerate().collect();
        inputs.sort_unstable_by_key(|(_, source)| source.function().machine);
        let mut jobs: Vec<_> = inputs
            .into_iter()
            .zip(bundles.iter_mut().zip(&entries))
            .collect();
        jobs.sort_unstable_by_key(|((index, _), _)| *index);
        let parts = legalized_operations::function_ranges::map_chunks_mut::<Workers, _, _>(
            &mut jobs,
            |chunk| {
                let native_geometry = geometry()?;
                let mut instructions = Vec::new();
                let mut reselect_scratch = super::view_descriptor_loads::CleanupScratch::new();
                // Rebuild the complete bundle before refining ranges. A different register
                // width changes scratch registers, instruction identities and projections.
                let mut callers = caller_ranges::CallerFacts::default();
                for ((ordinal, input), (bundle, entry)) in chunk {
                    let index = *ordinal;
                    let source = input.function();
                    let backings =
                        super::foreign_scalar_backings::ForeignScalarBackings(&proofs[index]);
                    if bundle.function.machine != source.machine {
                        return Err(SelectedInstructionError::custody());
                    }
                    let proof = scalar_graph::WideFeatures {
                        entry: **entry,
                        blocks: &bundle.local_wide_features,
                    };
                    if !needs_wide_reselect(source, legalized.x86_deployment_features, Some(&proof))
                    {
                        record(&mut callers, bundle);
                        input.release_blocks();
                        continue;
                    }
                    let (declarations, inputs) = source.native_layout_inputs();
                    let replacement = scalar_graph::build(
                        index,
                        source,
                        native_geometry
                            .get(declarations, inputs)
                            .ok_or_else(SelectedInstructionError::custody)?,
                        scalar_graph::SelectionContext {
                            constraints,
                            environment,
                            call_key_index: &call_key_index,
                            backings: &backings,
                            input: &selection,
                            wide_features: Some(proof),
                            normalize_entry_integers: base_contracts
                                .requires_entry_integer_normalization(source.machine),
                            defer_contracts,
                            target_facts,
                        },
                        &mut reselect_scratch,
                        &mut instructions,
                    )?;
                    input.release_blocks();
                    **bundle = replacement;
                    record(&mut callers, bundle);
                }
                Ok::<_, SelectedInstructionError>(callers)
            },
        );
        for part in parts {
            facts.push(part?);
        }
    }
    let updates =
        caller_ranges::resolve(&expected, facts).ok_or_else(SelectedInstructionError::custody)?;
    if defer_loops {
        let mut jobs: Vec<_> = bundles.iter_mut().zip(entries).collect();
        let parts = legalized_operations::function_ranges::map_chunks_mut::<Workers, _, _>(
            &mut jobs,
            |chunk| {
                for (bundle, entry) in chunk {
                    updates.apply(bundle);
                    let mut input = *legalized;
                    input.x86_deployment_features = *entry;
                    vectorize_deferred_loops(bundle, &input, constraints, environment)?;
                }
                Ok::<_, SelectedInstructionError>(())
            },
        );
        for part in parts {
            part?;
        }
    }
    // Move straight into the paged selected store without staging another
    // program-sized Vec of function headers.
    let mut selected_value_ranges = Vec::new();
    let functions = bundles
        .into_iter()
        .map(|mut bundle| {
            if !defer_loops {
                updates.apply(&mut bundle);
            }
            if let Some(ranges) = bundle.transport.selected_value_ranges {
                selected_value_ranges.push((bundle.function.machine, ranges));
            }
            bundle.function
        })
        .collect();
    let contracts =
        std::sync::Arc::new(base_contracts.with_selected_value_ranges(selected_value_ranges));
    Ok((
        SelectedInstructionPlan {
            contracts,
            psi: target.psi,
            work_schedule: target.work_schedule,
            target: target.target,
            entry: target.entry,
            functions,
        },
        defer_contracts,
    ))
}

/// Deferred selection has already projected scalar and caller facts by the
/// time dispatch proves which vector widths are available.
pub(crate) fn vectorize_deferred_loops(
    bundle: &mut scalar_graph::fact_transport::SelectedFunctionBundle,
    input: &BoundExecutionPlan<'_>,
    constraints: &selected_instructions::SelectedConstraintKeys,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<(), SelectedInstructionError> {
    let function = &mut bundle.function;
    let original_blocks = function.blocks.len();
    scalar_graph::vectorize_selected_loops(function, input, constraints, environment, None)?;
    if function.blocks.len() != original_blocks
        && let Some(ranges) = &mut bundle.transport.selected_value_ranges
    {
        std::sync::Arc::make_mut(ranges).after_loop_vectorization(function, original_blocks);
    }
    Ok(())
}

/// Before dispatch entries are known, consider every feature possible.
/// Once proved, test the same instruction and parameter requirements
/// against the exact availability at each block.
fn block_needs_wide_reselect<'a>(
    structural_parameters_empty: bool,
    kinds: impl Iterator<Item = &'a legalized_operations::LegalizedScalarInstructionKind>,
    deployment: target::X86FeatureSet,
    available: Option<target::X86FeatureSet>,
) -> bool {
    use super::scalar_graph::structural::scalars::{packed_f32x8, packed_int256};
    use target::X86TargetFeature::Avx;
    let gained = |feature| {
        !deployment.contains(feature) && available.is_none_or(|features| features.contains(feature))
    };
    let newly_avx = gained(Avx);
    (newly_avx && !structural_parameters_empty)
        || kinds.into_iter().any(|kind| {
            scalar_graph::wide_x86_feature(kind).is_some_and(gained)
                || (newly_avx
                    && (packed_int256::is_int256_op(kind) || packed_f32x8::is_f32x8_op(kind)))
        })
}

pub(crate) fn needs_wide_reselect(
    source: &legalized_operations::LegalizedScalarFunction,
    deployment: target::X86FeatureSet,
    proof: Option<&scalar_graph::WideFeatures<'_>>,
) -> bool {
    let deployment = deployment.with_implied();
    source.blocks.iter().enumerate().any(|(index, block)| {
        let available = proof.map(|proof| proof.at(index).with_implied());
        block_needs_wide_reselect(
            block.structural_parameters.is_empty(),
            block.instructions.iter().map(|row| &row.kind),
            deployment,
            available,
        )
    })
}

pub(crate) fn needs_wide_reselect_slab(
    slab: &legalized_operations::LegalizedSlab,
    deployment: target::X86FeatureSet,
    proof: Option<&scalar_graph::WideFeatures<'_>>,
) -> bool {
    let deployment = deployment.with_implied();
    slab.header()
        .blocks
        .iter()
        .enumerate()
        .any(|(index, block)| {
            let available = proof.map(|proof| proof.at(index).with_implied());
            block_needs_wide_reselect(
                block.structural_parameters.is_empty(),
                slab.block_ops(index)
                    .iter()
                    .filter_map(|row| slab.structural(row)),
                deployment,
                available,
            )
        })
}

pub(crate) struct PlanStreamingFacts {
    pub(crate) dispatch: bool,
    pub(crate) has_any_x86_probe: bool,
    pub(crate) has_fixed_activations: bool,
    pub(crate) external_entries: Vec<semantic_vocabulary::MachineId>,
    pub(crate) code_layout_machines: Vec<semantic_vocabulary::MachineId>,
}

pub(crate) fn scan_plan_streaming_facts(
    legalized: &BoundExecutionPlan<'_>,
    sources: &[&legalized_operations::LegalizedScalarFunction],
) -> PlanStreamingFacts {
    scan_plan_streaming_facts_in::<legalized_operations::function_ranges::SingleRange>(
        legalized,
        sources,
        &[],
    )
}

pub(crate) fn scan_plan_streaming_facts_in<
    Workers: legalized_operations::function_ranges::FunctionRanges,
>(
    legalized: &BoundExecutionPlan<'_>,
    sources: &[&legalized_operations::LegalizedScalarFunction],
    slabs: &[&legalized_operations::LegalizedSlab],
) -> PlanStreamingFacts {
    use legalized_operations::LegalizedScalarInstructionKind;
    let target = legalized.plan();
    let check_x86_probe = target.target.architecture == target::Architecture::X86_64;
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
    let parts =
        legalized_operations::function_ranges::map_ranges::<Workers, _>(sources.len(), |range| {
            let mut local_entries = Vec::new();
            let mut local_code_layout = Vec::new();
            let mut local_dispatch = false;
            let mut local_probe = false;
            let mut local_fixed_activations = false;
            for index in range {
                let function = sources[index];
                let slab = slabs.get(index);
                if let Some(body) = slab {
                    local_fixed_activations |= body
                        .cold_foreign_calls
                        .iter()
                        .any(|call| call.binding.fixed_activation().is_some());
                }
                for kind in function
                    .instructions()
                    .map(|row| &row.kind)
                    .chain(slab.into_iter().flat_map(|body| &body.cold_structural))
                {
                    match kind {
                        // MachineAddress reads the entry from the same native layout
                        // record. Both queries need instruction spans after streaming.
                        LegalizedScalarInstructionKind::MachineAddress { machine }
                        | LegalizedScalarInstructionKind::EstablishNativeCodeLayout {
                            machine,
                            ..
                        } => {
                            local_entries.push(*machine);
                            local_code_layout.push(*machine);
                        }
                        LegalizedScalarInstructionKind::NormalizedForeignCall(call)
                            if !local_fixed_activations =>
                        {
                            if call.binding.fixed_activation().is_some() {
                                local_fixed_activations = true;
                            }
                        }
                        LegalizedScalarInstructionKind::RegisterAccess { event, .. } => {
                            if let terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite {
                                target,
                                ..
                            } = event
                            {
                                local_entries.push(*target);
                                local_code_layout.push(*target);
                            }
                            if check_x86_probe
                                && !local_dispatch
                                && let terminal_psi::RegisterOperation::CpuFeatureProbe(
                                    target::CpuFeature::X86_64(feature),
                                ) = event.operation()
                            {
                                local_probe = true;
                                if target::X86FeatureSet::from_feature(feature)
                                    .with_implied()
                                    .contains(target::X86TargetFeature::Avx)
                                {
                                    local_dispatch = true;
                                }
                            }
                        }
                        LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                        | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                        | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                        | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                        | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                        | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                        | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                        | LegalizedScalarInstructionKind::CoreResidentStore { .. }
                        | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                        | LegalizedScalarInstructionKind::CoreResidentProject { .. }
                        | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                        | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                        | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                        | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                        | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                        | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                        | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                        | LegalizedScalarInstructionKind::FxState { .. }
                        | LegalizedScalarInstructionKind::PortWrite { .. }
                        | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                        | LegalizedScalarInstructionKind::AtomicFence { .. }
                        | LegalizedScalarInstructionKind::SelectMachine { .. }
                        | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                        | LegalizedScalarInstructionKind::AtomicAccess { .. }
                        | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                        | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                        | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                        | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                            ..
                        }
                        | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                        | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                        | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                        | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                        | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                        | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                        | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                        | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                        | LegalizedScalarInstructionKind::EstablishRecord { .. }
                        | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                        | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                        | LegalizedScalarInstructionKind::EstablishCase { .. }
                        | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                        | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                        | LegalizedScalarInstructionKind::BorrowAt { .. }
                        | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                        | LegalizedScalarInstructionKind::EstablishReference { .. }
                        | LegalizedScalarInstructionKind::ReleaseReference { .. }
                        | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                        | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                        | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                        | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
                            ..
                        }
                        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                            ..
                        }
                        | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore {
                            ..
                        }
                        | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                            ..
                        }
                        | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                        | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                        | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                        | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                        | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                        | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                        | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                        | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                        | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                        | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                        | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                        | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
                        | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                        | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                        | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                        | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                        | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                        | LegalizedScalarInstructionKind::EstablishElementView { .. }
                        | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                        | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
                        | LegalizedScalarInstructionKind::ElementViewRead { .. }
                        | LegalizedScalarInstructionKind::ElementViewLength { .. }
                        | LegalizedScalarInstructionKind::Constant(_)
                        | LegalizedScalarInstructionKind::BooleanNot { .. }
                        | LegalizedScalarInstructionKind::IntegerWiden { .. }
                        | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                        | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                        | LegalizedScalarInstructionKind::Call(_)
                        | LegalizedScalarInstructionKind::BoundarySettlement(_)
                        | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                        | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                        | LegalizedScalarInstructionKind::TrappingBinary { .. }
                        | LegalizedScalarInstructionKind::TrappingConvert { .. }
                        | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                        | LegalizedScalarInstructionKind::WrappingDivide { .. }
                        | LegalizedScalarInstructionKind::WrappingAdd { .. }
                        | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                        | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                        | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                        | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                        | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                        | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                        | LegalizedScalarInstructionKind::ExactBinary { .. }
                        | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                        | LegalizedScalarInstructionKind::BitwiseOr { .. }
                        | LegalizedScalarInstructionKind::BitwiseXor { .. }
                        | LegalizedScalarInstructionKind::BitwiseNot { .. }
                        | LegalizedScalarInstructionKind::BitOp { .. }
                        | LegalizedScalarInstructionKind::Compare { .. } => {}
                    }
                }
            }
            (
                local_dispatch,
                local_probe,
                local_fixed_activations,
                local_entries,
                local_code_layout,
            )
        });
    let mut dispatch = false;
    let mut has_any_x86_probe = false;
    let mut has_fixed_activations = false;
    let mut code_layout_machines = Vec::new();
    for (local_dispatch, local_probe, local_fixed, local_entries, local_code_layout) in parts {
        dispatch |= local_dispatch;
        has_any_x86_probe |= local_probe;
        has_fixed_activations |= local_fixed;
        entries.extend(local_entries);
        code_layout_machines.extend(local_code_layout);
    }
    if code_layout_machines.len() > 1 {
        code_layout_machines.sort_unstable();
        code_layout_machines.dedup();
    }
    PlanStreamingFacts {
        dispatch,
        has_any_x86_probe,
        has_fixed_activations,
        external_entries: entries,
        code_layout_machines,
    }
}

/// Selection also excludes installation handlers and address-taken machines
/// from the direct-call convention, and checks whether explicit AVX feature
/// probes require caller proofs before wide reselection.
fn scan_entry_and_dispatch_facts(
    legalized: &BoundExecutionPlan<'_>,
    sources: &[crate::input::FunctionSource<'_>],
) -> (bool, Vec<semantic_vocabulary::MachineId>) {
    let functions: Vec<_> = sources
        .iter()
        .map(crate::input::FunctionSource::function)
        .collect();
    let facts = scan_plan_streaming_facts(legalized, &functions);
    (facts.dispatch, facts.external_entries)
}
