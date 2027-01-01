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
pub(crate) mod caller_ranges;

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

pub(crate) fn scan_plan_streaming_facts_in<
    Workers: legalized_operations::function_ranges::FunctionRanges,
>(
    legalized: &BoundExecutionPlan<'_>,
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
        legalized_operations::function_ranges::map_ranges::<Workers, _>(slabs.len(), |range| {
            let mut local_entries = Vec::new();
            let mut local_code_layout = Vec::new();
            let mut local_dispatch = false;
            let mut local_probe = false;
            let mut local_fixed_activations = false;
            for index in range {
                let body = slabs[index];
                local_fixed_activations |= body
                    .cold_foreign_calls
                    .iter()
                    .any(|call| call.binding.fixed_activation().is_some());
                for kind in &body.cold_structural {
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
                        | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                        | LegalizedScalarInstructionKind::BooleanNot { .. }
                        | LegalizedScalarInstructionKind::IntegerWiden { .. }
                        | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                        | LegalizedScalarInstructionKind::ScalarSelect { .. }
                        | LegalizedScalarInstructionKind::ScalarClassify { .. }
                        | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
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
