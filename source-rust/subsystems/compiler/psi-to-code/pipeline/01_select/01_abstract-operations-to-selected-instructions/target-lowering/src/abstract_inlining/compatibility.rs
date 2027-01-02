// Soundness and call-site structural/cleanup compatibility checks for abstract inlining.

use super::*;

fn structural_type_contains_borrowed_storage(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    identity: StructuralTypeId,
    visited: &mut Vec<StructuralTypeId>,
) -> bool {
    if visited.contains(&identity) {
        return false;
    }
    visited.push(identity);
    let Some(declaration) =
        terminal_semantics::StructuralDeclarations::find_declaration(&type_index, identity)
    else {
        return true;
    };
    match &declaration.shape {
        StructuralTypeShape::ElementView { .. } | StructuralTypeShape::Reference { .. } => true,
        StructuralTypeShape::ByteSequence(carrier) => !matches!(
            carrier,
            terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
        ),
        StructuralTypeShape::FixedArray { element, .. } => {
            structural_type_contains_borrowed_storage(type_index, *element, visited)
        }
        shape @ StructuralTypeShape::Opaque
        | shape @ StructuralTypeShape::BorrowingOpaque { .. }
        | shape @ StructuralTypeShape::PrimitiveScalar(_)
        | shape @ StructuralTypeShape::Record { .. }
        | shape @ StructuralTypeShape::Sum { .. }
        | shape @ StructuralTypeShape::Mixed { .. }
        | shape @ StructuralTypeShape::TargetSum { .. }
        | shape @ StructuralTypeShape::AtomicCell(_)
        | shape @ StructuralTypeShape::TypeParameter => shape
            .direct_fields()
            .into_iter()
            .flatten()
            .chain(
                shape
                    .sum_cases()
                    .into_iter()
                    .flatten()
                    .flat_map(|case| &case.fields),
            )
            .any(|field| {
                field.field_type.as_structural().is_some_and(|child| {
                    structural_type_contains_borrowed_storage(type_index, child, visited)
                }) || field
                    .field_type
                    .byte_sequence_carrier()
                    .is_some_and(|carrier| {
                        !matches!(
                            carrier,
                            terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                        )
                    })
            }),
    }
}

pub(super) fn resident_slice_access(
    execution: terminal_psi::CheckedBoundaryExecution,
) -> Option<StructuralAccess> {
    use terminal_psi::CheckedBoundaryExecution::CoreResident;
    if let CoreResident(CoreResidentOperation::BorrowSlice) = execution {
        Some(StructuralAccess::SharedBorrow)
    } else if let CoreResident(CoreResidentOperation::BorrowSliceMut) = execution {
        Some(StructuralAccess::MutableBorrow)
    } else {
        None
    }
}

pub(super) fn callee_is_sound_to_inline(
    callee: &AbstractFunction,
    lowering_facts: Option<&AdmittedLoweringFacts>,
    slice_borrows: &DenseIdMap<BoundaryMachineId, StructuralAccess>,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
) -> bool {
    if !callee
        .blocks
        .iter()
        .find(|block| block.block == callee.entry)
        .is_some_and(|entry| entry.parameters.is_empty() && entry.structural_parameters.is_empty())
    {
        return false;
    }
    if lowering_facts.is_some_and(|facts| facts.assembly_hardware_entry(callee.machine).is_some()) {
        return false;
    }
    if !callee.entry_claims.is_empty() || !callee.block_entry_claims.is_empty() {
        return false;
    }
    if callee.blocks.is_empty() || !callee_has_normal_return(callee) {
        return false;
    }
    for block in &callee.blocks {
        for operation in &block.operations {
            match operation {
                AbstractOperation::BoundaryCall {
                    boundary,
                    suspension_crossing,
                    result,
                    structural_arguments,
                    completion_claim_sources,
                    completion_receipts,
                    ..
                } => {
                    let (Some(&access), AbstractBoundaryResult::Structural(result), [custody]) = (
                        slice_borrows.get(boundary),
                        result,
                        structural_arguments.as_slice(),
                    ) else {
                        return false;
                    };
                    if suspension_crossing.is_some()
                        || !completion_claim_sources.is_empty()
                        || !completion_receipts.is_empty()
                        || !result.claims.is_empty()
                        || custody.access != access
                        || terminal_semantics::StructuralDeclarations::find_declaration(
                            &type_index,
                            result.structural_type,
                        )
                        .and_then(|declaration| declaration.shape.native_slice_access())
                            != Some(access)
                    {
                        return false;
                    }
                }
                AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::PrivilegeExit { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. } => return false,

                // Single references require native roots keyed to the original
                // machine and operation. Counted slices instead establish a live
                // view from the remapped address and count in the caller.
                AbstractOperation::BorrowAt {
                    element_count: None,
                    ..
                } => return false,
                AbstractOperation::BorrowAt {
                    result,
                    element_count: Some(_),
                    ..
                } => {
                    if terminal_semantics::StructuralDeclarations::find_declaration(
                        &type_index,
                        result.structural_type,
                    )
                    .and_then(|declaration| declaration.shape.native_slice_access())
                    .is_none()
                    {
                        return false;
                    }
                }

                AbstractOperation::RegisterAccess { event, .. } => match event {
                    RegisterAccessEvent::ModelSpecificEntryWrite { .. }
                    | RegisterAccessEvent::ProcessorHalt
                    | RegisterAccessEvent::SwapGsBase
                    | RegisterAccessEvent::SoftwareInterrupt { .. }
                    | RegisterAccessEvent::InterruptControl { .. }
                    | RegisterAccessEvent::Read { .. }
                    | RegisterAccessEvent::Write { .. }
                    | RegisterAccessEvent::PortRead { .. }
                    | RegisterAccessEvent::PortWrite { .. }
                    | RegisterAccessEvent::PortRead16 { .. }
                    | RegisterAccessEvent::PortWrite16 { .. }
                    | RegisterAccessEvent::PortRead32 { .. }
                    | RegisterAccessEvent::PortWrite32 { .. }
                    | RegisterAccessEvent::ModelSpecificRead { .. }
                    | RegisterAccessEvent::ModelSpecificWrite { .. }
                    | RegisterAccessEvent::Aarch64ReadDit
                    | RegisterAccessEvent::Aarch64EnableDit
                    | RegisterAccessEvent::Aarch64RestoreDit { .. }
                    | RegisterAccessEvent::Aarch64SpeculationBarrier => return false,
                    RegisterAccessEvent::CpuPause
                    | RegisterAccessEvent::CpuNop
                    | RegisterAccessEvent::PrefetchRead { .. }
                    | RegisterAccessEvent::MemoryFence { .. }
                    | RegisterAccessEvent::CpuFeatureProbe(_)
                    | RegisterAccessEvent::TimeStampCounterRead => {}
                },

                AbstractOperation::CallStructural {
                    psi_operation,
                    callee: call_target,
                    suspension_crossing,
                    opening,
                    claim_transfers,
                    result,
                    ..
                } => {
                    if suspension_crossing.is_some()
                        || opening.is_some()
                        || !claim_transfers.is_empty()
                    {
                        return false;
                    }
                    if let AbstractStructuralCallResult::Structural { result, .. } = result {
                        if call_target.machine().is_none()
                            || structural_type_contains_borrowed_storage(
                                type_index,
                                result.structural_type,
                                &mut Vec::new(),
                            )
                        {
                            return false;
                        }
                        let (origin_machine, origin_operation) = callee
                            .inlined_origins
                            .resolve_operation(callee.machine, *psi_operation);
                        if lowering_facts.is_some_and(|facts| {
                            facts
                                .call_origins_by_operation(origin_machine, origin_operation)
                                .is_some_and(|origins| !origins.is_empty())
                        }) {
                            return false;
                        }
                    }
                }
                AbstractOperation::InvokeNoNormal {
                    claim_transfers, ..
                } => {
                    if !claim_transfers.is_empty() {
                        return false;
                    }
                }
                AbstractOperation::Crash {
                    frontier_lower_bound,
                    ..
                } => {
                    if !frontier_lower_bound.is_empty() {
                        return false;
                    }
                }
                AbstractOperation::Jump {
                    cleanup_actions, ..
                }
                | AbstractOperation::Return {
                    cleanup_actions, ..
                }
                | AbstractOperation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    if cleanup_has_invoke_owned(cleanup_actions) {
                        return false;
                    }
                }
                AbstractOperation::ReturnStructural {
                    returned_claims,
                    cleanup_actions,
                    ..
                } => {
                    if !returned_claims.is_empty() || cleanup_has_invoke_owned(cleanup_actions) {
                        return false;
                    }
                }
                AbstractOperation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    if cleanup_has_invoke_owned(&when_true.cleanup_actions)
                        || cleanup_has_invoke_owned(&when_false.cleanup_actions)
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralCase { cases, .. } => {
                    if cases
                        .iter()
                        .any(|case| cleanup_has_invoke_owned(&case.cleanup_actions))
                    {
                        return false;
                    }
                }
                AbstractOperation::ReleaseReference { path, .. } => {
                    // Entry seeds descriptors for every possible payload. After
                    // substitution a constructor (or a copy of it) supplies only
                    // the active case, but the splice retains every case edge.
                    // Keep the call until we can prove the released path is live
                    // on each retained edge, including through nested inlining.
                    if path
                        .iter()
                        .any(|segment| matches!(segment, StructuralPathSegment::Case(_)))
                    {
                        return false;
                    }
                }
                AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ObserveStorageLocation { .. }
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishStructuralArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::ByteSequenceStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::EstablishElementView { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::MoveStructuralField { .. }
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | AbstractOperation::PackedIntegerUnary { .. }
                | AbstractOperation::PackedIntegerBinary { .. }
                | AbstractOperation::PackedIntegerTernary { .. }
                | AbstractOperation::PackedFloatUnary { .. }
                | AbstractOperation::PackedFloatBinary { .. }
                | AbstractOperation::PackedFloatTernary { .. } => {}
                AbstractOperation::StructuralLeafCopy {
                    package_storage_type: Some(_),
                    ..
                } => return false,
                AbstractOperation::StructuralLeafCopy {
                    package_storage_type: None,
                    ..
                }
                | AbstractOperation::StoreStructuralField { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::EstablishCase { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::EstablishRecord { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::EliminateEmpty { .. } => {}
            }
        }
    }
    true
}

/// Returns a per-block mask of dedicated single-predecessor branch arms of an
/// in-function `CpuFeatureProbe` conditional (`cpu_supports(...)`). Inlining
/// calls out of those arms into the baseline dispatcher would leak
/// feature-specialized code (`shlx`/`ymm`/`zmm`) into the dispatcher and break
/// inter-procedural entry feature proofs on the guarded callees.
#[cfg(test)]
pub(super) fn collect_feature_probe_branch_blocks(caller: &AbstractFunction) -> Option<Vec<bool>> {
    let mut block_pos = arena::DirectProbeTable::new();
    collect_feature_probe_branch_blocks_with_scratch(caller, &mut block_pos).1
}

pub(super) fn collect_feature_probe_branch_blocks_with_scratch(
    caller: &AbstractFunction,
    block_index_by_id: &mut arena::DirectProbeTable<FastId, u32>,
) -> (bool, Option<Vec<bool>>) {
    let mut probe_values: Vec<ValueId> = Vec::new();
    for block in &caller.blocks {
        for operation in &block.operations {
            if let AbstractOperation::RegisterAccess {
                event: RegisterAccessEvent::CpuFeatureProbe(_),
                result: Some(result),
                ..
            } = operation
            {
                probe_values.push(result.value);
            } else if let AbstractOperation::BooleanNot {
                operand, result, ..
            } = operation
                && !probe_values.is_empty()
                && probe_values.contains(operand)
            {
                probe_values.push(*result);
            }
        }
    }
    if probe_values.is_empty() {
        return (false, None);
    }
    block_index_by_id.clear();
    for (block_index, block) in caller.blocks.iter().enumerate() {
        block_index_by_id.insert(FastId(block.block.get()), block_index as u32);
    }
    let mut in_degree = vec![0u32; caller.blocks.len()];
    let mut targets = Vec::new();
    for block in &caller.blocks {
        targets.clear();
        block_successor_targets(block, &mut targets);
        for target_id in &targets {
            if let Some(target_idx) = block_index_by_id.get(FastId(target_id.get())) {
                let idx = target_idx as usize;
                in_degree[idx] = in_degree[idx].saturating_add(1);
            }
        }
    }
    let mut guarded = vec![false; caller.blocks.len()];
    let mut any_guarded = false;
    for block in &caller.blocks {
        if let Some(AbstractOperation::Conditional {
            condition,
            when_true,
            when_false,
            ..
        }) = block.operations.last()
            && probe_values.contains(condition)
        {
            for target_id in [when_true.target, when_false.target] {
                if let Some(target_idx) = block_index_by_id.get(FastId(target_id.get())) {
                    let idx = target_idx as usize;
                    if target_id != caller.entry && in_degree[idx] == 1 {
                        guarded[idx] = true;
                        any_guarded = true;
                    }
                }
            }
        }
    }
    (true, any_guarded.then_some(guarded))
}

#[derive(Clone, Copy)]
pub(super) struct InlineSearchContext<'a> {
    pub(super) completed: &'a [std::sync::OnceLock<CompletedInline>],
    pub(super) caller_idx: usize,
    pub(super) machine_index: &'a DenseIdMap<MachineId, usize>,
    pub(super) is_cyclic: &'a [bool],
    pub(super) call_site_counts: &'a [usize],
    pub(super) excluded_machines: &'a DenseIdMap<MachineId, ()>,
    pub(super) lowering_facts: &'a AdmittedLoweringFacts,
    pub(super) slice_borrows: &'a DenseIdMap<BoundaryMachineId, StructuralAccess>,
    pub(super) structural_types: &'a [StructuralTypeDeclaration],
    pub(super) type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
    pub(super) layouts: &'a StructuralLayouts<'a>,
    pub(super) mode: InlineMode,
    pub(super) pgo_profile: &'a optimization_core::PgoProfile,
}

#[derive(Clone, Copy)]
pub(super) struct CallerScanState {
    pub(super) caller_ops: usize,
    pub(super) caller_local_bytes: u64,
    pub(super) start_block: usize,
    pub(super) start_op: usize,
}

pub(super) struct InlineSite {
    pub(super) block_index: usize,
    pub(super) operation_index: usize,
    pub(super) callee_index: usize,
    pub(super) local_bytes: u64,
    pub(super) copies: BorrowCopies,
}

pub(super) fn caller_forbids_secret_inlining(
    caller: &AbstractFunction,
    lowering_facts: Option<&AdmittedLoweringFacts>,
    slice_borrows: &DenseIdMap<BoundaryMachineId, StructuralAccess>,
) -> bool {
    if lowering_facts.is_some_and(|facts| facts.assembly_hardware_entry(caller.machine).is_some()) {
        return true;
    }
    for block in &caller.blocks {
        for operation in &block.operations {
            match operation {
                AbstractOperation::BoundaryCall {
                    boundary,
                    suspension_crossing,
                    ..
                } => {
                    if suspension_crossing.is_some() || !slice_borrows.contains_key(boundary) {
                        return true;
                    }
                }
                AbstractOperation::CallStructural {
                    suspension_crossing,
                    opening,
                    ..
                } => {
                    if suspension_crossing.is_some() || opening.is_some() {
                        return true;
                    }
                }
                AbstractOperation::RegisterAccess { event, .. } => match event {
                    RegisterAccessEvent::Aarch64ReadDit
                    | RegisterAccessEvent::Aarch64EnableDit
                    | RegisterAccessEvent::Aarch64RestoreDit { .. }
                    | RegisterAccessEvent::Aarch64SpeculationBarrier => return true,
                    RegisterAccessEvent::ModelSpecificEntryWrite { .. }
                    | RegisterAccessEvent::ProcessorHalt
                    | RegisterAccessEvent::SwapGsBase
                    | RegisterAccessEvent::SoftwareInterrupt { .. }
                    | RegisterAccessEvent::InterruptControl { .. }
                    | RegisterAccessEvent::Read { .. }
                    | RegisterAccessEvent::Write { .. }
                    | RegisterAccessEvent::PortRead { .. }
                    | RegisterAccessEvent::PortWrite { .. }
                    | RegisterAccessEvent::PortRead16 { .. }
                    | RegisterAccessEvent::PortWrite16 { .. }
                    | RegisterAccessEvent::PortRead32 { .. }
                    | RegisterAccessEvent::PortWrite32 { .. }
                    | RegisterAccessEvent::ModelSpecificRead { .. }
                    | RegisterAccessEvent::ModelSpecificWrite { .. }
                    | RegisterAccessEvent::CpuPause
                    | RegisterAccessEvent::CpuNop
                    | RegisterAccessEvent::PrefetchRead { .. }
                    | RegisterAccessEvent::MemoryFence { .. }
                    | RegisterAccessEvent::CpuFeatureProbe(_)
                    | RegisterAccessEvent::TimeStampCounterRead => {}
                },
                AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::PrivilegeExit { .. }
                | AbstractOperation::InvokeNoNormal { .. } => return true,
                AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ObserveStorageLocation { .. }
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishStructuralArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::ByteSequenceStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::EstablishElementView { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::MoveStructuralField { .. }
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | AbstractOperation::PackedIntegerUnary { .. }
                | AbstractOperation::PackedIntegerBinary { .. }
                | AbstractOperation::PackedFloatUnary { .. }
                | AbstractOperation::PackedFloatBinary { .. }
                | AbstractOperation::PackedIntegerTernary { .. }
                | AbstractOperation::PackedFloatTernary { .. }
                | AbstractOperation::StructuralLeafCopy { .. }
                | AbstractOperation::StoreStructuralField { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::EstablishCase { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::EstablishRecord { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::Jump { .. }
                | AbstractOperation::Conditional { .. }
                | AbstractOperation::StructuralCase { .. }
                | AbstractOperation::Return { .. }
                | AbstractOperation::ReturnUnit { .. }
                | AbstractOperation::ReturnStructural { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::Crash { .. } => {}
            }
        }
    }
    false
}

pub(super) fn find_next_inline_site(
    caller: &AbstractFunction,
    context: InlineSearchContext<'_>,
    scan: CallerScanState,
    scratch: &mut InlineScratch,
    analysis_cache: &mut CallerInlineAnalysisCache,
) -> Option<InlineSite> {
    let InlineSearchContext {
        completed,
        caller_idx,
        machine_index,
        is_cyclic,
        call_site_counts,
        excluded_machines,
        lowering_facts,
        slice_borrows,
        structural_types,
        type_index,
        layouts,
        mode,
        pgo_profile,
    } = context;
    let CallerScanState {
        caller_ops,
        caller_local_bytes,
        start_block,
        start_op,
    } = scan;
    let mut caller_forbids_secret: Option<bool> = None;
    for (block_index, block) in caller.blocks.iter().enumerate().skip(start_block) {
        let first_op = if block_index == start_block {
            start_op
        } else {
            0
        };
        let mut block_probe_checked = false;
        let mut block_hotness_cached: Option<CallSiteHotness> = None;
        for (op_idx, operation) in block.operations.iter().enumerate().skip(first_op) {
            let (callee_machine, scalar_args, structural_args, call_result_multiplicity) =
                match operation {
                    AbstractOperation::CallStructural {
                        suspension_crossing: None,
                        callee: AbstractCallTarget::Machine(callee),
                        opening: None,
                        arguments,
                        structural_arguments,
                        claim_transfers,
                        result,
                        ..
                    } if claim_transfers.is_empty() => {
                        let res_mult = match result {
                            AbstractStructuralCallResult::Structural { result, .. } => {
                                Some(result.multiplicity)
                            }
                            AbstractStructuralCallResult::Unit
                            | AbstractStructuralCallResult::Scalar(_) => None,
                        };
                        (
                            *callee,
                            arguments.as_slice(),
                            structural_arguments.as_slice(),
                            res_mult,
                        )
                    }
                    AbstractOperation::EstablishActivationClaim { .. }
                    | AbstractOperation::ReleaseActivationClaim { .. }
                    | AbstractOperation::SplitActivationClaim { .. }
                    | AbstractOperation::MergeActivationClaim { .. }
                    | AbstractOperation::EstablishNativeCodeLayout { .. }
                    | AbstractOperation::MachineAddress { .. }
                    | AbstractOperation::ActivateTaskRegister { .. }
                    | AbstractOperation::ReloadSegmentDescriptors { .. }
                    | AbstractOperation::ReadSegmentSelector { .. }
                    | AbstractOperation::ReadTaskRegister { .. }
                    | AbstractOperation::GlobalDescriptorTable { .. }
                    | AbstractOperation::FxState { .. }
                    | AbstractOperation::ObserveStorageLocation { .. }
                    | AbstractOperation::EstablishScalarArray { .. }
                    | AbstractOperation::EstablishStructuralArray { .. }
                    | AbstractOperation::EstablishPrimitiveLocal { .. }
                    | AbstractOperation::PrimitiveLocalStore { .. }
                    | AbstractOperation::PrimitiveScalarRead { .. }
                    | AbstractOperation::StructuralCaseMembership { .. }
                    | AbstractOperation::ByteSequenceSubslice { .. }
                    | AbstractOperation::ByteSequenceRead { .. }
                    | AbstractOperation::ByteSequencePredicate { .. }
                    | AbstractOperation::ByteSequenceEqual { .. }
                    | AbstractOperation::ByteSequenceWrite { .. }
                    | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                    | AbstractOperation::ByteSequenceStore { .. }
                    | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                    | AbstractOperation::StructuralByteViewFieldStore { .. }
                    | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                    | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                    | AbstractOperation::ByteSequenceLength { .. }
                    | AbstractOperation::EstablishElementView { .. }
                    | AbstractOperation::ElementViewLength { .. }
                    | AbstractOperation::ElementViewRead { .. }
                    | AbstractOperation::ElementViewWrite { .. }
                    | AbstractOperation::ElementViewSubslice { .. }
                    | AbstractOperation::ElementViewFixedArray { .. }
                    | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                    | AbstractOperation::StructuralScalarFieldStore { .. }
                    | AbstractOperation::MoveStructuralField { .. }
                    | AbstractOperation::MoveStructuralValue { .. }
                    | AbstractOperation::DecomposeStructuralValue { .. }
                    | AbstractOperation::TransformContent { .. }
                    | AbstractOperation::PackedIntegerUnary { .. }
                    | AbstractOperation::PackedIntegerBinary { .. }
                    | AbstractOperation::PackedFloatUnary { .. }
                    | AbstractOperation::PackedFloatBinary { .. }
                    | AbstractOperation::PackedIntegerTernary { .. }
                    | AbstractOperation::PackedFloatTernary { .. }
                    | AbstractOperation::StructuralLeafCopy { .. }
                    | AbstractOperation::StoreStructuralField { .. }
                    | AbstractOperation::AtomicEvent { .. }
                    | AbstractOperation::EstablishCase { .. }
                    | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                    | AbstractOperation::EstablishByteSequenceLiteral { .. }
                    | AbstractOperation::EstablishTrivialAffineLocal { .. }
                    | AbstractOperation::EstablishZeroedStructural { .. }
                    | AbstractOperation::EstablishStructuralLocal { .. }
                    | AbstractOperation::EstablishRecord { .. }
                    | AbstractOperation::CallStructural { .. }
                    | AbstractOperation::SelectMachine { .. }
                    | AbstractOperation::BoundaryCall { .. }
                    | AbstractOperation::PortWrite { .. }
                    | AbstractOperation::RegisterAccess { .. }
                    | AbstractOperation::IntegerConstant { .. }
                    | AbstractOperation::WideIntegerConstant { .. }
                    | AbstractOperation::IeeeFloatConstant { .. }
                    | AbstractOperation::FloatResultPolicy { .. }
                    | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | AbstractOperation::IeeeFloatCompare { .. }
                    | AbstractOperation::BooleanConstant { .. }
                    | AbstractOperation::StructuralScalarFieldRead { .. }
                    | AbstractOperation::BooleanNot { .. }
                    | AbstractOperation::BooleanEqual { .. }
                    | AbstractOperation::IntegerEqual { .. }
                    | AbstractOperation::IntegerLessThan { .. }
                    | AbstractOperation::IntegerLessOrEqual { .. }
                    | AbstractOperation::IntegerBitwiseNot { .. }
                    | AbstractOperation::IntegerBitOp { .. }
                    | AbstractOperation::IntegerWiden { .. }
                    | AbstractOperation::IntegerExactCast { .. }
                    | AbstractOperation::ScalarRepresentationView { .. }
                    | AbstractOperation::ScalarSelect { .. }
                    | AbstractOperation::ScalarClassify { .. }
                    | AbstractOperation::ScalarDeclassify { .. }
                    | AbstractOperation::IntegerBitwiseAnd { .. }
                    | AbstractOperation::IntegerBitwiseOr { .. }
                    | AbstractOperation::IntegerBitwiseXor { .. }
                    | AbstractOperation::IntegerShift { .. }
                    | AbstractOperation::IntegerArithmetic { .. }
                    | AbstractOperation::TrappingInteger { .. }
                    | AbstractOperation::Jump { .. }
                    | AbstractOperation::Conditional { .. }
                    | AbstractOperation::StructuralCase { .. }
                    | AbstractOperation::Return { .. }
                    | AbstractOperation::ReturnUnit { .. }
                    | AbstractOperation::ReturnStructural { .. }
                    | AbstractOperation::EstablishAccessReference { .. }
                    | AbstractOperation::BorrowAt { .. }
                    | AbstractOperation::UpgradeMutability { .. }
                    | AbstractOperation::EstablishReference { .. }
                    | AbstractOperation::ReleaseReference { .. }
                    | AbstractOperation::EliminateEmpty { .. }
                    | AbstractOperation::InvokeNoNormal { .. }
                    | AbstractOperation::ExternalCompletion { .. }
                    | AbstractOperation::Crash { .. }
                    | AbstractOperation::PrivilegeExit { .. } => continue,
                };
            let Some(&callee_idx) = machine_index.get(&callee_machine) else {
                continue;
            };
            if callee_idx == caller_idx || is_cyclic[callee_idx] {
                continue;
            }
            let Some(completed_callee) = completed[callee_idx].get() else {
                continue;
            };
            let callee = &completed_callee.function;
            let mut facts = completed_callee.facts;
            if facts.sound == Some(false)
                || scalar_args.len() != callee.parameters.len()
                || structural_args.len() != callee.structural_parameters.len()
                || (callee.secret_values.entry_aarch64_features_bits
                    & !caller.secret_values.entry_aarch64_features_bits)
                    != 0
                || (callee.has_secret_values()
                    && *caller_forbids_secret.get_or_insert_with(|| {
                        caller_forbids_secret_inlining(caller, Some(lowering_facts), slice_borrows)
                    }))
            {
                continue;
            }
            if !block_probe_checked {
                block_probe_checked = true;
                if analysis_cache
                    .feature_probe_arms(caller, &mut scratch.block_pos)
                    .is_some_and(|arms| arms[block_index])
                {
                    break;
                }
            }
            let check_budget = |candidate: &mut CalleeInlineFacts,
                                block_hotness_cached: &mut Option<CallSiteHotness>,
                                analysis_cache: &mut CallerInlineAnalysisCache,
                                block_pos: &mut arena::DirectProbeTable<FastId, u32>|
             -> bool {
                if let Some(decision) = candidate.within_budget_without_hotness(
                    callee,
                    layouts,
                    call_site_counts[callee_idx],
                    mode,
                    caller_ops,
                    caller_local_bytes,
                ) {
                    return decision;
                }
                let site_hotness = *block_hotness_cached.get_or_insert_with(|| {
                    analysis_cache
                        .block_hotness(caller, pgo_profile, block_pos)
                        .get(block_index)
                        .copied()
                        .unwrap_or(CallSiteHotness::Warm)
                });
                candidate.within_budget_at_hotness(
                    callee,
                    layouts,
                    call_site_counts[callee_idx],
                    mode,
                    site_hotness,
                    caller_ops,
                    caller_local_bytes,
                )
            };
            if !check_budget(
                &mut facts,
                &mut block_hotness_cached,
                analysis_cache,
                &mut scratch.block_pos,
            ) {
                continue;
            }
            if !facts.is_sound(
                callee,
                lowering_facts,
                excluded_machines,
                slice_borrows,
                type_index,
            ) {
                continue;
            }
            let copies = if structural_args.is_empty() {
                BorrowCopies::default()
            } else {
                if !scratch.caller_roots_ready {
                    collect_caller_window_roots_into(caller, &mut scratch.caller_roots);
                    scratch.caller_roots_ready = true;
                }
                let Some(copies) = plan_borrow_copies_with_scratch(
                    callee,
                    structural_args,
                    &scratch.caller_roots,
                    &scratch.pending_value_substs,
                    structural_types,
                    layouts,
                ) else {
                    continue;
                };
                copies
            };
            // The first check rejects costly callees before scanning their
            // uses. Only a call introducing actual copies changes these costs.
            if copies.count() != 0
                && (copies
                    .charge(&mut facts, callee, layouts, caller_local_bytes)
                    .is_none()
                    || !check_budget(
                        &mut facts,
                        &mut block_hotness_cached,
                        analysis_cache,
                        &mut scratch.block_pos,
                    ))
            {
                continue;
            }
            if !call_site_arguments_compatible_with_scratch(
                callee,
                structural_args,
                call_result_multiplicity,
                &scratch.caller_roots,
                structural_types,
                type_index,
                &copies,
                &mut scratch.param_arg_by_place,
            ) {
                continue;
            }
            return Some(InlineSite {
                block_index,
                operation_index: op_idx,
                callee_index: callee_idx,
                local_bytes: facts.local_bytes(callee, layouts),
                copies,
            });
        }
    }
    None
}

fn find_structural_type(
    structural_types: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    terminal_psi::find_structural_type(structural_types, id)
}

pub(super) fn try_convert_path_to_canonical(
    structural_types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<CanonicalStructuralPathSegment>> {
    let mut result = Vec::with_capacity(path.len());
    let mut current_type = root_type;
    for segment in path {
        match segment {
            StructuralPathSegment::Field(identity) => {
                let decl = find_structural_type(structural_types, current_type)?;
                let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
                    return None;
                };
                let field = fields.iter().find(|field| field.identity == *identity)?;
                result.push(CanonicalStructuralPathSegment::Field(field.id));
                match &field.field_type {
                    StructuralFieldType::Structural(next_type) => current_type = *next_type,
                    StructuralFieldType::Scalar(_)
                    | StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
                    | StructuralFieldType::BoundedInteger(_)
                    | StructuralFieldType::RefinedScalar(_)
                    | StructuralFieldType::IeeeFloat(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
                    | StructuralFieldType::Erased { .. } => {}
                }
            }
            StructuralPathSegment::FixedIndex(index) => {
                let decl = find_structural_type(structural_types, current_type)?;
                let StructuralTypeShape::FixedArray { element, .. } = &decl.shape else {
                    return None;
                };
                result.push(CanonicalStructuralPathSegment::FixedIndex(*index));
                current_type = *element;
            }
            StructuralPathSegment::Case(case_id) => {
                result.push(CanonicalStructuralPathSegment::Case(*case_id));
            }
            StructuralPathSegment::Referent => {
                let decl = find_structural_type(structural_types, current_type)?;
                let StructuralTypeShape::Reference { referent, .. } = &decl.shape else {
                    return None;
                };
                result.push(CanonicalStructuralPathSegment::Referent);
                current_type = *referent;
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RuntimeIndex { .. }
            | StructuralPathSegment::RepresentationView { .. } => return None,
        }
    }
    Some(result)
}

fn root_multiplicity(
    root: &StructuralScalarStoreDestination,
) -> terminal_psi::StructuralMultiplicity {
    match root {
        StructuralScalarStoreDestination::Parameter(param) => param.multiplicity,
        StructuralScalarStoreDestination::OwnedResult { result, .. } => result.multiplicity,
        StructuralScalarStoreDestination::OwnedBlockParameter { parameter, .. } => {
            parameter.multiplicity
        }
    }
}

fn root_access(
    root: &StructuralScalarStoreDestination,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
) -> Option<StructuralAccess> {
    match root {
        StructuralScalarStoreDestination::Parameter(param) => Some(param.access),
        StructuralScalarStoreDestination::OwnedResult { result, .. } => {
            terminal_semantics::descriptor_results::descriptor_value_access_in(
                type_index,
                result.structural_type,
                result.multiplicity,
            )
        }
        StructuralScalarStoreDestination::OwnedBlockParameter { parameter, .. } => {
            Some(parameter.access)
        }
    }
}

fn arg_path_crosses_canonical_view(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> bool {
    (0..path.len()).any(|position| {
        terminal_semantics::runtime_structural_path_tip(type_index, root_type, &path[..position])
            .is_some_and(|decl| decl.shape.is_canonical_view_descriptor())
    })
}

fn callee_place_multiplicity(
    callee: &AbstractFunction,
    place: PlaceId,
) -> Option<terminal_psi::StructuralMultiplicity> {
    if let Some(param) = callee
        .structural_parameters
        .iter()
        .find(|param| param.place == place)
    {
        return Some(param.multiplicity);
    }
    for block in &callee.blocks {
        if let Some(param) = block
            .structural_parameters
            .iter()
            .find(|param| param.place == place)
        {
            return Some(param.multiplicity);
        }
        for operation in &block.operations {
            if let Some((_, result_info)) = operation_structural_result(operation)
                && result_info.place == place
            {
                return Some(result_info.multiplicity);
            }
        }
    }
    None
}

const MAX_PLAIN_COPY_TYPE_DEPTH: usize = 16;

fn path_has_runtime_index(path: &[StructuralPathSegment]) -> bool {
    path.iter()
        .any(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
}

fn scalar_type_bytes(scalar: ScalarType) -> Option<u32> {
    match scalar {
        ScalarType::BooleanBits(_) => Some(1),
        ScalarType::Integer(integer) => {
            let bits = integer.bits()?;
            Some(u32::from(bits.div_ceil(8)).next_power_of_two())
        }
        ScalarType::IeeeFloat(format) => match format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => Some(4),
            semantic_vocabulary::IeeeFloatFormat::Binary64 => Some(8),
        },
        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => None,
    }
}

fn plain_copyable_value_bytes(
    structural_types: &[StructuralTypeDeclaration],
    type_id: StructuralTypeId,
    depth: usize,
) -> Option<u32> {
    if depth >= MAX_PLAIN_COPY_TYPE_DEPTH {
        return None;
    }
    let declaration = find_structural_type(structural_types, type_id)?;
    if declaration.owns_linear_claim
        || declaration.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
        || declaration.nominal_cleanup.is_some()
    {
        return None;
    }
    match &declaration.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => scalar_type_bytes(*scalar),
        StructuralTypeShape::FixedArray { element, length } => {
            let terminal_psi::ArrayExtent::Literal(count) = length else {
                return None;
            };
            let element_bytes = plain_copyable_value_bytes(structural_types, *element, depth + 1)?;
            let count_u32 = u32::try_from(*count).ok()?;
            element_bytes.checked_mul(count_u32)
        }
        StructuralTypeShape::Record { fields, .. } => {
            let mut total_bytes = 0u32;
            for field in fields {
                let field_bytes = match &field.field_type {
                    StructuralFieldType::Structural(field_type_id) => {
                        plain_copyable_value_bytes(structural_types, *field_type_id, depth + 1)?
                    }
                    StructuralFieldType::Scalar(scalar) => scalar_type_bytes(*scalar)?,
                    StructuralFieldType::IeeeFloat(format) => {
                        scalar_type_bytes(ScalarType::IeeeFloat(*format))?
                    }
                    StructuralFieldType::Erased { .. } => 0,
                    StructuralFieldType::BoundedInteger(_)
                    | StructuralFieldType::RefinedScalar(_)
                    | StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. } => return None,
                };
                total_bytes = total_bytes.checked_add(field_bytes)?;
            }
            Some(total_bytes)
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => None,
    }
}

fn is_materializable_shared_borrow_path(
    structural_types: &[StructuralTypeDeclaration],
    caller_root: &StructuralScalarStoreDestination,
    path: &[StructuralPathSegment],
    expected_type: StructuralTypeId,
) -> bool {
    if !path_has_runtime_index(path) {
        return false;
    }
    match caller_root {
        StructuralScalarStoreDestination::Parameter(parameter) => {
            if parameter.access == StructuralAccess::WriteOnlyBorrow {
                return false;
            }
        }
        StructuralScalarStoreDestination::OwnedResult { result, .. } => {
            if !result.claims.is_empty() {
                return false;
            }
        }
        StructuralScalarStoreDestination::OwnedBlockParameter { parameter, .. } => {
            if parameter.access == StructuralAccess::WriteOnlyBorrow {
                return false;
            }
        }
    }
    let mut current_type = caller_root.structural_type();
    for (position, segment) in path.iter().enumerate() {
        let Some(declaration) = find_structural_type(structural_types, current_type) else {
            return false;
        };
        match segment {
            StructuralPathSegment::Field(identity) => {
                let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
                    return false;
                };
                let Some(field) = fields
                    .iter()
                    .find(|candidate| candidate.identity == *identity)
                else {
                    return false;
                };
                let StructuralFieldType::Structural(next_type) = field.field_type else {
                    return false;
                };
                current_type = next_type;
            }
            StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. } => {
                match &declaration.shape {
                    StructuralTypeShape::FixedArray { element, .. } => {
                        current_type = *element;
                    }
                    StructuralTypeShape::ElementView { element, access } => {
                        let readable_view = match access {
                            Some(
                                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow,
                            ) => true,
                            None => {
                                position == 0
                                    && matches!(
                                        caller_root,
                                        StructuralScalarStoreDestination::Parameter(parameter)
                                            if matches!(
                                                parameter.access,
                                                StructuralAccess::SharedBorrow
                                                    | StructuralAccess::MutableBorrow
                                            )
                                    )
                            }
                            Some(StructuralAccess::WriteOnlyBorrow | StructuralAccess::Owned) => {
                                false
                            }
                        };
                        if !readable_view {
                            return false;
                        }
                        current_type = *element;
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => return false,
                }
            }
            StructuralPathSegment::Referent => {
                let StructuralTypeShape::Reference { referent, access } = &declaration.shape else {
                    return false;
                };
                if !matches!(
                    access,
                    StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                ) {
                    return false;
                }
                current_type = *referent;
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::Case(_)
            | StructuralPathSegment::RepresentationView { .. } => return false,
        }
    }
    current_type == expected_type
}

fn callee_param_materialization_eligibility(
    callee: &AbstractFunction,
    parameter_place: PlaceId,
    structural_types: &[StructuralTypeDeclaration],
) -> (bool, bool) {
    let mut needs_materialization = false;
    let mut forbids_materialization = false;
    let check_bindings =
        |bindings: &[AbstractStructuralBinding], needs: &mut bool, forbids: &mut bool| {
            for binding in bindings {
                if binding.argument.place == parameter_place {
                    *needs = true;
                    if matches!(
                        binding.argument.access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ) {
                        *forbids = true;
                    }
                }
            }
        };
    let check_cleanup = |actions: &[TerminalAffineCleanupAction], forbids: &mut bool| {
        for action in actions {
            match action {
                TerminalAffineCleanupAction::DiscardRoot(place)
                | TerminalAffineCleanupAction::RetireHome(place) => {
                    if *place == parameter_place {
                        *forbids = true;
                    }
                }
                TerminalAffineCleanupAction::DiscardResidual(discard) => {
                    if discard.place == parameter_place {
                        *forbids = true;
                    }
                }
                TerminalAffineCleanupAction::InvokeOwned(_) => {
                    *forbids = true;
                }
            }
        }
    };
    let byte_operand_place = |operand: &ByteSequenceOperand| match operand {
        ByteSequenceOperand::Whole { source, .. } | ByteSequenceOperand::Field { source, .. } => {
            source.place
        }
    };

    for block in &callee.blocks {
        for operation in &block.operations {
            match operation {
                AbstractOperation::PackedIntegerUnary { source, .. }
                | AbstractOperation::PackedFloatUnary { source, .. } => {
                    if source.place == parameter_place {
                        needs_materialization = true;
                    }
                }
                AbstractOperation::PackedIntegerBinary { left, right, .. }
                | AbstractOperation::PackedFloatBinary { left, right, .. } => {
                    if left.place == parameter_place || right.place == parameter_place {
                        needs_materialization = true;
                    }
                }
                AbstractOperation::PackedIntegerTernary { a, b, c, .. }
                | AbstractOperation::PackedFloatTernary { a, b, c, .. } => {
                    if a.place == parameter_place
                        || b.place == parameter_place
                        || c.place == parameter_place
                    {
                        needs_materialization = true;
                    }
                }
                AbstractOperation::EstablishRecord { fields, .. }
                | AbstractOperation::EstablishCase { fields, .. } => {
                    for field in fields {
                        if let RecordFieldValue::Structural(source) = &field.value
                            && source.place == parameter_place
                        {
                            needs_materialization = true;
                        }
                    }
                }
                AbstractOperation::EstablishStructuralArray { elements, .. } => {
                    if elements
                        .iter()
                        .any(|source| source.place == parameter_place)
                    {
                        needs_materialization = true;
                    }
                }
                AbstractOperation::MoveStructuralValue { source, .. }
                | AbstractOperation::DecomposeStructuralValue {
                    subject: source, ..
                }
                | AbstractOperation::TransformContent { source, .. } => {
                    if source.place == parameter_place {
                        needs_materialization = true;
                    }
                }
                AbstractOperation::StructuralScalarFieldRead { source, .. }
                | AbstractOperation::StructuralCaseMembership { source, .. }
                | AbstractOperation::PrimitiveScalarRead { source, .. } => {
                    if *source == parameter_place {
                        needs_materialization = true;
                    }
                }
                AbstractOperation::StructuralLeafCopy {
                    source,
                    path,
                    package_storage_type,
                    ..
                } => {
                    if *source == parameter_place {
                        if package_storage_type.is_some() {
                            forbids_materialization = true;
                        } else if matches!(path, StructuralCopyPath::Case(_)) {
                            needs_materialization = true;
                        }
                    }
                }
                AbstractOperation::Jump {
                    structural_bindings,
                    cleanup_actions,
                    ..
                } => {
                    check_bindings(
                        structural_bindings,
                        &mut needs_materialization,
                        &mut forbids_materialization,
                    );
                    check_cleanup(cleanup_actions, &mut forbids_materialization);
                }
                AbstractOperation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    check_bindings(
                        &when_true.structural_bindings,
                        &mut needs_materialization,
                        &mut forbids_materialization,
                    );
                    check_bindings(
                        &when_false.structural_bindings,
                        &mut needs_materialization,
                        &mut forbids_materialization,
                    );
                    check_cleanup(&when_true.cleanup_actions, &mut forbids_materialization);
                    check_cleanup(&when_false.cleanup_actions, &mut forbids_materialization);
                }
                AbstractOperation::StructuralCase { source, cases, .. } => {
                    if *source == parameter_place {
                        needs_materialization = true;
                    }
                    for case in cases {
                        check_bindings(
                            &case.structural_bindings,
                            &mut needs_materialization,
                            &mut forbids_materialization,
                        );
                        check_cleanup(&case.cleanup_actions, &mut forbids_materialization);
                    }
                }
                AbstractOperation::Return {
                    cleanup_actions, ..
                }
                | AbstractOperation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    check_cleanup(cleanup_actions, &mut forbids_materialization);
                }
                AbstractOperation::ReturnStructural {
                    source,
                    cleanup_actions,
                    ..
                } => {
                    if *source == parameter_place {
                        forbids_materialization = true;
                    }
                    check_cleanup(cleanup_actions, &mut forbids_materialization);
                }
                AbstractOperation::CallStructural {
                    callee: inner_callee,
                    opening,
                    structural_arguments,
                    result,
                    ..
                } => {
                    if structural_arguments
                        .iter()
                        .any(|argument| argument.place == parameter_place)
                    {
                        let plain_result = match result {
                            AbstractStructuralCallResult::Unit
                            | AbstractStructuralCallResult::Scalar(_) => true,
                            AbstractStructuralCallResult::Structural { result, .. } => {
                                plain_copyable_value_bytes(
                                    structural_types,
                                    result.structural_type,
                                    0,
                                )
                                .is_some()
                            }
                        };
                        if opening.is_some()
                            || !matches!(inner_callee, AbstractCallTarget::Machine(_))
                            || !plain_result
                        {
                            forbids_materialization = true;
                        }
                    }
                }
                AbstractOperation::AtomicEvent { .. } => {
                    forbids_materialization = true;
                }
                AbstractOperation::BoundaryCall {
                    structural_arguments,
                    ..
                }
                | AbstractOperation::ExternalCompletion {
                    structural_arguments,
                    ..
                } => {
                    if structural_arguments
                        .iter()
                        .any(|argument| argument.place == parameter_place)
                    {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::ObserveStorageLocation { source, .. }
                | AbstractOperation::ReleaseReference { source, .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { source, .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { source, .. } => {
                    if *source == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::EstablishAccessReference { source, .. }
                | AbstractOperation::UpgradeMutability { source, .. }
                | AbstractOperation::EstablishReference { source, .. } => {
                    if source.place == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::StoreStructuralField {
                    destination, value, ..
                } => {
                    if destination.place() == parameter_place || value.place == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::WriteOnlyPrimitiveStore { destination, .. }
                | AbstractOperation::StructuralScalarFieldStore { destination, .. }
                | AbstractOperation::MoveStructuralField {
                    source: destination,
                    ..
                } => {
                    if destination.place() == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::PrimitiveLocalStore { destination, .. } => {
                    if *destination == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::EstablishElementView {
                    destination,
                    source,
                    ..
                } => {
                    if *destination == parameter_place || source.place == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::ElementViewLength { source, .. }
                | AbstractOperation::ElementViewRead { source, .. }
                | AbstractOperation::ElementViewSubslice { source, .. }
                | AbstractOperation::ElementViewFixedArray { source, .. }
                | AbstractOperation::ByteSequenceSubslice { source, .. }
                | AbstractOperation::ByteSequenceRead { source, .. }
                | AbstractOperation::ByteSequenceLength { source, .. } => {
                    if source.place == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::ElementViewWrite { destination, .. }
                | AbstractOperation::ByteSequenceWrite { destination, .. } => {
                    if destination.place == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::StructuralByteSequenceFieldByteStore { destination, .. } => {
                    if *destination == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::ByteSequenceStore {
                    destination,
                    source,
                    ..
                } => {
                    if *destination == parameter_place || *source == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::StructuralByteSequenceFieldStore {
                    destination,
                    source,
                    ..
                }
                | AbstractOperation::StructuralByteViewFieldStore {
                    destination,
                    source,
                    ..
                } => {
                    if *destination == parameter_place || *source == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::ByteSequencePredicate { operand, .. } => {
                    if byte_operand_place(operand) == parameter_place {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::ByteSequenceEqual { left, right, .. } => {
                    if byte_operand_place(left) == parameter_place
                        || byte_operand_place(right) == parameter_place
                    {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::EstablishByteSequenceConcatenation { left, right, .. } => {
                    if byte_operand_place(left) == parameter_place
                        || byte_operand_place(right) == parameter_place
                    {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::RegisterAccess { event, .. } => {
                    if let RegisterAccessEvent::PrefetchRead { source, .. } = event
                        && *source == parameter_place
                    {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::InvokeNoNormal {
                    structural_arguments,
                    ..
                } => {
                    if structural_arguments
                        .iter()
                        .any(|argument| argument.place == parameter_place)
                    {
                        forbids_materialization = true;
                    }
                }
                AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::PrivilegeExit { .. } => {}
            }
        }
    }
    (needs_materialization, forbids_materialization)
}

/// The same indexed argument can feed several parameters. Plan one copy,
/// count its storage once, and use the same index during splicing.
#[derive(Default)]
pub(super) struct BorrowCopies {
    pub(super) by_parameter: DenseIdMap<PlaceId, usize>,
    pub(super) bytes: u64,
    slots: Box<[(u32, u16)]>,
}

fn append_slot(offset: u64, byte_size: u32, alignment: u16) -> Option<u64> {
    if !alignment.is_power_of_two() {
        return None;
    }
    offset
        .checked_next_multiple_of(u64::from(alignment))?
        .checked_add(u64::from(byte_size))
}

impl BorrowCopies {
    pub(super) fn count(&self) -> usize {
        self.slots.len()
    }

    pub(super) fn charge(
        &self,
        facts: &mut CalleeInlineFacts,
        callee: &AbstractFunction,
        layouts: &StructuralLayouts<'_>,
        caller_local_bytes: u64,
    ) -> Option<()> {
        if self.slots.is_empty() {
            return Some(());
        }
        // Copies precede the remapped locals. Compute both the standalone
        // frame and its growth at this caller offset, including padding
        // between slots. Retain any higher cost charged by nested inlining.
        let mut frame_end = self.bytes;
        let mut caller_end = caller_local_bytes;
        for &(byte_size, alignment) in &self.slots {
            caller_end = append_slot(caller_end, byte_size, alignment)?;
        }
        let minimum_end = caller_end.checked_add(facts.local_bytes(callee, layouts))?;
        for type_id in callee_local_types(callee) {
            let shape = layouts.shape(type_id).ok()?;
            frame_end = append_slot(frame_end, shape.byte_size, shape.alignment)?;
            caller_end = append_slot(caller_end, shape.byte_size, shape.alignment)?;
        }
        facts.op_count = Some(facts.op_count(callee).checked_add(self.count())?);
        facts.local_frame_bytes = Some(frame_end);
        facts.local_bytes = Some(
            caller_end
                .max(minimum_end)
                .checked_sub(caller_local_bytes)?,
        );
        Some(())
    }
}

fn paths_equal_with_pending_values(
    left: &[StructuralPathSegment],
    right: &[StructuralPathSegment],
    pending_value_substs: &PendingValueSubsts,
) -> bool {
    if pending_value_substs.is_empty() {
        return left == right;
    }
    if left.len() != right.len() {
        return false;
    }
    left.iter().zip(right).all(|(a, b)| match (a, b) {
        (
            StructuralPathSegment::RuntimeIndex {
                index: a_idx,
                obligation: a_obl,
            },
            StructuralPathSegment::RuntimeIndex {
                index: b_idx,
                obligation: b_obl,
            },
        ) => {
            a_obl == b_obl
                && resolve_pending_value(pending_value_substs, *a_idx)
                    == resolve_pending_value(pending_value_substs, *b_idx)
        }
        _ => a == b,
    })
}

#[cfg(test)]
pub(super) fn plan_borrow_copies(
    callee: &AbstractFunction,
    structural_arguments: &[StructuralArgument],
    caller_roots: &DenseIdMap<PlaceId, StructuralScalarStoreDestination>,
    structural_types: &[StructuralTypeDeclaration],
    layouts: &StructuralLayouts<'_>,
) -> Option<BorrowCopies> {
    let mut flat_roots = EpochValueMap::new();
    for (place, root) in caller_roots.iter() {
        flat_roots.insert(place.get(), root.clone());
    }
    let empty_pending = PendingValueSubsts::default();
    plan_borrow_copies_with_scratch(
        callee,
        structural_arguments,
        &flat_roots,
        &empty_pending,
        structural_types,
        layouts,
    )
}

pub(super) fn plan_borrow_copies_with_scratch(
    callee: &AbstractFunction,
    structural_arguments: &[StructuralArgument],
    caller_roots: &EpochValueMap<StructuralScalarStoreDestination>,
    pending_value_substs: &PendingValueSubsts,
    structural_types: &[StructuralTypeDeclaration],
    layouts: &StructuralLayouts<'_>,
) -> Option<BorrowCopies> {
    let mut copies = BorrowCopies::default();
    let mut sources: Vec<(
        (StructuralTypeId, PlaceId, &[StructuralPathSegment]),
        (u32, u16),
    )> = Vec::new();
    for (parameter, argument) in callee
        .structural_parameters
        .iter()
        .zip(structural_arguments)
    {
        if parameter.access != StructuralAccess::SharedBorrow
            || parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
            || !parameter.qualifications.is_empty()
            || !parameter.projected_qualifications.is_empty()
            || !parameter.additional_input_qualifications.is_empty()
            || !path_has_runtime_index(&argument.path)
        {
            continue;
        }
        let type_id = parameter.structural_type;
        if !matches!(
            find_structural_type(structural_types, type_id)?.shape,
            StructuralTypeShape::Record { .. } | StructuralTypeShape::FixedArray { .. }
        ) || plain_copyable_value_bytes(structural_types, type_id, 0).is_none()
        {
            continue;
        }
        let Some(caller_root) = caller_roots.get(argument.place.get()) else {
            continue;
        };
        if !is_materializable_shared_borrow_path(
            structural_types,
            caller_root,
            &argument.path,
            parameter.structural_type,
        ) {
            continue;
        }
        let (needs_materialization, forbids_materialization) =
            callee_param_materialization_eligibility(callee, parameter.place, structural_types);
        if !needs_materialization || forbids_materialization {
            continue;
        }
        let source = (type_id, argument.place, argument.path.as_slice());
        let index = if let Some(index) = sources.iter().position(|(existing, _)| {
            existing.0 == source.0
                && existing.1 == source.1
                && paths_equal_with_pending_values(existing.2, source.2, pending_value_substs)
        }) {
            index
        } else {
            // Place classification can omit padding or report zero. Only
            // resolved storage geometry gives the cost of the new local.
            let shape = layouts.shape(type_id).ok()?;
            if shape.byte_size == 0 {
                return None;
            }
            copies.bytes = append_slot(copies.bytes, shape.byte_size, shape.alignment)?;
            if copies.bytes > MAX_INLINED_CALLEE_FRAME_BYTES {
                return None;
            }
            sources.push((source, (shape.byte_size, shape.alignment)));
            sources.len() - 1
        };
        copies.by_parameter.insert(parameter.place, index);
    }
    copies.slots = sources.into_iter().map(|(_, slot)| slot).collect();
    Some(copies)
}

struct ParamArgLookup<'a> {
    parameters: &'a [StructuralParameterDeclaration],
    arguments: &'a [StructuralArgument],
    index_by_place: &'a arena::DirectProbeTable<FastId, u32>,
}

impl<'a> ParamArgLookup<'a> {
    #[inline]
    fn get(
        &self,
        place: &PlaceId,
    ) -> Option<(&'a StructuralParameterDeclaration, &'a StructuralArgument)> {
        let index = self.index_by_place.get(FastId(place.get()))? as usize;
        Some((&self.parameters[index], &self.arguments[index]))
    }
}

#[cfg(test)]
pub(super) fn call_site_arguments_compatible(
    callee: &AbstractFunction,
    structural_arguments: &[StructuralArgument],
    call_result_multiplicity: Option<terminal_psi::StructuralMultiplicity>,
    caller_roots: &DenseIdMap<PlaceId, StructuralScalarStoreDestination>,
    structural_types: &[StructuralTypeDeclaration],
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    copies: &BorrowCopies,
) -> bool {
    let mut flat_roots = EpochValueMap::new();
    for (place, root) in caller_roots.iter() {
        flat_roots.insert(place.get(), root.clone());
    }
    let mut scratch = arena::DirectProbeTable::new();
    call_site_arguments_compatible_with_scratch(
        callee,
        structural_arguments,
        call_result_multiplicity,
        &flat_roots,
        structural_types,
        type_index,
        copies,
        &mut scratch,
    )
}

pub(super) fn call_site_arguments_compatible_with_scratch(
    callee: &AbstractFunction,
    structural_arguments: &[StructuralArgument],
    call_result_multiplicity: Option<terminal_psi::StructuralMultiplicity>,
    caller_roots: &EpochValueMap<StructuralScalarStoreDestination>,
    structural_types: &[StructuralTypeDeclaration],
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    copies: &BorrowCopies,
    param_index_scratch: &mut arena::DirectProbeTable<FastId, u32>,
) -> bool {
    param_index_scratch.clear();
    for (param_index, (parameter, argument)) in callee
        .structural_parameters
        .iter()
        .zip(structural_arguments)
        .enumerate()
    {
        if copies.by_parameter.contains_key(&parameter.place) {
            continue;
        }
        if let Some(param_decl) = find_structural_type(structural_types, parameter.structural_type)
            && param_decl.shape.is_view_descriptor()
        {
            // View-descriptor parameters may cross a call boundary with a
            // different descriptor `StructuralTypeId` or occurrence access
            // (see `structural_actual_matches`). Allow substitution whenever
            // the caller argument preserves descriptor geometry without
            // widening access (exact access match or `MutableBorrow` -> `SharedBorrow`).
            let descriptor_has_access = matches!(
                param_decl.shape,
                StructuralTypeShape::ElementView {
                    access: Some(_),
                    ..
                } | StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access: Some(_) }
                        | terminal_psi::ByteSequenceCarrier::BoundedView {
                            access: Some(_),
                            ..
                        }
                )
            );
            let compatible_descriptor = argument.path.is_empty()
                && caller_roots.get(argument.place.get()).is_some_and(|root| {
                    if root.structural_type() == parameter.structural_type
                        && (descriptor_has_access
                            || root_access(root, type_index) == Some(parameter.access))
                    {
                        return true;
                    }
                    let Some(root_decl) =
                        find_structural_type(structural_types, root.structural_type())
                    else {
                        return false;
                    };
                    if !terminal_semantics::descriptor_geometry_matches(
                        &root_decl.shape,
                        &param_decl.shape,
                    ) {
                        return false;
                    }
                    let root_eff = root_access(root, type_index);
                    root_eff == Some(parameter.access)
                        || (root_eff == Some(StructuralAccess::MutableBorrow)
                            && parameter.access == StructuralAccess::SharedBorrow)
                });
            if !compatible_descriptor {
                return false;
            }
        }
        if parameter.access == StructuralAccess::Owned {
            let byte_size = callee
                .place_facts
                .binary_search_by_key(&parameter.place, |fact| fact.place)
                .ok()
                .map_or(0, |index| callee.place_facts[index].byte_size);
            if byte_size > 64 {
                return false;
            }
            if argument.path.is_empty()
                && !caller_roots
                    .get(argument.place.get())
                    .is_some_and(|root| root_multiplicity(root) == parameter.multiplicity)
            {
                return false;
            }
        }
        param_index_scratch.insert(FastId(parameter.place.get()), param_index as u32);
    }
    let param_arg_by_place = ParamArgLookup {
        parameters: callee.structural_parameters.as_ref(),
        arguments: structural_arguments,
        index_by_place: param_index_scratch,
    };

    for block in &callee.blocks {
        for operation in &block.operations {
            match operation {
                AbstractOperation::StoreStructuralField { destination, .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { destination, .. }
                | AbstractOperation::StructuralScalarFieldStore { destination, .. }
                | AbstractOperation::MoveStructuralField {
                    source: destination,
                    ..
                } => {
                    let place = destination.place();
                    if let Some((_, argument)) = param_arg_by_place.get(&place)
                        && !caller_roots.contains_key(argument.place.get())
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralScalarFieldRead { source, .. } => {
                    if let Some((_, argument)) = param_arg_by_place.get(source)
                        && !argument.path.is_empty()
                    {
                        let Some(root) = caller_roots.get(argument.place.get()) else {
                            return false;
                        };
                        if try_convert_path_to_canonical(
                            structural_types,
                            root.structural_type(),
                            &argument.path,
                        )
                        .is_none()
                        {
                            return false;
                        }
                    }
                }
                AbstractOperation::StructuralLeafCopy {
                    source,
                    path,
                    package_storage_type,
                    ..
                } => {
                    if let Some((_, argument)) = param_arg_by_place.get(source) {
                        if !argument.path.is_empty() && package_storage_type.is_some() {
                            return false;
                        }
                        if !argument.path.is_empty() && matches!(path, StructuralCopyPath::Case(_))
                        {
                            let Some(root) = caller_roots.get(argument.place.get()) else {
                                return false;
                            };
                            if try_convert_path_to_canonical(
                                structural_types,
                                root.structural_type(),
                                &argument.path,
                            )
                            .is_none()
                            {
                                return false;
                            }
                        }
                    }
                }
                AbstractOperation::PrimitiveLocalStore { destination, .. }
                | AbstractOperation::EstablishElementView { destination, .. } => {
                    if let Some((_, argument)) = param_arg_by_place.get(destination)
                        && !argument.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::ByteSequenceStore {
                    destination,
                    source,
                    ..
                } => {
                    if let Some((_, argument)) = param_arg_by_place.get(destination)
                        && !argument.path.is_empty()
                    {
                        return false;
                    }
                    if let Some((_, argument)) = param_arg_by_place.get(source)
                        && !argument.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralByteSequenceFieldStore { source, .. }
                | AbstractOperation::StructuralByteViewFieldStore { source, .. } => {
                    if let Some((_, argument)) = param_arg_by_place.get(source)
                        && !argument.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::RegisterAccess {
                    event: RegisterAccessEvent::PrefetchRead { source, .. },
                    ..
                } => {
                    if let Some((_, argument)) = param_arg_by_place.get(source)
                        && !argument.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::ReturnStructural { source, .. } => {
                    if let Some((parameter, argument)) = param_arg_by_place.get(source)
                        && (!argument.path.is_empty()
                            || caller_roots.get(argument.place.get()).is_none_or(|root| {
                                root.structural_type() != parameter.structural_type
                            }))
                    {
                        return false;
                    }
                    if let Some(expected_mult) = call_result_multiplicity
                        && callee_place_multiplicity(callee, *source) != Some(expected_mult)
                    {
                        return false;
                    }
                }
                AbstractOperation::Jump {
                    structural_bindings,
                    cleanup_actions,
                    ..
                } => {
                    if !structural_bindings.iter().all(|binding| {
                        structural_binding_compatible(
                            binding,
                            &param_arg_by_place,
                            caller_roots,
                            structural_types,
                        )
                    }) || !cleanup_actions_compatible(cleanup_actions, &param_arg_by_place)
                    {
                        return false;
                    }
                }
                AbstractOperation::Return {
                    cleanup_actions, ..
                }
                | AbstractOperation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    if !cleanup_actions_compatible(cleanup_actions, &param_arg_by_place) {
                        return false;
                    }
                }
                AbstractOperation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    if !when_true
                        .structural_bindings
                        .iter()
                        .chain(&when_false.structural_bindings)
                        .all(|binding| {
                            structural_binding_compatible(
                                binding,
                                &param_arg_by_place,
                                caller_roots,
                                structural_types,
                            )
                        })
                        || !cleanup_actions_compatible(
                            &when_true.cleanup_actions,
                            &param_arg_by_place,
                        )
                        || !cleanup_actions_compatible(
                            &when_false.cleanup_actions,
                            &param_arg_by_place,
                        )
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralCase { source, cases, .. } => {
                    if let Some((parameter, argument)) = param_arg_by_place.get(source) {
                        let is_element_view =
                            find_structural_type(structural_types, parameter.structural_type)
                                .is_some_and(|decl| {
                                    matches!(decl.shape, StructuralTypeShape::ElementView { .. })
                                });
                        if !argument.path.is_empty() || is_element_view {
                            return false;
                        }
                    }
                    if cases.iter().any(|case| {
                        !case.structural_bindings.iter().all(|binding| {
                            structural_binding_compatible(
                                binding,
                                &param_arg_by_place,
                                caller_roots,
                                structural_types,
                            )
                        }) || !cleanup_actions_compatible(
                            &case.cleanup_actions,
                            &param_arg_by_place,
                        )
                    }) {
                        return false;
                    }
                }
                AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ObserveStorageLocation { .. } => {}
                AbstractOperation::PrimitiveScalarRead { source, .. } => {
                    if let Some((_, argument)) = param_arg_by_place.get(source)
                        && !argument.path.is_empty()
                        && (argument
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                            || caller_roots.get(argument.place.get()).is_none_or(|root| {
                                arg_path_crosses_canonical_view(
                                    type_index,
                                    root.structural_type(),
                                    &argument.path,
                                )
                            }))
                    {
                        return false;
                    }
                }
                AbstractOperation::EstablishRecord { fields, .. }
                | AbstractOperation::EstablishCase { fields, .. } => {
                    for field in fields {
                        if let RecordFieldValue::Structural(source_arg) = &field.value
                            && let Some((_, argument)) = param_arg_by_place.get(&source_arg.place)
                            && argument.path.iter().any(|seg| {
                                matches!(seg, StructuralPathSegment::RuntimeIndex { .. })
                            })
                        {
                            return false;
                        }
                    }
                }
                AbstractOperation::EstablishStructuralArray { elements, .. } => {
                    for source_arg in elements {
                        if let Some((_, argument)) = param_arg_by_place.get(&source_arg.place)
                            && argument.path.iter().any(|seg| {
                                matches!(seg, StructuralPathSegment::RuntimeIndex { .. })
                            })
                        {
                            return false;
                        }
                    }
                }
                AbstractOperation::MoveStructuralValue { source, .. }
                | AbstractOperation::DecomposeStructuralValue {
                    subject: source, ..
                }
                | AbstractOperation::TransformContent { source, .. } => {
                    if let Some((_, argument)) = param_arg_by_place.get(&source.place)
                        && argument
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralCaseMembership { source, .. }
                | AbstractOperation::ReleaseReference { source, .. } => {
                    if let Some((_, argument)) = param_arg_by_place.get(source)
                        && argument
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                    {
                        return false;
                    }
                }
                AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::BoundaryCall { .. }
                | AbstractOperation::ExternalCompletion { .. } => {
                    if structural_arguments.iter().any(|argument| {
                        argument
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                    }) {
                        return false;
                    }
                }
                AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::CallStructural { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::PrivilegeExit { .. } => {}
                AbstractOperation::EstablishReference { source, .. }
                | AbstractOperation::EstablishAccessReference { source, .. }
                | AbstractOperation::UpgradeMutability { source, .. } => {
                    if let Some((parameter, argument)) = param_arg_by_place.get(&source.place)
                        && (!argument.path.is_empty()
                            || caller_roots.get(argument.place.get()).is_none_or(|root| {
                                root.structural_type() != parameter.structural_type
                            }))
                    {
                        return false;
                    }
                }
                AbstractOperation::PackedIntegerUnary { source, .. }
                | AbstractOperation::PackedFloatUnary { source, .. } => {
                    if let Some((_, argument)) = param_arg_by_place.get(&source.place)
                        && argument
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                    {
                        return false;
                    }
                }
                AbstractOperation::PackedIntegerBinary { left, right, .. }
                | AbstractOperation::PackedFloatBinary { left, right, .. } => {
                    for source in [left, right] {
                        if let Some((_, argument)) = param_arg_by_place.get(&source.place)
                            && argument.path.iter().any(|seg| {
                                matches!(seg, StructuralPathSegment::RuntimeIndex { .. })
                            })
                        {
                            return false;
                        }
                    }
                }
                AbstractOperation::PackedIntegerTernary {
                    a: first_operand,
                    b: second_operand,
                    c: third_operand,
                    ..
                }
                | AbstractOperation::PackedFloatTernary {
                    a: first_operand,
                    b: second_operand,
                    c: third_operand,
                    ..
                } => {
                    for source in [first_operand, second_operand, third_operand] {
                        if let Some((_, argument)) = param_arg_by_place.get(&source.place)
                            && argument.path.iter().any(|seg| {
                                matches!(seg, StructuralPathSegment::RuntimeIndex { .. })
                            })
                        {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

fn structural_binding_compatible(
    binding: &AbstractStructuralBinding,
    parameter_argument_by_place: &ParamArgLookup<'_>,
    caller_roots: &EpochValueMap<StructuralScalarStoreDestination>,
    structural_types: &[StructuralTypeDeclaration],
) -> bool {
    let Some((param, arg)) = parameter_argument_by_place.get(&binding.argument.place) else {
        return true;
    };
    if arg
        .path
        .iter()
        .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
    {
        return false;
    }
    let Some(root) = caller_roots.get(arg.place.get()) else {
        return false;
    };
    if arg.path.is_empty() && root.structural_type() != param.structural_type {
        return false;
    }
    if matches!(
        binding.argument.access,
        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
    ) {
        match root {
            StructuralScalarStoreDestination::OwnedResult { result, .. } => {
                if !matches!(
                    result.multiplicity,
                    terminal_psi::StructuralMultiplicity::Affine
                        | terminal_psi::StructuralMultiplicity::Unrestricted
                ) {
                    return false;
                }
                let Some(decl) = find_structural_type(structural_types, result.structural_type)
                else {
                    return false;
                };
                if decl.shape.is_view_descriptor()
                    || matches!(
                        decl.shape,
                        StructuralTypeShape::Reference { .. }
                            | StructuralTypeShape::PrimitiveScalar(_)
                    )
                {
                    return false;
                }
            }
            StructuralScalarStoreDestination::OwnedBlockParameter { parameter, .. } => {
                if !matches!(
                    parameter.multiplicity,
                    terminal_psi::StructuralMultiplicity::Affine
                        | terminal_psi::StructuralMultiplicity::Unrestricted
                ) {
                    return false;
                }
            }
            StructuralScalarStoreDestination::Parameter(caller_param) => {
                if caller_param.access == StructuralAccess::SharedBorrow {
                    return false;
                }
                if caller_param.access == StructuralAccess::Owned
                    && !matches!(
                        caller_param.multiplicity,
                        terminal_psi::StructuralMultiplicity::Affine
                            | terminal_psi::StructuralMultiplicity::Unrestricted
                    )
                {
                    return false;
                }
            }
        }
    }
    true
}

fn cleanup_actions_compatible(
    actions: &[TerminalAffineCleanupAction],
    parameter_argument_by_place: &ParamArgLookup<'_>,
) -> bool {
    for action in actions {
        match action {
            TerminalAffineCleanupAction::DiscardRoot(place)
            | TerminalAffineCleanupAction::RetireHome(place) => {
                if let Some((_, arg)) = parameter_argument_by_place.get(place)
                    && !arg.path.is_empty()
                {
                    return false;
                }
            }
            TerminalAffineCleanupAction::DiscardResidual(_) => {}
            TerminalAffineCleanupAction::InvokeOwned(_) => return false,
        }
    }
    true
}

fn collect_caller_window_roots_into(
    caller: &AbstractFunction,
    roots: &mut EpochValueMap<StructuralScalarStoreDestination>,
) {
    roots.clear();
    for structural_parameter in caller.structural_parameters.iter() {
        roots.insert(
            structural_parameter.place.get(),
            StructuralScalarStoreDestination::Parameter(structural_parameter.clone()),
        );
    }
    for block in &caller.blocks {
        for structural_parameter in &block.structural_parameters {
            let root = if structural_parameter.access == StructuralAccess::Owned {
                StructuralScalarStoreDestination::OwnedBlockParameter {
                    block: block.block,
                    parameter: structural_parameter.clone(),
                }
            } else {
                StructuralScalarStoreDestination::Parameter(structural_parameter.clone())
            };
            roots.insert(structural_parameter.place.get(), root);
        }
        for operation in &block.operations {
            if let Some((op_id, result)) = operation_structural_result(operation) {
                roots.insert(
                    result.place.get(),
                    StructuralScalarStoreDestination::OwnedResult {
                        producer: op_id,
                        result: result.clone(),
                    },
                );
            }
        }
    }
}

pub(super) fn operation_structural_result(
    operation: &AbstractOperation,
) -> Option<(OperationId, &StructuralOperationResult)> {
    match operation {
        AbstractOperation::EstablishRecord {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishCase {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishScalarArray {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishStructuralArray {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishZeroedStructural {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishStructuralLocal {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishPrimitiveLocal {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedIntegerUnary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedIntegerBinary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedIntegerTernary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedFloatUnary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedFloatBinary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::PackedFloatTernary {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::StructuralLeafCopy {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::MoveStructuralField {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::MoveStructuralValue {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::ByteSequenceSubslice {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishElementView {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::ElementViewSubslice {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::ElementViewFixedArray {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishByteSequenceConcatenation {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishAccessReference {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::BorrowAt {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::UpgradeMutability {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishReference {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::TransformContent {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishActivationClaim {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::SplitActivationClaim {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::MergeActivationClaim {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::EstablishNativeCodeLayout {
            psi_operation,
            result,
            ..
        } => Some((*psi_operation, result)),
        AbstractOperation::CallStructural {
            psi_operation,
            result: AbstractStructuralCallResult::Structural { result, .. },
            ..
        } => Some((*psi_operation, result)),
        AbstractOperation::BoundaryCall {
            psi_operation,
            result: AbstractBoundaryResult::Structural(result),
            ..
        } => Some((*psi_operation, result)),
        AbstractOperation::AtomicEvent {
            psi_operation,
            event: AbstractAtomicEvent::CompareExchangeOnce { outcome, .. },
            ..
        } => Some((*psi_operation, outcome)),
        AbstractOperation::CallStructural {
            result: AbstractStructuralCallResult::Unit | AbstractStructuralCallResult::Scalar(_),
            ..
        }
        | AbstractOperation::BoundaryCall {
            result: AbstractBoundaryResult::Unit | AbstractBoundaryResult::Scalar(_),
            ..
        }
        | AbstractOperation::AtomicEvent { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ActivateTaskRegister { .. }
        | AbstractOperation::ReloadSegmentDescriptors { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | AbstractOperation::StructuralCaseMembership { .. }
        | AbstractOperation::ByteSequenceRead { .. }
        | AbstractOperation::ByteSequencePredicate { .. }
        | AbstractOperation::ByteSequenceEqual { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::ByteSequenceLength { .. }
        | AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::ElementViewRead { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::RegisterAccess { .. }
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::WideIntegerConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::FloatResultPolicy { .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | AbstractOperation::IeeeFloatCompare { .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::StructuralScalarFieldRead { .. }
        | AbstractOperation::BooleanNot { .. }
        | AbstractOperation::BooleanEqual { .. }
        | AbstractOperation::IntegerEqual { .. }
        | AbstractOperation::IntegerLessThan { .. }
        | AbstractOperation::IntegerLessOrEqual { .. }
        | AbstractOperation::IntegerBitwiseNot { .. }
        | AbstractOperation::IntegerBitOp { .. }
        | AbstractOperation::IntegerWiden { .. }
        | AbstractOperation::IntegerExactCast { .. }
        | AbstractOperation::ScalarRepresentationView { .. }
        | AbstractOperation::ScalarSelect { .. }
        | AbstractOperation::ScalarClassify { .. }
        | AbstractOperation::ScalarDeclassify { .. }
        | AbstractOperation::IntegerBitwiseAnd { .. }
        | AbstractOperation::IntegerBitwiseOr { .. }
        | AbstractOperation::IntegerBitwiseXor { .. }
        | AbstractOperation::IntegerShift { .. }
        | AbstractOperation::IntegerArithmetic { .. }
        | AbstractOperation::TrappingInteger { .. }
        | AbstractOperation::Jump { .. }
        | AbstractOperation::Conditional { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::Return { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. } => None,
    }
}
