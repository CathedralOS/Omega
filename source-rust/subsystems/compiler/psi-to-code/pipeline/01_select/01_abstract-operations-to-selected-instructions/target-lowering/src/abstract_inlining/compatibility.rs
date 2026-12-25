// Soundness and call-site structural/cleanup compatibility checks for abstract inlining.

use super::*;

pub(super) fn callee_is_sound_to_inline(
    callee: &AbstractFunction,
    lowering_facts: &AdmittedLoweringFacts,
) -> bool {
    if !callee
        .blocks
        .iter()
        .find(|block| block.block == callee.entry)
        .is_some_and(|entry| entry.parameters.is_empty() && entry.structural_parameters.is_empty())
    {
        return false;
    }
    if lowering_facts.assembly_call_plan(callee.machine).is_some() {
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
                AbstractOperation::BoundaryCall { .. }
                | AbstractOperation::ExternalCompletion { .. }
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
                    | RegisterAccessEvent::ModelSpecificWrite { .. } => return false,
                    RegisterAccessEvent::CpuPause
                    | RegisterAccessEvent::PrefetchRead { .. }
                    | RegisterAccessEvent::MemoryFence { .. }
                    | RegisterAccessEvent::CpuFeatureProbe(_)
                    | RegisterAccessEvent::TimeStampCounterRead => {}
                },

                AbstractOperation::Call {
                    suspension_crossing,
                    ..
                } => {
                    if suspension_crossing.is_some() {
                        return false;
                    }
                }
                AbstractOperation::CallStructural {
                    psi_operation,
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
                    if matches!(result, AbstractStructuralCallResult::Structural { .. }) {
                        let (origin_machine, origin_operation) = callee
                            .inlined_origins
                            .resolve_operation(callee.machine, *psi_operation);
                        if lowering_facts
                            .call_origins_by_operation(origin_machine, origin_operation)
                            .is_some_and(|origins| !origins.is_empty())
                        {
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
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::EliminateEmpty { .. } => {}
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
pub(super) fn find_next_inline_site(
    caller: &AbstractFunction,
    read_slots: &[Option<AbstractFunction>],
    caller_idx: usize,
    machine_index: &DenseIdMap<MachineId, usize>,
    is_cyclic: &[bool],
    call_site_counts: &[usize],
    callee_facts: &[CalleeInlineFacts],
    excluded_machines: &DenseIdMap<MachineId, ()>,
    lowering_facts: &AdmittedLoweringFacts,
    structural_types: &[StructuralTypeDeclaration],
    mode: InlineMode,
    caller_ops: usize,
    caller_local_bytes: u64,
    start_block: usize,
    start_op: usize,
    caller_roots: &mut Option<DenseIdMap<PlaceId, StructuralWindowRoot>>,
) -> Option<(usize, usize, usize)> {
    for (block_idx, block) in caller.blocks.iter().enumerate().skip(start_block) {
        let first_op = if block_idx == start_block {
            start_op
        } else {
            0
        };
        for (op_idx, operation) in block.operations.iter().enumerate().skip(first_op) {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only Call and StructuralCall operations are inlining candidates"
            )]
            let (callee_machine, scalar_args, structural_args, call_result_multiplicity) =
                match operation {
                    AbstractOperation::Call {
                        suspension_crossing: None,
                        callee,
                        arguments,
                        ..
                    } => (*callee, arguments.as_slice(), &[][..], None),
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
                    _ => continue,
                };
            let Some(&callee_idx) = machine_index.get(&callee_machine) else {
                continue;
            };
            if callee_idx == caller_idx || is_cyclic[callee_idx] {
                continue;
            }
            let Some(callee) = read_slots[callee_idx].as_ref() else {
                continue;
            };
            let mut facts = callee_facts[callee_idx];
            if scalar_args.len() != callee.parameters.len()
                || structural_args.len() != callee.structural_parameters.len()
            {
                continue;
            }
            if !facts.within_budget(
                callee,
                call_site_counts[callee_idx],
                mode,
                caller_ops,
                caller_local_bytes,
            ) {
                continue;
            }
            if !facts.is_sound(callee, lowering_facts, excluded_machines) {
                continue;
            }
            let roots = caller_roots.get_or_insert_with(|| collect_caller_window_roots(caller));
            if !call_site_arguments_compatible(
                callee,
                structural_args,
                call_result_multiplicity,
                roots,
                structural_types,
            ) {
                continue;
            }
            return Some((block_idx, op_idx, callee_idx));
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

fn root_multiplicity(root: &StructuralWindowRoot) -> terminal_psi::StructuralMultiplicity {
    match root {
        StructuralWindowRoot::Parameter(param) => param.multiplicity,
        StructuralWindowRoot::OwnedResult { result, .. } => result.multiplicity,
        StructuralWindowRoot::OwnedBlockParameter { parameter, .. } => parameter.multiplicity,
    }
}

fn root_access(
    root: &StructuralWindowRoot,
    structural_types: &[StructuralTypeDeclaration],
) -> Option<StructuralAccess> {
    match root {
        StructuralWindowRoot::Parameter(param) => Some(param.access),
        StructuralWindowRoot::OwnedResult { result, .. } => {
            terminal_semantics::descriptor_results::descriptor_value_access(
                structural_types.iter(),
                result.structural_type,
                result.multiplicity,
            )
        }
        StructuralWindowRoot::OwnedBlockParameter { parameter, .. } => Some(parameter.access),
    }
}

fn arg_path_crosses_canonical_view(
    structural_types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> bool {
    (0..path.len()).any(|position| {
        terminal_semantics::runtime_structural_path_tip(
            structural_types.iter(),
            root_type,
            &path[..position],
        )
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

pub(super) fn call_site_arguments_compatible(
    callee: &AbstractFunction,
    structural_args: &[StructuralArgument],
    call_result_multiplicity: Option<terminal_psi::StructuralMultiplicity>,
    caller_roots: &DenseIdMap<PlaceId, StructuralWindowRoot>,
    structural_types: &[StructuralTypeDeclaration],
) -> bool {
    let mut param_arg_by_place: DenseIdMap<
        PlaceId,
        (&StructuralParameterDeclaration, &StructuralArgument),
    > = DenseIdMap::new();
    for (param, arg) in callee.structural_parameters.iter().zip(structural_args) {
        if let Some(param_decl) = find_structural_type(structural_types, param.structural_type)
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
            let compatible_descriptor = arg.path.is_empty()
                && caller_roots.get(&arg.place).is_some_and(|root| {
                    if root.structural_type() == param.structural_type
                        && (descriptor_has_access
                            || root_access(root, structural_types) == Some(param.access))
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
                    let root_eff = root_access(root, structural_types);
                    root_eff == Some(param.access)
                        || (root_eff == Some(StructuralAccess::MutableBorrow)
                            && param.access == StructuralAccess::SharedBorrow)
                });
            if !compatible_descriptor {
                return false;
            }
        }
        if param.access == StructuralAccess::Owned {
            let byte_size = callee
                .place_facts
                .binary_search_by_key(&param.place, |fact| fact.place)
                .ok()
                .map_or(0, |index| callee.place_facts[index].byte_size);
            if byte_size > 64 {
                return false;
            }
            if arg.path.is_empty()
                && !caller_roots
                    .get(&arg.place)
                    .is_some_and(|root| root_multiplicity(root) == param.multiplicity)
            {
                return false;
            }
        }
        param_arg_by_place.insert(param.place, (param, arg));
    }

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
                    if let Some((_, arg)) = param_arg_by_place.get(&place)
                        && !caller_roots.contains_key(&arg.place)
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralScalarFieldRead { source, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && !arg.path.is_empty()
                    {
                        let Some(root) = caller_roots.get(&arg.place) else {
                            return false;
                        };
                        if try_convert_path_to_canonical(
                            structural_types,
                            root.structural_type(),
                            &arg.path,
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
                    if let Some((_, arg)) = param_arg_by_place.get(source) {
                        if !arg.path.is_empty() && package_storage_type.is_some() {
                            return false;
                        }
                        if !arg.path.is_empty() && matches!(path, StructuralCopyPath::Case(_)) {
                            let Some(root) = caller_roots.get(&arg.place) else {
                                return false;
                            };
                            if try_convert_path_to_canonical(
                                structural_types,
                                root.structural_type(),
                                &arg.path,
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
                    if let Some((_, arg)) = param_arg_by_place.get(destination)
                        && !arg.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::ByteSequenceStore {
                    destination,
                    source,
                    ..
                } => {
                    if let Some((_, arg)) = param_arg_by_place.get(destination)
                        && !arg.path.is_empty()
                    {
                        return false;
                    }
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && !arg.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralByteSequenceFieldStore { source, .. }
                | AbstractOperation::StructuralByteViewFieldStore { source, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && !arg.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::RegisterAccess {
                    event: RegisterAccessEvent::PrefetchRead { source, .. },
                    ..
                } => {
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && !arg.path.is_empty()
                    {
                        return false;
                    }
                }
                AbstractOperation::ReturnStructural { source, .. } => {
                    if let Some((param, arg)) = param_arg_by_place.get(source)
                        && (!arg.path.is_empty()
                            || caller_roots
                                .get(&arg.place)
                                .is_none_or(|root| root.structural_type() != param.structural_type))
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
                    if let Some((param, arg)) = param_arg_by_place.get(source) {
                        let is_element_view =
                            find_structural_type(structural_types, param.structural_type)
                                .is_some_and(|decl| {
                                    matches!(decl.shape, StructuralTypeShape::ElementView { .. })
                                });
                        if !arg.path.is_empty() || is_element_view {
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
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && !arg.path.is_empty()
                        && (arg
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                            || caller_roots.get(&arg.place).is_none_or(|root| {
                                arg_path_crosses_canonical_view(
                                    structural_types,
                                    root.structural_type(),
                                    &arg.path,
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
                            && let Some((_, arg)) = param_arg_by_place.get(&source_arg.place)
                            && arg.path.iter().any(|seg| {
                                matches!(seg, StructuralPathSegment::RuntimeIndex { .. })
                            })
                        {
                            return false;
                        }
                    }
                }
                AbstractOperation::EstablishStructuralArray { elements, .. } => {
                    for source_arg in elements {
                        if let Some((_, arg)) = param_arg_by_place.get(&source_arg.place)
                            && arg.path.iter().any(|seg| {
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
                    if let Some((_, arg)) = param_arg_by_place.get(&source.place)
                        && arg
                            .path
                            .iter()
                            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
                    {
                        return false;
                    }
                }
                AbstractOperation::StructuralCaseMembership { source, .. }
                | AbstractOperation::ReleaseReference { source, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(source)
                        && arg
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
                    if structural_args.iter().any(|arg| {
                        arg.path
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
                | AbstractOperation::Call { .. }
                | AbstractOperation::IntegerConstant { .. }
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
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::PrivilegeExit { .. } => {}
                AbstractOperation::PackedIntegerUnary { source, .. }
                | AbstractOperation::PackedFloatUnary { source, .. } => {
                    if let Some((_, arg)) = param_arg_by_place.get(&source.place)
                        && arg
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
                        if let Some((_, arg)) = param_arg_by_place.get(&source.place)
                            && arg.path.iter().any(|seg| {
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
                        if let Some((_, arg)) = param_arg_by_place.get(&source.place)
                            && arg.path.iter().any(|seg| {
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
    param_arg_by_place: &DenseIdMap<
        PlaceId,
        (&StructuralParameterDeclaration, &StructuralArgument),
    >,
    caller_roots: &DenseIdMap<PlaceId, StructuralWindowRoot>,
    structural_types: &[StructuralTypeDeclaration],
) -> bool {
    let Some((param, arg)) = param_arg_by_place.get(&binding.argument.place) else {
        return true;
    };
    if arg
        .path
        .iter()
        .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
    {
        return false;
    }
    let Some(root) = caller_roots.get(&arg.place) else {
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
            StructuralWindowRoot::OwnedResult { result, .. } => {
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
            StructuralWindowRoot::OwnedBlockParameter { parameter, .. } => {
                if !matches!(
                    parameter.multiplicity,
                    terminal_psi::StructuralMultiplicity::Affine
                        | terminal_psi::StructuralMultiplicity::Unrestricted
                ) {
                    return false;
                }
            }
            StructuralWindowRoot::Parameter(caller_param) => {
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
    param_arg_by_place: &DenseIdMap<
        PlaceId,
        (&StructuralParameterDeclaration, &StructuralArgument),
    >,
) -> bool {
    for action in actions {
        match action {
            TerminalAffineCleanupAction::DiscardRoot(place)
            | TerminalAffineCleanupAction::RetireHome(place) => {
                if let Some((_, arg)) = param_arg_by_place.get(place)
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

fn collect_caller_window_roots(
    caller: &AbstractFunction,
) -> DenseIdMap<PlaceId, StructuralWindowRoot> {
    let mut roots = DenseIdMap::new();
    for param in &caller.structural_parameters {
        roots.insert(param.place, StructuralWindowRoot::Parameter(param.clone()));
    }
    for block in &caller.blocks {
        for param in &block.structural_parameters {
            let root = if param.access == StructuralAccess::Owned {
                StructuralWindowRoot::OwnedBlockParameter {
                    block: block.block,
                    parameter: param.clone(),
                }
            } else {
                StructuralWindowRoot::Parameter(param.clone())
            };
            roots.insert(param.place, root);
        }
        for operation in &block.operations {
            if let Some((op_id, result)) = operation_structural_result(operation) {
                roots.insert(
                    result.place,
                    StructuralWindowRoot::OwnedResult {
                        producer: op_id,
                        result: result.clone(),
                    },
                );
            }
        }
    }
    roots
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
        | AbstractOperation::Call { .. }
        | AbstractOperation::IntegerConstant { .. }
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
