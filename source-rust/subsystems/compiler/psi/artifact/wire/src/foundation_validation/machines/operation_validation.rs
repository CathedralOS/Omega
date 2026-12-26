// Validates structural paths, parameter/qualification rosters, call arguments, and claim
// actions, and dispatches per-`OperationKind` foundation checks.

use super::super::*;

pub(crate) fn validate_structural_path(
    module: &TerminalModule,
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<StructuralTypeId, CodecError> {
    if path
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::RepresentationView { .. }))
    {
        return malformed("returned-origin interpretation is not an operand or owned path");
    }
    validate_reference_origin_path(module, structural_type, path)
}

pub(crate) fn validate_reference_origin_family(
    module: &TerminalModule,
    structural_type: StructuralTypeId,
    path: &[ReferenceOriginProjection],
) -> Result<StructuralTypeId, CodecError> {
    reference_origin_type(module.types.structural_types.iter(), structural_type, path).ok_or(
        CodecError::MalformedStructuralFoundation(
            "reference origin has an invalid typed projection",
        ),
    )
}

fn validate_reference_origin_path(
    module: &TerminalModule,
    mut structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<StructuralTypeId, CodecError> {
    if let Some(endpoint) =
        runtime_structural_path_tip(module.types.structural_types.iter(), structural_type, path)
    {
        return Ok(endpoint.id);
    }
    if let Some(endpoint) = primitive_projection_declaration(
        module.types.structural_types.iter(),
        structural_type,
        path,
    ) {
        return Ok(endpoint);
    }
    let mut payload_fields = None;
    for segment in path {
        let Some(declaration) = module.structural_type(structural_type) else {
            return malformed("structural path has an unknown structural type");
        };
        if let StructuralPathSegment::Case(case) = segment {
            if payload_fields.is_some() {
                return malformed("structural case path requires its payload field");
            }
            let Some(cases) = declaration.shape.sum_cases() else {
                return malformed("structural case path requires a sum");
            };
            let Some(selected) = find_structural_case(cases, *case) else {
                return malformed("structural path has an unknown case");
            };
            payload_fields = Some(selected.fields.as_slice());
            continue;
        }
        if payload_fields.is_some() && !matches!(segment, StructuralPathSegment::Field(_)) {
            return malformed("structural case path requires its payload field");
        }
        structural_type = match (segment, &declaration.shape) {
            (
                _,
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::TypeParameter,
            ) => {
                return malformed("opaque contents have no guest-visible storage projection");
            }
            (StructuralPathSegment::AllElements, _) => {
                return malformed("universal qualification is not an executable storage path");
            }
            (
                StructuralPathSegment::RepresentationView {
                    structural_type: view,
                    stored_scalar,
                },
                shape,
            ) => {
                if matches!(
                    shape,
                    StructuralTypeShape::Reference { .. } | StructuralTypeShape::AtomicCell(_)
                ) {
                    return malformed(
                        "storage interpretation cannot replace descriptor or atomic storage authority",
                    );
                }
                if let Some(scalar) = stored_scalar {
                    module
                        .execution
                        .callables
                        .validate_scalar_type(*scalar)
                        .map_err(CodecError::MalformedStructuralFoundation)?;
                }
                let Some(view) = representation_view_declaration(
                    module.types.structural_types.iter(),
                    *view,
                    *stored_scalar,
                ) else {
                    return malformed(
                        "storage interpretation has an unknown or incompatible declaration",
                    );
                };
                view.id
            }
            (StructuralPathSegment::Case(_), _) => {
                return malformed("structural case path requires its payload field");
            }
            (StructuralPathSegment::FixedRange { .. }, _) => {
                return malformed("fixed byte ranges require call-scoped byte-view custody");
            }
            (StructuralPathSegment::Referent, StructuralTypeShape::Reference { referent, .. }) => {
                *referent
            }
            (StructuralPathSegment::Referent, _) => structural_type,
            (_, StructuralTypeShape::Reference { .. }) => {
                return malformed("referent projection requires a reference carrier");
            }
            (StructuralPathSegment::Field(identity), shape) => {
                let fields = match payload_fields.take() {
                    Some(fields) => fields,
                    None => match shape.direct_fields() {
                        Some(fields) => fields,
                        None => {
                            return malformed(
                                "structural field path requires a record or case payload",
                            );
                        }
                    },
                };
                if identity.is_absent() {
                    return malformed("structural path field identity cannot be empty");
                }
                let Some(field) = field_by_identity(fields, *identity) else {
                    return malformed("structural path has an unknown structural field");
                };
                if field.relevance.is_erased() {
                    return malformed("structural path cannot select an erased structural field");
                }
                if let StructuralFieldType::Structural(next) = &field.field_type {
                    *next
                } else {
                    let Some(declaration) =
                        field.field_type.canonical_leaf_type().and_then(|leaf| {
                            leaf.leaf_declaration(module.types.structural_types.iter())
                        })
                    else {
                        return malformed("structural path must retain structural custody");
                    };
                    declaration.id
                }
            }
            (
                StructuralPathSegment::FixedIndex(index),
                StructuralTypeShape::FixedArray { element, length },
            ) => {
                let Some(length) = length.literal() else {
                    return malformed("fixed-index validation requires a closed array extent");
                };
                if *index >= length {
                    return malformed("structural path fixed index is out of bounds");
                }
                *element
            }
            (
                StructuralPathSegment::RuntimeIndex { .. },
                StructuralTypeShape::FixedArray { element, .. },
            ) => *element,
            (
                StructuralPathSegment::FixedIndex(_),
                StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. },
            ) => return malformed("structural path fixed index requires a fixed-array type"),
            (
                StructuralPathSegment::RuntimeIndex { .. },
                StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. },
            ) => return malformed("structural path runtime index requires a fixed-array type"),
            (_, StructuralTypeShape::Sum { .. }) => {
                return malformed("structural path cannot traverse a payload-less sum");
            }
            (_, StructuralTypeShape::PrimitiveScalar(_)) => {
                return malformed("primitive-scalar structural type has no projected children");
            }
            (_, StructuralTypeShape::AtomicCell(_)) => {
                return malformed("atomic-cell structural type has no projected children");
            }
            (_, StructuralTypeShape::ByteSequence(_)) => {
                return malformed("byte-sequence structural type has no projected children");
            }
            (
                StructuralPathSegment::FixedIndex(_),
                StructuralTypeShape::ElementView { element, .. },
            ) => *element,
            (
                StructuralPathSegment::RuntimeIndex { .. },
                StructuralTypeShape::ElementView { element, .. },
            ) => *element,
        };
    }
    if payload_fields.is_some() {
        return malformed("structural case path requires its payload field");
    }
    Ok(structural_type)
}

pub(in crate::foundation_validation) fn validate_structural_parameters(
    module: &TerminalModule,
    parameters: &[StructuralParameterDeclaration],
) -> Result<(), CodecError> {
    for (index, parameter) in parameters.iter().enumerate() {
        if parameters[..index]
            .iter()
            .any(|previous| previous.place == parameter.place)
        {
            return malformed("structural parameters reuse a place identity");
        }
        if !has_structural_type(module, parameter.structural_type) {
            return malformed("structural parameter references an unknown type");
        }
        if parameter.access == StructuralAccess::Owned
            && contains_access_carrier(module, parameter.structural_type)
        {
            return malformed("ordinary owned parameters cannot receive placed custody");
        }
        validate_structural_qualifications(
            module,
            parameter.structural_type,
            &parameter.qualifications,
            &parameter.projected_qualifications,
        )?;
    }
    Ok(())
}

pub(crate) fn operation_foundation_error(
    module: &TerminalModule,
    machine: &TerminalMachine,
    block: BlockId,
    operation: &Operation,
    error: CodecError,
) -> CodecError {
    let CodecError::MalformedStructuralFoundation(reason) = error else {
        return error;
    };
    let declaration = machine.declaration.as_ref();
    CodecError::MalformedOperationFoundation {
        machine: declaration
            .and_then(|declaration| module.identities.text(declaration.machine.identity()))
            .map(Box::<str>::from)
            .unwrap_or_else(|| format!("{:?}", machine.id).into()),
        state: declaration
            .and_then(|declaration| module.identities.text(declaration.state.identity()))
            .unwrap_or("synthetic")
            .into(),
        block,
        operation: operation.id,
        reason,
    }
}

pub(in crate::foundation_validation) fn validate_operation_foundation(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    previous: Option<&Operation>,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    if let OperationKind::SelectMachine { descriptor } = operation.kind {
        let selected = module.execution.callables.descriptor(descriptor).ok_or(
            CodecError::MalformedStructuralFoundation(
                "machine selection has no retained descriptor",
            ),
        )?;
        if operation.result.scalar().map(|result| result.scalar_type)
            != Some(semantic_vocabulary::ScalarType::Callable(selected.contract))
            || module
                .execution
                .callables
                .contract(selected.contract)
                .is_none()
            || module.machine(selected.machine).is_none()
        {
            return malformed(
                "machine selection changes its retained callable contract or named body",
            );
        }
    }
    if operation.required_contract.is_some() && operation.module_invocation().is_none() {
        return malformed(
            "public requirement contract is attached to an operation that is not a module call",
        );
    }
    if let Err(reason) = terminal_semantics::scalar_application_read_equation(
        &module.scalars.scalar_applications,
        operation,
    ) {
        return malformed(reason);
    }
    if operation
        .kind
        .structural_projections()
        .iter()
        .any(|projection| {
            projection
                .path
                .iter()
                .any(|segment| matches!(segment, StructuralPathSegment::RepresentationView { .. }))
        })
    {
        return malformed("returned-origin interpretation is not an executable projection");
    }
    if let Some(result) = operation.result.structural() {
        if contains_access_carrier(module, result.structural_type) {
            return malformed("ordinary value production cannot establish placed custody");
        }
        validate_structural_qualifications(
            module,
            result.structural_type,
            &result.qualifications,
            &result.projected_qualifications,
        )?;
    }
    match &operation.kind {
        OperationKind::CpuSupports { .. } => {
            if operation.result.scalar().map(|result| result.scalar_type)
                != Some(semantic_vocabulary::ScalarType::Boolean)
            {
                return malformed("CPU feature query must produce a Boolean scalar");
            }
        }
        OperationKind::BorrowAt { .. } | OperationKind::UpgradeMutability { .. } => {
            storage_foundations::validate_native_borrow(module, machine, operation)?
        }
        OperationKind::EstablishAccessReference { .. } => {
            storage_foundations::validate_establish_access_reference(module, machine, operation)?
        }
        OperationKind::EstablishReference { .. } => {
            storage_foundations::validate_establish_reference(module, machine, operation)?
        }
        OperationKind::ReleaseReference { .. } => {
            storage_foundations::validate_release_reference(module, machine, operation)?
        }
        OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::AtomicFence { .. } => {
            if operation.result != OperationResult::Unit {
                return malformed("storage or fence operation requires Unit");
            }
        }
        OperationKind::ByteSequenceWrite { .. } => {
            storage_foundations::validate_byte_sequence_write(module, machine, operation)?
        }
        OperationKind::StructuralByteSequenceFieldStore { .. } => {
            storage_foundations::validate_structural_byte_sequence_field_store(
                module, machine, operation,
            )?
        }
        OperationKind::StructuralByteViewFieldStore { .. } => {
            storage_foundations::validate_structural_byte_view_field_store(
                module, machine, operation,
            )?
        }
        OperationKind::StructuralByteSequenceFieldLength { .. } => {
            storage_foundations::validate_unsigned_result(
                operation,
                64,
                "byte field length requires an unsigned 64-bit scalar result",
            )?
        }
        OperationKind::StructuralByteSequenceFieldRead { .. } => {
            storage_foundations::validate_unsigned_result(
                operation,
                8,
                "byte-sequence read requires an unsigned 8-bit scalar result",
            )?
        }
        OperationKind::ByteSequenceRead { .. } => {
            storage_foundations::validate_byte_sequence_read(module, machine, operation)?
        }
        OperationKind::ByteSequenceSubslice { .. } => {
            storage_foundations::validate_byte_sequence_subslice(module, machine, operation)?
        }
        OperationKind::EstablishElementView { .. } => {
            storage_foundations::validate_establish_element_view(analyses, machine, operation)?
        }
        OperationKind::EstablishActivationClaim { committed, .. } => {
            if !is_fixed_u64(declared_scalar_type(machine, *committed)) {
                return malformed(
                    "activation committed extent must be an unsigned fixed 64-bit value",
                );
            }
            terminal_semantics::activation_storage::activation_claim_shape(module, operation)
                .map_err(CodecError::MalformedStructuralFoundation)?;
        }
        OperationKind::ReleaseActivationClaim { source, .. } => {
            if operation.result != OperationResult::Unit || source.access != StructuralAccess::Owned
            {
                return malformed(
                    "activation release requires one owned claim and Unit completion",
                );
            }
        }
        OperationKind::SplitActivationClaim {
            source,
            committed_at,
            ..
        } => {
            if operation.result.structural().is_none()
                || source.access != StructuralAccess::Owned
                || !is_fixed_u64(declared_scalar_type(machine, *committed_at))
            {
                return malformed(
                    "activation split requires one owned claim and an unsigned fixed 64-bit cut",
                );
            }
        }
        OperationKind::MergeActivationClaim { lower, upper, .. } => {
            if operation.result.structural().is_none()
                || lower.access != StructuralAccess::Owned
                || upper.access != StructuralAccess::Owned
            {
                return malformed("activation merge requires two owned claims");
            }
        }
        OperationKind::EstablishMutableElementView { .. } => {
            storage_foundations::validate_establish_mutable_element_view(
                analyses, machine, operation,
            )?
        }
        OperationKind::FixedArrayLength { source } => {
            terminal_semantics::fixed_array_length(analyses.types(), machine, operation)
                .map_err(CodecError::MalformedStructuralFoundation)?;
            let owner = terminal_semantics::structural_argument_source(machine, source.place, 0)
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "fixed-array length has no source declaration",
                ))?;
            if !terminal_semantics::reference_source_projection_accessible(
                module.types.structural_types.iter(),
                owner.structural_type,
                owner.multiplicity,
                owner.access,
                &source.path,
                source.access,
            ) {
                return malformed("fixed-array length source does not permit the requested read");
            }
        }
        OperationKind::ElementViewLength { .. } => {
            storage_foundations::validate_element_view_length(module, machine, operation)?
        }
        OperationKind::ElementViewRead { .. } => {
            storage_foundations::validate_element_view_read(module, machine, operation, previous)?
        }
        OperationKind::ElementViewSubslice { .. } => {
            storage_foundations::validate_element_view_subslice(
                analyses, machine, operation, previous,
            )?
        }
        OperationKind::ElementViewFixedArray { .. } => {
            storage_foundations::validate_element_view_fixed_array(
                module, machine, operation, previous,
            )?
        }
        OperationKind::ElementViewWrite {
            destination,
            path,
            index,
            obligation,
            ..
        } => {
            if operation.result != OperationResult::Unit {
                return malformed("element-view write requires a Unit result");
            }
            let root = terminal_payload_contract(machine, destination.place).ok_or(
                CodecError::MalformedStructuralFoundation("element-view write root is absent"),
            )?;
            if !root.qualifications.is_empty() || !root.projected_qualifications.is_empty() {
                let mut written = Vec::with_capacity(destination.path.len() + 1 + path.len());
                written.extend(destination.path.iter().cloned());
                written.push(StructuralPathSegment::RuntimeIndex {
                    index: *index,
                    obligation: *obligation,
                });
                written.extend(path.iter().cloned());
                if !structural_memberships_disjoint_from_write(
                    &root.qualifications,
                    &root.projected_qualifications,
                    &written,
                ) {
                    return malformed(
                        "element-view scalar write overlaps qualifications it does not restore",
                    );
                }
            }
        }
        OperationKind::StructuralCaseMembership { .. } => {
            storage_foundations::validate_structural_case_membership(operation)?
        }
        structural_leaf_copy_pair_pattern!() => {
            storage_foundations::validate_structural_leaf_copy(analyses, machine, operation)?
        }
        OperationKind::DecomposeStructuralValue { subject } => {
            if operation.result != OperationResult::Unit
                || subject.access != terminal_psi::StructuralAccess::Owned
                || subject.path.contains(&StructuralPathSegment::Referent)
            {
                return malformed(
                    "consuming decomposition requires a Unit result and an owned subject",
                );
            }
            terminal_semantics::nominal_cleanup::decomposition(module, machine.id, subject)
                .map_err(CodecError::MalformedStructuralFoundation)?;
        }
        OperationKind::MoveStructuralValue { .. } => {
            storage_foundations::validate_move_structural_value(analyses, machine, operation)?
        }
        OperationKind::TransformContent { .. } => {
            terminal_semantics::content_transformations::validate_shape(module, machine, operation)
                .map_err(CodecError::MalformedStructuralFoundation)?;
        }
        OperationKind::ByteSequenceLength { .. } => {
            storage_foundations::validate_byte_sequence_length(module, machine, operation)?
        }
        OperationKind::WriteOnlyPrimitiveStore { .. } => {
            storage_foundations::validate_write_only_primitive_store(module, machine, operation)?
        }
        OperationKind::StructuralScalarFieldStore { .. } => {
            storage_foundations::validate_structural_scalar_field_store(
                module,
                machine,
                operation,
                analyses
                    .package_sites()
                    .map_err(CodecError::MalformedStructuralFoundation)?,
            )?
        }
        OperationKind::MoveStructuralField { .. } => {
            storage_foundations::validate_move_structural_field(
                module,
                machine,
                operation,
                analyses
                    .package_sites()
                    .map_err(CodecError::MalformedStructuralFoundation)?,
            )?
        }
        OperationKind::StoreStructuralField { .. } => {
            storage_foundations::validate_store_structural_field(
                module,
                machine,
                operation,
                analyses
                    .package_sites()
                    .map_err(CodecError::MalformedStructuralFoundation)?,
            )?
        }
        OperationKind::ScalarStructuralField { .. }
        | OperationKind::BooleanStructuralField { .. } => {
            storage_foundations::validate_scalar_structural_field(module, machine, operation)?
        }
        OperationKind::PackedIntegerBinary { .. }
        | OperationKind::PackedIntegerUnary { .. }
        | OperationKind::PackedIntegerTernary { .. } => {
            value_foundations::validate_packed_integer(module, machine, operation)?
        }
        OperationKind::PackedFloatUnary { .. }
        | OperationKind::PackedFloatBinary { .. }
        | OperationKind::PackedFloatTernary { .. } => {
            value_foundations::validate_packed_float(module, machine, operation)?
        }
        OperationKind::EstablishScalarArray { .. } => {
            value_foundations::validate_establish_scalar_array(
                module,
                machine,
                operation,
                scalar_index,
            )?
        }
        OperationKind::EstablishScalarCase { .. } => {
            value_foundations::validate_establish_scalar_case(module, machine, operation)?
        }
        OperationKind::EstablishByteSequenceConcatenation { .. } => {
            value_foundations::validate_establish_byte_sequence_concatenation(
                module, machine, operation,
            )?
        }
        OperationKind::EstablishByteSequenceLiteral { .. } => {
            value_foundations::validate_establish_byte_sequence_literal(module, machine, operation)?
        }
        OperationKind::CallUnit { .. } => validate_call_unit(module, operation)?,
        OperationKind::CallMachine { .. } => validate_call_machine(
            module,
            machine,
            operation,
            analyses
                .package_sites()
                .map_err(CodecError::MalformedStructuralFoundation)?,
        )?,
        OperationKind::CallStructuralScalar { .. } => {
            validate_call_structural_scalar(module, operation)?
        }
        call_structural_pair_pattern!(..) => {
            validate_call_structural(analyses, machine, operation)?
        }
        OperationKind::BoundaryCall { .. } => validate_boundary_call(module, machine, operation)?,
        OperationKind::PortWrite { .. } => validate_port_write(module, operation)?,
        OperationKind::ActivateTaskRegister { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReloadSegmentDescriptors { .. }
        | OperationKind::ReadSegmentSelector { .. } => {
            storage_foundations::validate_descriptor_operation(module, machine, operation)?
        }
        OperationKind::GlobalDescriptorTable { .. } => {
            storage_foundations::validate_global_descriptor_table(module, machine, operation)?
        }
        OperationKind::FxState { .. } => {
            storage_foundations::validate_fx_state(module, machine, operation)?
        }
        OperationKind::RegisterAccess { .. } => {
            validate_register_access(module, machine, operation)?
        }
        OperationKind::EstablishZeroedStructural { .. } => {
            value_foundations::validate_establish_zeroed_structural(module, machine, operation)?
        }
        OperationKind::EstablishStructuralLocal { .. } => {
            value_foundations::validate_establish_structural_local(module, machine, operation)?
        }
        OperationKind::EstablishTrivialAffineLocal { .. } => {
            value_foundations::validate_establish_trivial_affine_local(module, machine, operation)?
        }
        OperationKind::EstablishStructuralArray { .. } => {
            value_foundations::validate_establish_structural_array(module, machine, operation)?
        }
        OperationKind::EstablishNativeCodeLayout { .. } => {
            value_foundations::validate_native_code_layout(module, machine, operation)?;
        }
        OperationKind::MachineAddress { .. } => {
            value_foundations::validate_machine_address(module, operation)?;
        }
        OperationKind::EstablishRecord { .. } => value_foundations::validate_establish_record(
            module,
            machine,
            operation,
            analyses
                .package_sites()
                .map_err(CodecError::MalformedStructuralFoundation)?,
        )?,
        OperationKind::EstablishStructuralCase { .. } => {
            value_foundations::validate_establish_structural_case(module, machine, operation)?
        }
        OperationKind::EstablishPrimitiveLocal { .. } => {
            value_foundations::validate_establish_primitive_local(module, machine, operation)?
        }
        OperationKind::Call { .. } => {
            if !matches!(operation.result, OperationResult::Scalar(_)) {
                return malformed("scalar call declares a Unit result");
            }
        }
        OperationKind::AtomicAccess {
            place,
            path,
            event,
            resident_obligation,
        } => {
            if !event.ordering_is_legal() {
                return malformed("atomic access has an illegal ordering");
            }
            let root = structural_place_type(machine, *place).ok_or({
                CodecError::MalformedStructuralFoundation("atomic location has no declared root")
            })?;
            let cell = terminal_semantics::atomic_cell_type(
                module.types.structural_types.iter(),
                root,
                path,
            )
            .ok_or({
                CodecError::MalformedStructuralFoundation("atomic location is not an atomic cell")
            })?;
            if !event.supports_cell(cell) {
                return malformed("atomic event is not admitted for the carrier");
            }
            let resident = cell.scalar_type();
            let bounded = cell.bounds().is_some();
            if resident_obligation.is_some() != (bounded && event.modifies_resident()) {
                return malformed(
                    "atomic resident establishment obligation disagrees with its declaration and event",
                );
            }
            if event
                .operands()
                .iter()
                .any(|value| declared_scalar_type(machine, *value) != Some(resident))
            {
                return malformed("atomic operand differs from the exact resident type");
            }
            let once = matches!(event, AtomicAccessEvent::CompareExchangeOnce { .. });
            let shape_matches = match &operation.result {
                OperationResult::Scalar(result) => {
                    !once && event.observes_resident() && result.scalar_type == resident
                }
                OperationResult::Unit => !event.observes_resident(),
                OperationResult::Structural(result) => {
                    event.single_attempt_custody().is_some_and(|custody| {
                        terminal_psi::types::atomic_once_result_is_plain(result, custody)
                    }) && module.structural_type(result.structural_type).is_some_and(
                        |declaration| {
                            event.single_attempt_custody().is_some_and(|custody| {
                                atomic_once_outcome_cases(declaration, resident, custody).is_some()
                            })
                        },
                    )
                }
            };
            if !shape_matches {
                return malformed("atomic access result disagrees with its event");
            }
        }
        OperationKind::ReadScalarApplication { .. }
        | OperationKind::StorageAddress { .. }
        | OperationKind::StorageAlignment { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerExactCast { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::ExactIntegerShiftLeft { .. }
        | OperationKind::ExactIntegerShiftRight { .. }
        | OperationKind::ExactIntegerAdd { .. }
        | OperationKind::ExactIntegerSubtract { .. }
        | OperationKind::ExactIntegerMultiply { .. }
        | OperationKind::ExactIntegerDivide { .. }
        | OperationKind::ExactIntegerRemainder { .. }
        | OperationKind::WrappingIntegerDivide { .. }
        | OperationKind::WrappingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerDivide { .. }
        | OperationKind::SaturatingIntegerRemainder { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::SaturatingIntegerMultiply { .. }
        | OperationKind::TrappingInteger { .. } => {
            if !matches!(operation.result, OperationResult::Scalar(_)) {
                return malformed("scalar operation declares a Unit result");
            }
            terminal_semantics::validate_goal_free_scalar_leaf_types(operation, scalar_index)
                .map_err(|error| {
                    use terminal_semantics::OperationSemanticError;
                    let message = if matches!(error, OperationSemanticError::UnknownValue(_)) {
                        "scalar leaf operand has no unique declared value"
                    } else if matches!(error, OperationSemanticError::ResultShapeMismatch(_)) {
                        "scalar leaf result type disagrees with its operation"
                    } else {
                        "scalar leaf operand types disagree with its operation"
                    };
                    CodecError::MalformedStructuralFoundation(message)
                })?;
        }
    }
    Ok(())
}

pub(in crate::foundation_validation) fn validate_structural_qualifications(
    module: &TerminalModule,
    structural_type: StructuralTypeId,
    whole: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
) -> Result<(), CodecError> {
    if whole.is_empty() && projected.is_empty() {
        return Ok(());
    }
    if !strictly_increasing(whole.iter().copied()) || !strictly_increasing(projected.iter()) {
        return malformed("structural qualifications are noncanonical");
    }
    for (domain, carrier) in whole
        .iter()
        .map(|domain| (*domain, Ok(structural_type)))
        .chain(projected.iter().map(|row| {
            (
                row.domain,
                if row.path.is_empty() {
                    malformed("projected qualification requires a child path")
                } else {
                    qualification_path_carrier(
                        module.types.structural_types.iter(),
                        structural_type,
                        &row.path,
                    )
                    .ok_or(CodecError::MalformedStructuralFoundation(
                        "qualification pattern has no exact carrier",
                    ))
                },
            )
        }))
    {
        let carrier = carrier?;
        let Some(declaration) = module.structural_domain(domain) else {
            return malformed("structural qualification references an unknown domain");
        };
        if declaration.carrier != carrier {
            return malformed("structural qualification has the wrong carrier");
        }
    }
    Ok(())
}

pub(in crate::foundation_validation) fn callee_exact_payloadless_return(
    callee: &TerminalMachine,
) -> bool {
    let Some(result) = callee.result.structural() else {
        return false;
    };
    let mut has_return = false;
    for block in &callee.blocks {
        let Terminator::ReturnStructural {
            source,
            returned_claims,
            ..
        } = &block.terminator
        else {
            continue;
        };
        has_return = true;
        if !returned_claims.is_empty() {
            return false;
        }
        let Some(producer) = callee.structural_places.iter().find_map(|place| {
            (place.id == *source)
                .then_some(place.kind)
                .and_then(|kind| {
                    if let StructuralPlaceKind::OperationResult {
                        producer,
                        structural_type,
                    } = kind
                        && structural_type == result.structural_type
                    {
                        Some(producer)
                    } else {
                        None
                    }
                })
        }) else {
            return false;
        };
        let Some(operation) = callee.operation(producer) else {
            return false;
        };
        if !matches!(&operation.kind, OperationKind::EstablishScalarCase { fields, .. } if fields.is_empty())
            || !operation
                .result
                .structural()
                .is_some_and(|operation_result| {
                    operation_result.place == *source
                        && operation_result.structural_type == result.structural_type
                        && operation_result.multiplicity == StructuralMultiplicity::Unrestricted
                        && operation_result.qualifications.is_empty()
                        && operation_result.claims.is_empty()
                })
        {
            return false;
        }
    }
    has_return
        && callee.operations().all(|operation| {
            !matches!(
                operation.kind,
                OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::BoundaryCall { .. }
            )
        })
}

#[derive(Clone, Copy)]
pub(in crate::foundation_validation) enum StructuralArgumentPresentation {
    Ordinary, // Call to an internal machine; allows bounded byte owners and mutable field views.
    Boundary, // Call to an external boundary machine; permits boundary buffer capacity views.
}

pub(in crate::foundation_validation) fn validate_structural_arguments(
    module: &TerminalModule,
    machine: &TerminalMachine,
    arguments: &[StructuralArgument],
    expected: &[StructuralParameterDeclaration],
    presentation: StructuralArgumentPresentation,
) -> Result<(), CodecError> {
    for (argument, expected) in arguments.iter().zip(expected) {
        scalar_fields::validate_primitive_reference_presentation(
            module,
            machine,
            argument.place,
            &argument.path,
            expected.access,
        )?;
        if expected.access == StructuralAccess::Owned
            && contains_access_carrier(module, expected.structural_type)
        {
            return malformed("ordinary owned call transport cannot carry placed custody");
        }
        let Some(actual_type) = structural_place_type(machine, argument.place) else {
            return malformed("structural argument references an unknown structural place");
        };
        let parameter = machine.signature_structural_parameter(argument.place);
        let result = machine
            .producing_operation(argument.place)
            .and_then(|(operation, _)| operation.result.structural())
            .filter(|result| result.place == argument.place);
        let owned_array_payload =
            scalar_array_leaf_shape(module.types.structural_types.iter(), actual_type).is_some()
                && (parameter.is_some_and(|parameter| {
                    parameter.access == StructuralAccess::Owned
                        && parameter.multiplicity == StructuralMultiplicity::Unrestricted
                }) || result.is_some());
        let source = terminal_semantics::structural_argument_source(
            machine,
            argument.place,
            expected.position,
        );
        let backing = source.as_deref();
        if owned_array_payload {
            let payload_loan =
                argument.access == expected.access && argument.access != StructuralAccess::Owned;
            // Borrowing the whole array keeps the membership of every scalar
            // element on the same storage, including across a mutable loan.
            let same_element_loan = payload_loan
                && argument.path.is_empty()
                && !expected.projected_qualifications.is_empty()
                && backing.is_some_and(|source| {
                    source.structural_type == expected.structural_type
                        && source.qualifications == expected.qualifications
                        && source.projected_qualifications == expected.projected_qualifications
                        && source.additional_input_qualifications
                            == expected.additional_input_qualifications
                })
                && terminal_semantics::scalar_qualifications::scalar_array_leaf_projection(
                    module,
                    actual_type,
                )
                .is_some_and(|(_, path)| {
                    expected
                        .projected_qualifications
                        .iter()
                        .all(|row| row.path.as_ref() == path.as_slice())
                });
            let supported = |carrier, whole: &[_], projected: &[_]| {
                projected.is_empty()
                    || same_element_loan
                    || payload_loan
                        && pure_byte_qualifications(
                            module.types.structural_types.iter(),
                            module.types.structural_domains.iter(),
                            carrier,
                            whole,
                            projected,
                        )
            };
            let plain_source = parameter.is_some_and(|parameter| {
                parameter.access == StructuralAccess::Owned
                    && parameter.multiplicity == StructuralMultiplicity::Unrestricted
                    && supported(
                        actual_type,
                        &parameter.qualifications,
                        &parameter.projected_qualifications,
                    )
            }) || result.is_some_and(|result| {
                result.multiplicity == StructuralMultiplicity::Unrestricted
                    && supported(
                        actual_type,
                        &result.qualifications,
                        &result.projected_qualifications,
                    )
                    && result.claims.is_empty()
            });
            let admitted_access = matches!(
                (argument.access, expected.access),
                (StructuralAccess::Owned, StructuralAccess::Owned)
            ) || payload_loan;
            if !plain_source
                || !admitted_access
                || (!payload_loan
                    && argument
                        .path
                        .iter()
                        .any(|segment| !matches!(segment, StructuralPathSegment::FixedIndex(_))))
                || expected.multiplicity != StructuralMultiplicity::Unrestricted
                || !supported(
                    expected.structural_type,
                    &expected.qualifications,
                    &expected.projected_qualifications,
                )
                || has_entry_claims(machine, argument.place)
            {
                return malformed(
                    "primitive-array argument requires owned element selection or loan custody",
                );
            }
        }
        let no_result_claims = !result.is_some_and(|result| {
            !result.claims.is_empty() || !result.qualification_establishments.is_empty()
        }) && !has_entry_claims(machine, argument.place);
        if no_result_claims
            && backing.is_some_and(|actual| {
                fixed_byte_array_loan(
                    module.types.structural_types.iter(),
                    module.types.structural_domains.iter(),
                    actual,
                    argument,
                    expected,
                )
                .is_some()
                    || fixed_element_array_extent(
                        module.types.structural_types.iter(),
                        actual,
                        argument,
                        expected,
                    )
                    .is_some()
                    || (matches!(presentation, StructuralArgumentPresentation::Ordinary)
                        && bounded_byte_owner_capacity(module, actual, argument, expected)
                            .is_some())
            })
        {
            continue;
        }
        let inline_byte_view = match presentation {
            StructuralArgumentPresentation::Boundary => true,
            StructuralArgumentPresentation::Ordinary => {
                expected.multiplicity == StructuralMultiplicity::Unrestricted
                    && !argument.path.is_empty()
                    && argument
                        .path
                        .iter()
                        .all(|segment| matches!(segment, StructuralPathSegment::Field(_)))
                    && parameter.is_some_and(|parameter| {
                        parameter.access == StructuralAccess::MutableBorrow
                            && parameter.multiplicity == StructuralMultiplicity::Unrestricted
                    })
            }
        };
        if inline_byte_view
            && boundary_buffer_capacity(
                module.types.structural_types.iter(),
                actual_type,
                argument,
                expected,
            )
            .is_some()
        {
            continue;
        }
        let shared_byte_field_loan = shared_boundary_buffer_capacity(
            module.types.structural_types.iter(),
            actual_type,
            argument,
            expected,
        )
        .is_some()
            && expected.multiplicity == StructuralMultiplicity::Unrestricted;
        if shared_byte_field_loan {
            continue;
        }
        if stored_view_field_presentation(
            module.types.structural_types.iter(),
            actual_type,
            argument,
            expected,
        )
        .is_some()
        {
            continue;
        }
        if owned_byte_view_presentation(module, machine, argument, expected) {
            continue;
        }
        let borrowed_endpoint = (argument.access == expected.access
            && argument.access != StructuralAccess::Owned)
            .then(|| {
                borrowed_primitive_projection_declaration(
                    module.types.structural_types.iter(),
                    actual_type,
                    &argument.path,
                    Some(expected.structural_type),
                )
            })
            .flatten();
        let actual_type = match borrowed_endpoint {
            Some(endpoint) => endpoint,
            None => validate_structural_path(module, actual_type, &argument.path)?,
        };
        if actual_type != expected.structural_type
            && !(argument.access == expected.access
                && argument.access != StructuralAccess::Owned
                && borrowed_referent_matches(
                    module.types.structural_types.iter(),
                    actual_type,
                    expected.structural_type,
                ))
        {
            return malformed("structural argument has the wrong concrete type");
        }
    }
    Ok(())
}

fn owned_byte_view_presentation(
    module: &TerminalModule,
    machine: &TerminalMachine,
    argument: &StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> bool {
    if !argument.path.is_empty()
        || argument.access != StructuralAccess::SharedBorrow
        || expected.access != StructuralAccess::SharedBorrow
        || expected.multiplicity != StructuralMultiplicity::Unrestricted
        || !expected.projected_qualifications.is_empty()
        || !module
            .structural_type(expected.structural_type)
            .is_some_and(|declaration| {
                matches!(
                    declaration.shape,
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                        access: None | Some(StructuralAccess::SharedBorrow),
                    })
                )
            })
        || has_entry_claims(machine, argument.place)
        || byte_owned_result_predicates(module, machine, argument.place).is_none()
    {
        return false;
    }
    let Some(required) = byte_parameter_predicates(module, expected) else {
        return false;
    };
    byte_sequence_source_predicates(module, machine, argument.place)
        .is_some_and(|available| available.implies(required))
}

pub(in crate::foundation_validation) fn structural_place_type(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<StructuralTypeId> {
    machine
        .structural_parameters
        .iter()
        .find_map(|parameter| (parameter.place == place).then_some(parameter.structural_type))
        .or_else(|| {
            machine.structural_places.iter().find_map(|declaration| {
                if declaration.id != place {
                    return None;
                }
                match declaration.kind {
                    StructuralPlaceKind::BlockParameter { block, position } => machine
                        .block(&block)?
                        .structural_parameters
                        .get(position as usize)
                        .filter(|parameter| parameter.place == place)
                        .map(|parameter| parameter.structural_type),
                    StructuralPlaceKind::ByteSequenceLiteral {
                        structural_type, ..
                    }
                    | StructuralPlaceKind::TrivialAffineLocal {
                        structural_type, ..
                    }
                    | StructuralPlaceKind::OperationResult {
                        structural_type, ..
                    } => Some(structural_type),
                    StructuralPlaceKind::Parameter { .. }
                    | StructuralPlaceKind::ProviderAttachment { .. }
                    | StructuralPlaceKind::Result => None,
                }
            })
        })
}

pub(in crate::foundation_validation) fn is_owned_cleanup_operation_result(
    machine: &TerminalMachine,
    place: PlaceId,
) -> bool {
    let mut places = machine
        .structural_places
        .iter()
        .filter(|candidate| candidate.id == place);
    let Some(declaration) = places.next() else {
        return false;
    };
    if places.next().is_some() {
        return false;
    }
    let StructuralPlaceKind::OperationResult {
        producer,
        structural_type,
    } = declaration.kind
    else {
        return false;
    };
    let mut operations = machine
        .operations()
        .filter(|operation| operation.id == producer);
    let Some(operation) = operations.next() else {
        return false;
    };
    if operations.next().is_some() {
        return false;
    }
    operation.result.as_structural().is_some_and(|result| {
        result.place == place
            && result.structural_type == structural_type
            && matches!(
                result.multiplicity,
                StructuralMultiplicity::Affine | StructuralMultiplicity::Linear
            )
    })
}

pub(in crate::foundation_validation) fn validate_claim_actions(
    machine: &TerminalMachine,
    arguments: &[StructuralArgument],
    claims: impl Iterator<Item = (ClaimId, u32)>,
) -> Result<(), CodecError> {
    let mut transferred = Vec::new();
    for (claim, argument_index) in claims {
        if arguments.get(argument_index as usize).is_none() {
            return malformed("claim action has an unknown structural argument index");
        }
        if transferred.contains(&claim) {
            return malformed("claim action repeats a claim identity");
        }
        transferred.push(claim);
        let declared = machine
            .entry_claims
            .iter()
            .chain(&machine.block_entry_claims)
            .any(|entry| entry.claim == claim)
            || machine.loan_completions.iter().any(|completion| {
                completion
                    .claims
                    .iter()
                    .any(|binding| binding.claim == claim)
            })
            || machine.operations().any(|operation| {
                operation.result.structural().is_some_and(|result| {
                    is_op_result_place(machine, operation, result)
                        && result.claims.iter().any(|binding| binding.claim == claim)
                })
            });
        if !declared {
            return malformed("claim action has an undeclared structural claim identity");
        }
    }
    Ok(())
}
