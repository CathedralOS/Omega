// Validates value-producing operations: packed SIMD integer/float ops, scalar and structural
// array/record/case constructors, locals, byte-sequence literals/concatenations, machine
// addresses, and native code layouts.

use super::super::super::wire::strictly_increasing;
use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::StructuralPlaceKind;
use terminal_psi::{
    BindingRelevance, ByteSequenceCarrier, Operation, OperationKind, OperationResult,
    RecordFieldInitializer, RecordFieldValue, StructuralAccess, StructuralArgument,
    StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
    StructuralOperationResult, StructuralPlaceDeclaration, StructuralTypeShape, TerminalMachine,
    TerminalModule, find_structural_case, nonlinear_multiplicity_pair_pattern,
};
use terminal_semantics::{
    canonical_static_projection, contains_access_carrier, primitive_scalar_memberships,
    scalar_array_leaf_declaration, scalar_array_leaf_shape, scalar_array_qualifications_hold,
    scalar_field_requires_initialization_evidence, structural_claim_paths_may_overlap,
    zeroed_projected_byte_qualifications_hold, zeroed_structural_shape,
};

pub(crate) fn validate_packed_integer(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let Some(result) = operation.result.structural() else {
        return malformed("packed integer operation has no structural result");
    };
    let types = module.types.structural_types.iter();
    let (operands, operand_count): ([&StructuralArgument; 3], usize) =
        if let OperationKind::PackedIntegerUnary { source, .. } = &operation.kind {
            ([source, source, source], 1)
        } else if let OperationKind::PackedIntegerBinary { left, right, .. } = &operation.kind {
            ([left, right, right], 2)
        } else if let OperationKind::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } = &operation.kind
        {
            ([first_operand, second_operand, third_operand], 3)
        } else {
            unreachable!("dispatched packed integer operation")
        };
    let lane_type = |id, role| {
        if let OperationKind::PackedIntegerUnary { operation, .. } = &operation.kind {
            terminal_semantics::packed_integer_unary_array_type(types.clone(), id, *operation, role)
        } else if let OperationKind::PackedIntegerBinary { operation, .. } = &operation.kind {
            terminal_semantics::packed_integer_array_type(types.clone(), id, *operation, role)
        } else if let OperationKind::PackedIntegerTernary { operation, .. } = &operation.kind {
            terminal_semantics::packed_integer_ternary_array_type(
                types.clone(),
                id,
                *operation,
                role,
            )
        } else {
            None
        }
    };
    if !result.is_unrestricted_plain()
        || !result.qualification_establishments.is_empty()
        || !result.additional_input_qualifications.is_empty()
        || lane_type(
            result.structural_type,
            terminal_semantics::PackedArrayRole::Result,
        )
        .is_none()
        || !super::super::is_op_result_place(machine, operation, result)
    {
        return malformed("packed integer operation requires a plain fixed-array result");
    }
    for (index, operand) in operands[..operand_count].iter().copied().enumerate() {
        let Some(root) = super::super::structural_place_type(machine, operand.place) else {
            return malformed("packed integer operand references an unknown place");
        };
        let (multiplicity, access) =
            if let Some(parameter) = machine.structural_parameter(operand.place) {
                (parameter.multiplicity, parameter.access)
            } else if let Some(source) = machine
                .producing_operation(operand.place)
                .and_then(|(producer, _)| producer.result.structural())
                .filter(|source| source.place == operand.place)
            {
                (source.multiplicity, StructuralAccess::Owned)
            } else {
                return malformed("packed integer operand has no storage authority");
            };
        let input_type = super::super::validate_structural_path(module, root, &operand.path)?;
        let role = match index {
            0 => terminal_semantics::PackedArrayRole::Input,
            1 => terminal_semantics::PackedArrayRole::RightInput,
            _ => terminal_semantics::PackedArrayRole::ThirdInput,
        };
        if operand.access != StructuralAccess::SharedBorrow
            || lane_type(input_type, role).is_none()
            || !terminal_semantics::reference_source_projection_accessible(
                types.clone(),
                root,
                multiplicity,
                access,
                &operand.path,
                StructuralAccess::SharedBorrow,
            )
        {
            return malformed(
                "packed integer operands must borrow readable arrays of the required lane type",
            );
        }
    }
    Ok(())
}

pub(crate) fn validate_packed_float(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    use terminal_semantics::PackedFloatRole;
    let Some(result) = operation.result.structural() else {
        return malformed("packed float operation has no structural result");
    };
    let types = module.types.structural_types.iter();
    let result_valid = if let OperationKind::PackedFloatUnary { operation, .. } = &operation.kind {
        terminal_semantics::packed_float_unary_operand_type(
            types.clone(),
            result.structural_type,
            *operation,
            PackedFloatRole::Result,
        )
        .is_some()
    } else if let OperationKind::PackedFloatBinary { operation, .. } = &operation.kind {
        terminal_semantics::packed_float_binary_operand_type(
            types.clone(),
            result.structural_type,
            *operation,
            PackedFloatRole::Result,
        )
        .is_some()
    } else if let OperationKind::PackedFloatTernary { operation, .. } = &operation.kind {
        terminal_semantics::packed_float_ternary_operand_type(
            types.clone(),
            result.structural_type,
            *operation,
            PackedFloatRole::Result,
        )
        .is_some()
    } else {
        unreachable!("dispatched packed float operation")
    };
    if !result.is_unrestricted_plain()
        || !result.qualification_establishments.is_empty()
        || !result.additional_input_qualifications.is_empty()
        || !result_valid
        || !super::super::is_op_result_place(machine, operation, result)
    {
        return malformed("packed float operation requires a plain f32 result array");
    }
    let (operands, operand_count): ([(&StructuralArgument, PackedFloatRole); 3], usize) =
        if let OperationKind::PackedFloatUnary { source, .. } = &operation.kind {
            (
                [
                    (source, PackedFloatRole::FirstInput),
                    (source, PackedFloatRole::FirstInput),
                    (source, PackedFloatRole::FirstInput),
                ],
                1,
            )
        } else if let OperationKind::PackedFloatBinary { left, right, .. } = &operation.kind {
            (
                [
                    (left, PackedFloatRole::FirstInput),
                    (right, PackedFloatRole::SecondInput),
                    (right, PackedFloatRole::SecondInput),
                ],
                2,
            )
        } else if let OperationKind::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } = &operation.kind
        {
            (
                [
                    (first_operand, PackedFloatRole::FirstInput),
                    (second_operand, PackedFloatRole::SecondInput),
                    (third_operand, PackedFloatRole::ThirdInput),
                ],
                3,
            )
        } else {
            unreachable!("dispatched packed float operation")
        };
    for &(operand, role) in &operands[..operand_count] {
        let Some(root) = super::super::structural_place_type(machine, operand.place) else {
            return malformed("packed float operand references an unknown place");
        };
        let (multiplicity, access) =
            if let Some(parameter) = machine.structural_parameter(operand.place) {
                (parameter.multiplicity, parameter.access)
            } else if let Some(source) = machine
                .producing_operation(operand.place)
                .and_then(|(producer, _)| producer.result.structural())
                .filter(|source| source.place == operand.place)
            {
                (source.multiplicity, StructuralAccess::Owned)
            } else {
                return malformed("packed float operand has no storage authority");
            };
        let input_type = super::super::validate_structural_path(module, root, &operand.path)?;
        let operand_valid =
            if let OperationKind::PackedFloatUnary { operation, .. } = &operation.kind {
                terminal_semantics::packed_float_unary_operand_type(
                    types.clone(),
                    input_type,
                    *operation,
                    role,
                )
                .is_some()
            } else if let OperationKind::PackedFloatBinary { operation, .. } = &operation.kind {
                terminal_semantics::packed_float_binary_operand_type(
                    types.clone(),
                    input_type,
                    *operation,
                    role,
                )
                .is_some()
            } else if let OperationKind::PackedFloatTernary { operation, .. } = &operation.kind {
                terminal_semantics::packed_float_ternary_operand_type(
                    types.clone(),
                    input_type,
                    *operation,
                    role,
                )
                .is_some()
            } else {
                unreachable!("dispatched packed float operation")
            };
        if operand.access != StructuralAccess::SharedBorrow
            || !operand_valid
            || !terminal_semantics::reference_source_projection_accessible(
                types.clone(),
                root,
                multiplicity,
                access,
                &operand.path,
                StructuralAccess::SharedBorrow,
            )
        {
            return malformed(
                "packed float operands must borrow readable arrays of the expected shape",
            );
        }
    }
    Ok(())
}

pub(crate) fn validate_establish_scalar_array(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
) -> Result<(), CodecError> {
    let OperationKind::EstablishScalarArray { elements } = &operation.kind else {
        unreachable!("dispatched validate_establish_scalar_array")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("scalar array establishment has no structural result");
    };
    if !result.projected_qualifications.is_empty() {
        let projection = terminal_semantics::scalar_qualifications::scalar_array_leaf_projection(
            module,
            result.structural_type,
        );
        if elements.is_empty()
            || !projection.is_some_and(|(_, path)| {
                result
                    .projected_qualifications
                    .iter()
                    .all(|row| row.path.as_ref() == path.as_slice())
            })
        {
            return malformed("scalar array membership must select every primitive leaf");
        }
    }
    if result.multiplicity != StructuralMultiplicity::Unrestricted
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || !scalar_array_qualifications_hold(
            module.types.structural_types.iter(),
            module.types.structural_domains.iter(),
            result.structural_type,
            &result.qualifications,
            elements,
            |element| scalar_index.constant_value(element),
        )
        || !super::super::is_op_result_place(machine, operation, result)
        || match scalar_array_leaf_shape(
            module.types.structural_types.iter(),
            result.structural_type,
        ) {
            Some((_, count)) => u64::try_from(elements.len()).ok() != Some(count),
            None => terminal_semantics::scalar_array_application_leaf(
                module.types.structural_types.iter(),
                result.structural_type,
            )
            .is_none(),
        }
    {
        return malformed("scalar array establishment has an invalid result shape");
    }
    if scalar_array_leaf_declaration(module.types.structural_types.iter(), result.structural_type)
        .is_some_and(|(leaf, count)| count != 0 && leaf.scalar_restriction.is_some())
        || terminal_semantics::scalar_array_application_leaf(
            module.types.structural_types.iter(),
            result.structural_type,
        )
        .is_some_and(|(leaf, _)| !elements.is_empty() && leaf.scalar_restriction.is_some())
    {
        return malformed("scalar array initializer lacks receiving restriction obligations");
    }
    Ok(())
}

pub(crate) fn validate_establish_scalar_case(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishScalarCase {
        result_case,
        fields,
    } = &operation.kind
    else {
        unreachable!("dispatched validate_establish_scalar_case")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("scalar case establishment has no structural result");
    };
    let invalid_projection = result.projected_qualifications.iter().any(|row| {
        !matches!(
            row.path.first(),
            Some(terminal_psi::StructuralPathSegment::Case(case)) if case != result_case
        )
    });
    if result.multiplicity == StructuralMultiplicity::Linear
        || invalid_projection
        || !result.claims.is_empty()
    {
        return malformed("scalar case establishment has an invalid result surface");
    }
    if !super::super::is_op_result_place(machine, operation, result) {
        return malformed("scalar case establishment has no matching result place");
    }
    let Some(declaration) = module.structural_type(result.structural_type) else {
        return malformed("scalar case establishment has an unknown structural type");
    };
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return malformed("scalar case establishment requires a sum type");
    };
    let Some(selected) = find_structural_case(cases, *result_case) else {
        return malformed("scalar case establishment requires an exact member");
    };
    if selected.fields.len() != fields.len() {
        return malformed("scalar case establishment requires every selected field");
    }
    for (declaration, field) in selected.fields.iter().zip(fields) {
        if declaration.id != field.field
            || declaration.relevance.is_erased()
            || declaration.field_type.scalar_type().is_none()
            || scalar_field_requires_initialization_evidence(&declaration.field_type)
                != field.range_obligation.is_some()
        {
            return malformed("scalar case establishment has an invalid field binding");
        }
    }
    Ok(())
}

pub(crate) fn validate_establish_structural_case(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishStructuralCase {
        result_case,
        fields,
    } = &operation.kind
    else {
        unreachable!("dispatched validate_establish_structural_case")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("structural case establishment has no structural result");
    };
    validate_constructor_claims(module, result)?;
    if !super::super::is_op_result_place(machine, operation, result) {
        return malformed("structural case establishment has no matching result place");
    }
    let Some(declaration) = module.structural_type(result.structural_type) else {
        return malformed("structural case establishment has an unknown structural type");
    };
    let (common, cases) = match &declaration.shape {
        StructuralTypeShape::Sum { cases } => (&[][..], cases),
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. }
            if fields.iter().all(|field| {
                matches!(field.field_type, StructuralFieldType::Erased { .. })
                    || !field.relevance.is_erased()
            }) =>
        {
            (fields.as_slice(), cases)
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {
            return malformed("structural case establishment requires a sum type");
        }
    };
    let Some(selected) = find_structural_case(cases, *result_case) else {
        return malformed("structural case establishment requires an exact member");
    };
    let roster = common
        .iter()
        .chain(&selected.fields)
        .filter(|field| !matches!(field.field_type, StructuralFieldType::Erased { .. }));
    if roster.clone().count() != fields.len() {
        return malformed("structural case establishment requires every selected field");
    }
    for (declaration, field) in roster.zip(fields) {
        if declaration.id != field.field || declaration.relevance.is_erased() {
            return malformed("structural case establishment has an invalid field binding");
        }
        validate_constructor_field(module, machine, field, declaration, &declaration.field_type)?;
    }
    Ok(())
}

pub(crate) fn validate_establish_byte_sequence_literal(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishByteSequenceLiteral { destination, .. } = &operation.kind else {
        unreachable!("dispatched validate_establish_byte_sequence_literal")
    };
    if operation.result != OperationResult::Unit {
        return malformed("byte-sequence literal establishment declares a scalar result");
    }
    let Some(StructuralPlaceDeclaration {
        kind: StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        },
        ..
    }) = machine.structural_place(*destination)
    else {
        return malformed("byte-sequence literal establishment has no literal declaration");
    };
    let Some(declaration) = module.structural_type(*structural_type) else {
        return malformed("byte-sequence literal has an unknown structural type");
    };
    if !matches!(
        declaration.shape,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
    ) {
        return malformed("byte-sequence literal must use a borrowed byte-sequence type");
    }
    Ok(())
}

pub(crate) fn validate_establish_zeroed_structural(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishZeroedStructural {} = &operation.kind else {
        unreachable!("dispatched validate_establish_zeroed_structural")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("zeroed structural establishment has no structural result");
    };
    if !matches!(result.multiplicity, nonlinear_multiplicity_pair_pattern!())
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || !super::super::is_op_result_place(machine, operation, result)
        || !zeroed_projected_byte_qualifications_hold(
            module.types.structural_types.iter(),
            module.types.structural_domains.iter(),
            result.structural_type,
            &result.projected_qualifications,
        )
        || !zeroed_structural_shape(module.types.structural_types.iter(), result.structural_type)
    {
        return malformed("zeroed structural establishment has an invalid result shape");
    }
    Ok(())
}

pub(crate) fn validate_establish_structural_local(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishStructuralLocal {} = &operation.kind else {
        unreachable!("dispatched validate_establish_structural_local")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("structural local establishment has no structural result");
    };
    terminal_semantics::validate_vacant_structural_local(
        module.types.structural_types.iter(),
        result,
    )
    .map_err(CodecError::MalformedStructuralFoundation)?;
    if !super::super::is_op_result_place(machine, operation, result) {
        return malformed("structural local establishment has an invalid result shape");
    }
    Ok(())
}

pub(crate) fn validate_establish_trivial_affine_local(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishTrivialAffineLocal { destination } = &operation.kind else {
        unreachable!("dispatched validate_establish_trivial_affine_local")
    };
    if operation.result != OperationResult::Unit {
        return malformed("trivial affine local establishment declares a scalar result");
    }
    let Some(StructuralPlaceDeclaration {
        kind: StructuralPlaceKind::TrivialAffineLocal {
            structural_type, ..
        },
        ..
    }) = machine.structural_place(*destination)
    else {
        return malformed("trivial affine local establishment has no local declaration");
    };
    if contains_access_carrier(module, *structural_type) {
        return malformed("ordinary local construction cannot establish placed custody");
    }
    let Some(declaration) = module.structural_type(*structural_type) else {
        return malformed("trivial affine local has an unknown structural type");
    };
    if !matches!(
        &declaration.shape,
        StructuralTypeShape::Record { fields, .. } if fields.is_empty()
    ) {
        return malformed("trivial affine local must have an empty record type");
    }
    Ok(())
}

pub(crate) fn validate_establish_record(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    packages: &terminal_semantics::packages::CheckedPackageSites,
) -> Result<(), CodecError> {
    let OperationKind::EstablishRecord { fields } = &operation.kind else {
        unreachable!("dispatched validate_establish_record")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("record has no structural result");
    };
    validate_constructor_claims(module, result)?;
    if !super::super::is_op_result_place(machine, operation, result) {
        return malformed("record result custody is noncanonical");
    }
    let Some(declaration) = module.structural_type(result.structural_type) else {
        return malformed("record type is absent");
    };
    let StructuralTypeShape::Record {
        fields: declarations,
        ..
    } = &declaration.shape
    else {
        return malformed("record result is not a record");
    };
    let declarations = declarations
        .iter()
        .filter(|field| !field.relevance.is_erased());
    if fields.len() != declarations.clone().count() {
        return malformed("record field roster differs");
    }
    for (field, declaration) in fields.iter().zip(declarations) {
        if field.field != declaration.id || declaration.relevance != BindingRelevance::Relevant {
            return malformed("record field identity differs");
        }
        let expected = packages
            .field_type(machine.id, operation.id, field.field)
            .unwrap_or(&declaration.field_type);
        validate_constructor_field(module, machine, field, declaration, expected)?;
    }
    Ok(())
}

fn validate_constructor_field(
    module: &TerminalModule,
    machine: &TerminalMachine,
    field: &RecordFieldInitializer,
    declaration: &StructuralFieldDeclaration,
    field_type: &StructuralFieldType,
) -> Result<(), CodecError> {
    match (&field.value, field_type) {
        (RecordFieldValue::Uninitialized, _) => {}
        (RecordFieldValue::PendingScalar { .. }, ty)
            if ty.scalar_type().is_some() && !scalar_field_requires_initialization_evidence(ty) => {
        }
        (
            RecordFieldValue::Scalar {
                range_obligation, ..
            },
            field_type,
        ) if field_type.scalar_type().is_some() => {
            if range_obligation.is_some()
                != scalar_field_requires_initialization_evidence(field_type)
            {
                return malformed("constructor field range obligation differs");
            }
        }
        (RecordFieldValue::Structural(argument), field_type)
            if field_type.atomic_cell_type().is_some()
                && argument.access == StructuralAccess::Owned =>
        {
            let types = module.types.structural_types.iter();
            let expected =
                terminal_semantics::inline_carrier_declaration(types.clone(), declaration).filter(
                    |carrier| {
                        matches!(carrier.shape, StructuralTypeShape::AtomicCell(cell)
                        if Some(cell) == field_type.atomic_cell_type())
                    },
                );
            let selected = super::super::structural_place_type(machine, argument.place)
                .and_then(|root| canonical_static_projection(types, root, &argument.path))
                .map(|(_, carrier)| carrier.id);
            if expected.is_none() || expected.map(|carrier| carrier.id) != selected {
                return malformed("atomic constructor operand differs from its field carrier");
            }
        }
        (RecordFieldValue::Structural(argument), field_type)
            if (matches!(field_type, StructuralFieldType::Structural(_))
                || matches!(
                    field_type.byte_sequence_carrier(),
                    Some(
                        ByteSequenceCarrier::BoundedOwned { .. }
                            | ByteSequenceCarrier::BorrowedView { .. }
                    )
                ))
                && argument.access == StructuralAccess::Owned =>
        {
            validate_constructor_projection(module, machine, argument, field_type)?;
        }
        _ => return malformed("constructor field operand differs"),
    }
    Ok(())
}

fn validate_constructor_claims(
    module: &TerminalModule,
    result: &StructuralOperationResult,
) -> Result<(), CodecError> {
    if result.claims.is_empty() {
        return Ok(());
    }
    if !strictly_increasing(result.claims.iter().map(|binding| binding.claim)) {
        return malformed("aggregate claim bindings disagree with canonical order");
    }
    for claim in &result.claims {
        super::super::validate_structural_path(module, result.structural_type, &claim.path)?;
        canonical_static_projection(
            module.types.structural_types.iter(),
            result.structural_type,
            &claim.path,
        )
        .ok_or(CodecError::MalformedStructuralFoundation(
            "aggregate claim path is not static owned storage",
        ))?;
    }
    for (position, claim) in result.claims.iter().enumerate() {
        for other in &result.claims[position + 1..] {
            let overlap = structural_claim_paths_may_overlap(
                module.types.structural_types.iter(),
                result.structural_type,
                &claim.path,
                &other.path,
            )
            .ok_or(CodecError::MalformedStructuralFoundation(
                "aggregate claim path is not static owned storage",
            ))?;
            if overlap {
                return malformed("aggregate claim bindings overlap");
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_establish_primitive_local(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishPrimitiveLocal {
        value,
        range_obligation,
    } = &operation.kind
    else {
        unreachable!("dispatched validate_establish_primitive_local")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("primitive local has no structural result");
    };
    let source = super::super::values(machine)
        .find(|declaration| declaration.id == *value)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "primitive initializer lost its exact SSA declaration",
        ))?;
    let qualifications = primitive_scalar_memberships(
        module.types.structural_types.iter(),
        module.types.structural_domains.iter(),
        &module.types.scalar_qualifications,
        result.structural_type,
        source,
    )
    .ok_or(CodecError::MalformedStructuralFoundation(
        "primitive initializer lost its exact scalar membership correspondence",
    ))?;
    if result.multiplicity != StructuralMultiplicity::Unrestricted
        || !result.claims.is_empty()
        || !result.projected_qualifications.is_empty()
        || !result.qualification_establishments.is_empty()
        || result.qualifications != qualifications
        || !super::super::is_op_result_place(machine, operation, result)
        || !module
            .structural_type(result.structural_type)
            .is_some_and(|declaration| {
                declaration.scalar_restriction.is_some() == range_obligation.is_some()
                    && matches!(declaration.shape, StructuralTypeShape::PrimitiveScalar(carrier)
                    if source.scalar_type == carrier)
            })
    {
        return malformed("primitive local result custody is noncanonical");
    }
    Ok(())
}

pub(crate) fn validate_establish_byte_sequence_concatenation(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let Some(result) = operation.result.structural() else {
        return malformed("byte concatenation requires an owned structural result");
    };
    if !super::super::is_op_result_place(machine, operation, result)
        || !module
            .structural_type(result.structural_type)
            .is_some_and(|row| row.shape.is_bounded_owned_byte_sequence())
    {
        return malformed("byte concatenation result differs from its owned carrier declaration");
    }
    Ok(())
}

fn validate_constructor_projection(
    module: &TerminalModule,
    machine: &TerminalMachine,
    argument: &StructuralArgument,
    field_type: &StructuralFieldType,
) -> Result<(), CodecError> {
    if argument.path.is_empty() {
        return Ok(());
    }
    let Some(expected) = field_type.as_structural() else {
        return malformed("projected constructor operand requires a structural field");
    };
    let Some(root) = super::super::structural_place_type(machine, argument.place) else {
        return malformed("projected constructor operand has no declared root");
    };
    let Some((_, selected)) =
        canonical_static_projection(module.types.structural_types.iter(), root, &argument.path)
    else {
        return malformed("projected constructor operand requires a finite owned path");
    };
    if selected.id != expected {
        return malformed("projected constructor operand differs from its field carrier");
    }
    Ok(())
}

pub(crate) fn validate_establish_structural_array(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishStructuralArray { elements } = &operation.kind else {
        unreachable!("array dispatch")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("array has no structural result");
    };
    validate_constructor_claims(module, result)?;
    if !result.qualifications.is_empty()
        || !super::super::is_op_result_place(machine, operation, result)
    {
        return malformed("array result custody is noncanonical");
    }
    let shape = &module
        .structural_type(result.structural_type)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "array result type is absent",
        ))?
        .shape;
    let element = match shape {
        StructuralTypeShape::FixedArray { element, length } => {
            match length {
                terminal_psi::ArrayExtent::Literal(length) => {
                    if u64::try_from(elements.len()).ok() != Some(*length) {
                        return malformed("array element count differs");
                    }
                }
                terminal_psi::ArrayExtent::Application(_) => {}
                terminal_psi::ArrayExtent::Parameter { .. } => {
                    return malformed("array construction requires a closed element count");
                }
            }
            *element
        }
        StructuralTypeShape::ElementView {
            element,
            access: None | Some(StructuralAccess::SharedBorrow),
        } => {
            let declaration = module.structural_type(*element).ok_or(
                CodecError::MalformedStructuralFoundation("sequence element type is absent"),
            )?;
            if !result.projected_qualifications.is_empty()
                || !result.qualification_establishments.is_empty()
                || !result.claims.is_empty()
                || declaration.owns_linear_claim
                || !declaration.no_code_affine_cleanup
                || !declaration.descriptor_cleanup
            {
                return malformed(
                    "immutable sequence cannot discard element custody or executable cleanup",
                );
            }
            *element
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {
            return malformed("array construction result is not its declared collection");
        }
    };
    for argument in elements {
        if argument.access != StructuralAccess::Owned || argument.place == result.place {
            return malformed("array element is not an independent owned source");
        }
        let Some(root) = super::super::structural_place_type(machine, argument.place) else {
            return malformed("array element source is absent");
        };
        if super::super::validate_structural_path(module, root, &argument.path)? != element {
            return malformed("array element type differs");
        }
        validate_constructor_projection(
            module,
            machine,
            argument,
            &StructuralFieldType::Structural(element),
        )?;
    }
    Ok(())
}

pub(crate) fn validate_machine_address(
    module: &TerminalModule,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::MachineAddress { machine: selected } = operation.kind else {
        unreachable!()
    };
    let Some(result) = operation.result.scalar() else {
        return malformed("machine address has no scalar result");
    };
    if module.machine(selected).is_none()
        || !matches!(
            result.scalar_type,
            semantic_vocabulary::ScalarType::Integer(ty) if ty.is_address()
        )
        || !result.qualifications.is_empty()
    {
        return malformed("machine address has unavailable entry or non-address scalar result");
    }
    Ok(())
}

pub(crate) fn validate_native_code_layout(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishNativeCodeLayout { machine: selected } = operation.kind else {
        unreachable!()
    };
    let Some(result) = operation.result.structural() else {
        return malformed("native code layout has no structural result");
    };
    if module.machine(selected).is_none()
        || !matches!(
            result.multiplicity,
            StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
        )
        || !result.claims.is_empty()
        || !result.qualifications.is_empty()
        || !result.projected_qualifications.is_empty()
        || !result.qualification_establishments.is_empty()
    {
        return malformed(
            "native code layout has unavailable executable entry or noncanonical custody",
        );
    }
    if !super::super::is_op_result_place(machine, operation, result) {
        return malformed("native code layout result has no exact producer home");
    }
    let Some(declaration) = module.structural_type(result.structural_type) else {
        return malformed("native code layout result type is absent");
    };
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return malformed("native code layout result is not a record");
    };
    let address = |field: &StructuralFieldDeclaration| matches!(field.field_type, StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::Integer(ty)) if ty.is_address());
    if fields.len() != 2
        || fields.iter().any(|field| field.relevance.is_erased())
        || !address(&fields[0])
    {
        return malformed("native code layout needs an entry address and region sequence");
    }
    let StructuralFieldType::Structural(view) = fields[1].field_type else {
        return malformed("native code layout region sequence is absent");
    };
    let Some(StructuralTypeShape::ElementView { element, access }) =
        module.structural_type(view).map(|ty| &ty.shape)
    else {
        return malformed("native code layout regions are not a finite element view");
    };
    if access.is_some_and(|access| access != StructuralAccess::SharedBorrow) {
        return malformed("native code layout regions cannot grant mutable authority");
    }
    let Some(StructuralTypeShape::Record {
        fields: regions, ..
    }) = module.structural_type(*element).map(|ty| &ty.shape)
    else {
        return malformed("native code layout region type is absent");
    };
    if regions.len() != 2
        || regions.iter().any(|field| field.relevance.is_erased())
        || !address(&regions[0])
        || !matches!(regions[1].field_type, StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::Integer(ty)) if !ty.is_address() && ty.sign() == semantic_vocabulary::IntegerSign::Unsigned && ty.bits() == Some(64))
    {
        return malformed("native code layout region needs base address and length u64");
    }
    Ok(())
}
#[cfg(test)]
mod packed_integer_tests {
    use super::*;
    use crate::semantic_module::entry_tests::unit_machine;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, MachineId, OperationId, PackedIntegerBinaryOperation, PlaceId,
        ScalarType, StructuralTypeId,
    };
    use terminal_psi::{ArrayExtent, StructuralParameterDeclaration, StructuralTypeDeclaration};

    #[test]
    fn packed_integer_admission_requires_eight_plain_lanes_and_two_readable_operands() {
        let lane = StructuralTypeId::new(1).unwrap();
        let array = StructuralTypeId::new(2).unwrap();
        let places = [1, 2, 3].map(|id| PlaceId::new(id).unwrap());
        let producer = OperationId::new(1).unwrap();
        let packed = PackedIntegerBinaryOperation::WrappingAddI16x8;
        let integer = IntegerType::new(IntegerSign::Signed, 16).unwrap();
        let mut module = TerminalModule::declarations();
        for (id, shape) in [
            (
                lane,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer)),
            ),
            (
                array,
                StructuralTypeShape::FixedArray {
                    element: lane,
                    length: ArrayExtent::Literal(8),
                },
            ),
        ] {
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    id,
                    shape,
                    declaration_identity: Default::default(),
                    identity: Default::default(),
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    scalar_restriction: None,
                    requires: Vec::new(),
                });
        }
        let mut machine = unit_machine(MachineId::new(1).unwrap());
        for (position, place) in [(0, places[0]), (1, places[1])] {
            machine.structural_places.push(StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position },
            });
            machine
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    position,
                    place,
                    structural_type: array,
                    access: StructuralAccess::SharedBorrow,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: vec![],
                    projected_qualifications: vec![],
                    additional_input_qualifications: vec![],
                });
        }
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: places[2],
            kind: StructuralPlaceKind::OperationResult {
                producer,
                structural_type: array,
            },
        });
        let left = StructuralArgument::whole(places[0], StructuralAccess::SharedBorrow);
        let right = StructuralArgument::whole(places[1], StructuralAccess::SharedBorrow);
        let mut operation = Operation {
            id: producer,
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            kind: OperationKind::PackedIntegerBinary {
                operation: packed,
                left: left.clone(),
                right: right.clone(),
            },
            result: OperationResult::Structural(std::sync::Arc::new(StructuralOperationResult {
                place: places[2],
                structural_type: array,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: vec![],
                qualification_establishments: vec![],
                claims: vec![],
            })),
        };
        let check = validate_packed_integer;
        check(&module, &machine, &operation).unwrap();
        if let StructuralTypeShape::FixedArray { length, .. } =
            &mut module.types.structural_types[1].shape
        {
            *length = ArrayExtent::Literal(7);
        }
        assert!(check(&module, &machine, &operation).is_err());
        module.types.structural_types[1].shape = StructuralTypeShape::FixedArray {
            element: lane,
            length: ArrayExtent::Literal(8),
        };
        machine.structural_parameters[1].access = StructuralAccess::WriteOnlyBorrow;
        assert!(check(&module, &machine, &operation).is_err());
        machine.structural_parameters[1].access = StructuralAccess::SharedBorrow;
        operation.kind = OperationKind::PackedIntegerUnary {
            operation: semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x8ToI16x8,
            source: left,
        };
        assert!(check(&module, &machine, &operation).is_err());
        let byte_lane = StructuralTypeId::new(3).unwrap();
        let byte_array = StructuralTypeId::new(4).unwrap();
        let mut byte = module.types.structural_types[0].clone();
        byte.id = byte_lane;
        byte.shape = StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
        ));
        let mut bytes = module.types.structural_types[1].clone();
        bytes.id = byte_array;
        bytes.shape = StructuralTypeShape::FixedArray {
            element: byte_lane,
            length: ArrayExtent::Literal(8),
        };
        module.types.structural_types.extend([byte, bytes]);
        machine.structural_parameters[0].structural_type = byte_array;
        check(&module, &machine, &operation).unwrap();
        let Some(result) = operation.result.structural_mut() else {
            unreachable!()
        };
        result
            .qualifications
            .push(semantic_vocabulary::StructuralDomainId::new(1).unwrap());
        assert!(check(&module, &machine, &operation).is_err());
    }

    #[test]
    fn establish_scalar_case_admits_only_inactive_sibling_case_projected_qualifications() {
        use semantic_vocabulary::{StructuralCaseId, StructuralDomainId, StructuralFieldId};
        use terminal_psi::{
            BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
            StructuralFieldType, StructuralPathQualification, StructuralPathSegment,
        };

        let sum_id = StructuralTypeId::new(1).unwrap();
        let active_case = StructuralCaseId::new(2).unwrap();
        let inactive_case = StructuralCaseId::new(1).unwrap();
        let field_id = StructuralFieldId::new(1).unwrap();
        let domain_id = StructuralDomainId::new(1).unwrap();
        let result_place = PlaceId::new(1).unwrap();
        let producer = OperationId::new(1).unwrap();
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mut module = TerminalModule::declarations();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                id: sum_id,
                shape: StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            id: inactive_case,
                            declaration_identity: Default::default(),
                            identity: Default::default(),
                            fields: vec![StructuralFieldDeclaration {
                                id: field_id,
                                declaration_identity: Default::default(),
                                identity: Default::default(),
                                relevance: BindingRelevance::Relevant,
                                field_type: StructuralFieldType::Scalar(u64_scalar),
                                inline_carrier: None,
                                storage: None,
                            }],
                        },
                        StructuralCaseDeclaration {
                            id: active_case,
                            declaration_identity: Default::default(),
                            identity: Default::default(),
                            fields: Vec::new(),
                        },
                    ],
                },
                declaration_identity: Default::default(),
                identity: Default::default(),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                requires: Vec::new(),
            });

        let mut machine = unit_machine(MachineId::new(1).unwrap());
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: result_place,
            kind: StructuralPlaceKind::OperationResult {
                producer,
                structural_type: sum_id,
            },
        });
        let make_op = |projected: Vec<StructuralPathQualification>,
                       multiplicity: StructuralMultiplicity| Operation {
            id: producer,
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            kind: OperationKind::EstablishScalarCase {
                result_case: active_case,
                fields: Vec::new(),
            },
            result: OperationResult::Structural(std::sync::Arc::new(StructuralOperationResult {
                place: result_place,
                structural_type: sum_id,
                multiplicity,
                qualifications: Vec::new(),
                projected_qualifications: projected,
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            })),
        };

        // Positive: projected qualification beneath an inactive sibling case is admitted.
        let field_identity = terminal_psi::TerminalIdentityIndex(1);
        let inactive_proj = StructuralPathQualification {
            path: [
                StructuralPathSegment::Case(inactive_case),
                StructuralPathSegment::Field(field_identity),
            ]
            .into(),
            domain: domain_id,
        };
        validate_establish_scalar_case(
            &module,
            &machine,
            &make_op(
                vec![inactive_proj.clone()],
                StructuralMultiplicity::Unrestricted,
            ),
        )
        .unwrap();

        // Negative twin 1: projected qualification on the active case is refused.
        let active_proj = StructuralPathQualification {
            path: [
                StructuralPathSegment::Case(active_case),
                StructuralPathSegment::Field(field_identity),
            ]
            .into(),
            domain: domain_id,
        };
        assert!(
            validate_establish_scalar_case(
                &module,
                &machine,
                &make_op(vec![active_proj], StructuralMultiplicity::Unrestricted),
            )
            .is_err()
        );

        // Negative twin 2: non-case projected qualification is refused.
        let non_case_proj = StructuralPathQualification {
            path: [StructuralPathSegment::Field(field_identity)].into(),
            domain: domain_id,
        };
        assert!(
            validate_establish_scalar_case(
                &module,
                &machine,
                &make_op(vec![non_case_proj], StructuralMultiplicity::Unrestricted),
            )
            .is_err()
        );

        // Negative twin 3: linear multiplicity is still refused.
        assert!(
            validate_establish_scalar_case(
                &module,
                &machine,
                &make_op(vec![inactive_proj], StructuralMultiplicity::Linear),
            )
            .is_err()
        );
    }
}
