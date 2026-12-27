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
    ModuleAnalyses, StructuralDeclarations, contains_access_carrier_in_analyses,
    primitive_scalar_memberships, scalar_array_leaf_declaration_indexed,
    scalar_array_leaf_shape_indexed, scalar_array_qualifications_hold,
    scalar_field_requires_initialization_evidence, zeroed_projected_byte_qualifications_hold,
    zeroed_structural_shape_indexed,
};

struct PackedValidationMessages {
    missing_result: &'static str,
    invalid_result: &'static str,
    unknown_place: &'static str,
    no_authority: &'static str,
    invalid_operand: &'static str,
}

fn validate_packed_operation<Role: Copy>(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    operands: &[(&StructuralArgument, Role)],
    result_role: Role,
    messages: PackedValidationMessages,
    matches_type: impl Fn(semantic_vocabulary::StructuralTypeId, Role) -> bool,
) -> Result<(), CodecError> {
    let Some(result) = operation.result.structural() else {
        return malformed(messages.missing_result);
    };
    if !result.is_unrestricted_plain()
        || !result.qualification_establishments.is_empty()
        || !result.additional_input_qualifications.is_empty()
        || !matches_type(result.structural_type, result_role)
        || !super::super::is_op_result_place(machine, operation, result)
    {
        return malformed(messages.invalid_result);
    }
    let types = analyses.types();
    for &(operand, role) in operands {
        let Some(root) = super::super::structural_place_type(machine, operand.place) else {
            return malformed(messages.unknown_place);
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
                return malformed(messages.no_authority);
            };
        let input_type = super::super::validate_structural_path_in(analyses, root, &operand.path)?;
        if operand.access != StructuralAccess::SharedBorrow
            || !matches_type(input_type, role)
            || !terminal_semantics::reference_source_projection_accessible(
                types,
                root,
                multiplicity,
                access,
                &operand.path,
                StructuralAccess::SharedBorrow,
            )
        {
            return malformed(messages.invalid_operand);
        }
    }
    Ok(())
}

macro_rules! validate_packed_family {
    ($analyses:expr, $machine:expr, $op:expr, $role_ty:ident, $messages:expr, $wrong:literal,
     $unary:ident($u_fn:path), $binary:ident($b_fn:path), $ternary:ident($t_fn:path),
     [$r1:ident, $r2:ident, $r3:ident]) => {{
        let types = $analyses.types();
        let messages = $messages;
        if let OperationKind::$unary {
            operation: packed,
            source,
        } = &$op.kind
        {
            validate_packed_operation(
                $analyses,
                $machine,
                $op,
                &[(source, $role_ty::$r1)],
                $role_ty::Result,
                messages,
                |id, role| $u_fn(types, id, *packed, role).is_some(),
            )
        } else if let OperationKind::$binary {
            operation: packed,
            left,
            right,
        } = &$op.kind
        {
            validate_packed_operation(
                $analyses,
                $machine,
                $op,
                &[(left, $role_ty::$r1), (right, $role_ty::$r2)],
                $role_ty::Result,
                messages,
                |id, role| $b_fn(types, id, *packed, role).is_some(),
            )
        } else if let OperationKind::$ternary {
            operation: packed,
            a,
            b,
            c,
        } = &$op.kind
        {
            validate_packed_operation(
                $analyses,
                $machine,
                $op,
                &[(a, $role_ty::$r1), (b, $role_ty::$r2), (c, $role_ty::$r3)],
                $role_ty::Result,
                messages,
                |id, role| $t_fn(types, id, *packed, role).is_some(),
            )
        } else {
            malformed($wrong)
        }
    }};
}

pub(crate) fn validate_packed_integer(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    use terminal_semantics::PackedArrayRole as Role;
    validate_packed_family!(
        analyses,
        machine,
        operation,
        Role,
        PackedValidationMessages {
            missing_result: "packed integer operation has no structural result",
            invalid_result: "packed integer operation requires a plain fixed-array result",
            unknown_place: "packed integer operand references an unknown place",
            no_authority: "packed integer operand has no storage authority",
            invalid_operand: "packed integer operands must borrow readable arrays of the required lane type",
        },
        "packed integer validator received another operation",
        PackedIntegerUnary(terminal_semantics::packed_integer_unary_array_type),
        PackedIntegerBinary(terminal_semantics::packed_integer_array_type),
        PackedIntegerTernary(terminal_semantics::packed_integer_ternary_array_type),
        [Input, RightInput, ThirdInput]
    )
}

pub(crate) fn validate_packed_float(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    use terminal_semantics::PackedFloatRole as Role;
    validate_packed_family!(
        analyses,
        machine,
        operation,
        Role,
        PackedValidationMessages {
            missing_result: "packed float operation has no structural result",
            invalid_result: "packed float operation requires a plain f32 result array",
            unknown_place: "packed float operand references an unknown place",
            no_authority: "packed float operand has no storage authority",
            invalid_operand: "packed float operands must borrow readable arrays of the expected shape",
        },
        "packed float validator received another operation",
        PackedFloatUnary(terminal_semantics::packed_float_unary_operand_type),
        PackedFloatBinary(terminal_semantics::packed_float_binary_operand_type),
        PackedFloatTernary(terminal_semantics::packed_float_ternary_operand_type),
        [FirstInput, SecondInput, ThirdInput]
    )
}

pub(crate) fn validate_establish_scalar_array(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    let OperationKind::EstablishScalarArray { elements } = &operation.kind else {
        return malformed("scalar array validator received another operation");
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
            types,
            module.types.structural_domains.iter(),
            result.structural_type,
            &result.qualifications,
            elements,
            |element| scalar_index.constant_value(element),
        )
        || !super::super::is_op_result_place(machine, operation, result)
        || match scalar_array_leaf_shape_indexed(types, result.structural_type) {
            Some((_, count)) => u64::try_from(elements.len()).ok() != Some(count),
            None => {
                terminal_semantics::scalar_array_application_leaf(types, result.structural_type)
                    .is_none()
            }
        }
    {
        return malformed("scalar array establishment has an invalid result shape");
    }
    if scalar_array_leaf_declaration_indexed(types, result.structural_type)
        .is_some_and(|(leaf, count)| count != 0 && leaf.scalar_restriction.is_some())
        || terminal_semantics::scalar_array_application_leaf(types, result.structural_type)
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
        return malformed("scalar case validator received another operation");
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
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishStructuralCase {
        result_case,
        fields,
    } = &operation.kind
    else {
        return malformed("structural case validator received another operation");
    };
    let Some(result) = operation.result.structural() else {
        return malformed("structural case establishment has no structural result");
    };
    validate_constructor_claims(analyses, result)?;
    if !super::super::is_op_result_place(machine, operation, result) {
        return malformed("structural case establishment has no matching result place");
    }
    let Some(declaration) = analyses.types().find_declaration(result.structural_type) else {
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
        validate_constructor_field(
            analyses,
            machine,
            field,
            declaration,
            &declaration.field_type,
        )?;
    }
    Ok(())
}

pub(crate) fn validate_establish_byte_sequence_literal(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishByteSequenceLiteral { destination, .. } = &operation.kind else {
        return malformed("byte-sequence literal validator received another operation");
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
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    let OperationKind::EstablishZeroedStructural {} = &operation.kind else {
        return malformed("zeroed structural validator received another operation");
    };
    let Some(result) = operation.result.structural() else {
        return malformed("zeroed structural establishment has no structural result");
    };
    if !matches!(result.multiplicity, nonlinear_multiplicity_pair_pattern!())
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || !super::super::is_op_result_place(machine, operation, result)
        || !zeroed_projected_byte_qualifications_hold(
            types,
            module.types.structural_domains.iter(),
            result.structural_type,
            &result.projected_qualifications,
        )
        || !zeroed_structural_shape_indexed(types, result.structural_type)
    {
        return malformed("zeroed structural establishment has an invalid result shape");
    }
    Ok(())
}

pub(crate) fn validate_establish_structural_local(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishStructuralLocal {} = &operation.kind else {
        return malformed("structural local validator received another operation");
    };
    let Some(result) = operation.result.structural() else {
        return malformed("structural local establishment has no structural result");
    };
    let Some(declaration) = analyses.types().find_declaration(result.structural_type) else {
        return malformed("vacant structural local has an unknown or duplicate type");
    };
    terminal_semantics::validate_vacant_structural_local_declaration(declaration, result)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    if !super::super::is_op_result_place(machine, operation, result) {
        return malformed("structural local establishment has an invalid result shape");
    }
    Ok(())
}

pub(crate) fn validate_establish_trivial_affine_local(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::EstablishTrivialAffineLocal { destination } = &operation.kind else {
        return malformed("trivial affine local validator received another operation");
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
    if contains_access_carrier_in_analyses(analyses, *structural_type) {
        return malformed("ordinary local construction cannot establish placed custody");
    }
    let Some(declaration) = analyses.types().find_declaration(*structural_type) else {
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
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    packages: &terminal_semantics::packages::CheckedPackageSites,
) -> Result<(), CodecError> {
    let OperationKind::EstablishRecord { fields } = &operation.kind else {
        return malformed("record validator received another operation");
    };
    let Some(result) = operation.result.structural() else {
        return malformed("record has no structural result");
    };
    validate_constructor_claims(analyses, result)?;
    if !super::super::is_op_result_place(machine, operation, result) {
        return malformed("record result custody is noncanonical");
    }
    let Some(declaration) = analyses.types().find_declaration(result.structural_type) else {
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
        validate_constructor_field(analyses, machine, field, declaration, expected)?;
    }
    Ok(())
}

fn validate_constructor_field(
    analyses: &ModuleAnalyses<'_>,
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
            let types = analyses.types();
            let expected = types.inline_carrier(declaration).filter(|carrier| {
                matches!(carrier.shape, StructuralTypeShape::AtomicCell(cell)
                        if Some(cell) == field_type.atomic_cell_type())
            });
            let selected = super::super::structural_place_type(machine, argument.place)
                .and_then(|root| {
                    terminal_semantics::static_projection_tip(types, root, &argument.path)
                })
                .map(|carrier| carrier.id);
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
            validate_constructor_projection(analyses, machine, argument, field_type)?;
        }
        _ => return malformed("constructor field operand differs"),
    }
    Ok(())
}

fn validate_constructor_claims(
    analyses: &ModuleAnalyses<'_>,
    result: &StructuralOperationResult,
) -> Result<(), CodecError> {
    if result.claims.is_empty() {
        return Ok(());
    }
    if !strictly_increasing(result.claims.iter().map(|binding| binding.claim)) {
        return malformed("aggregate claim bindings disagree with canonical order");
    }
    let types = analyses.types();
    for claim in &result.claims {
        if claim.path.iter().any(|segment| {
            matches!(
                segment,
                terminal_psi::StructuralPathSegment::RepresentationView { .. }
            )
        }) {
            return malformed("returned-origin interpretation is not an operand or owned path");
        }
        terminal_semantics::static_projection_tip(types, result.structural_type, &claim.path)
            .ok_or(CodecError::MalformedStructuralFoundation(
                "aggregate claim path is not static owned storage",
            ))?;
    }
    if result.claims.len() <= 8 {
        for (position, claim) in result.claims.iter().enumerate() {
            for other in &result.claims[position + 1..] {
                if claim.path.starts_with(&other.path) || other.path.starts_with(&claim.path) {
                    return malformed("aggregate claim bindings overlap");
                }
            }
        }
    } else {
        let mut paths: Vec<&[terminal_psi::StructuralPathSegment]> = result
            .claims
            .iter()
            .map(|claim| claim.path.as_slice())
            .collect();
        paths.sort_unstable();
        if paths.windows(2).any(|pair| pair[1].starts_with(pair[0])) {
            return malformed("aggregate claim bindings overlap");
        }
    }
    Ok(())
}

pub(crate) fn validate_establish_primitive_local(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    let OperationKind::EstablishPrimitiveLocal {
        value,
        range_obligation,
    } = &operation.kind
    else {
        return malformed("primitive local validator received another operation");
    };
    let Some(result) = operation.result.structural() else {
        return malformed("primitive local has no structural result");
    };
    let source = scalar_index.unique_scalar_declaration(*value).ok_or(
        CodecError::MalformedStructuralFoundation(
            "primitive initializer lost its exact SSA declaration",
        ),
    )?;
    let qualifications = primitive_scalar_memberships(
        types,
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
        || !types
            .find_declaration(result.structural_type)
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
    analyses: &ModuleAnalyses<'_>,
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
    let Some(selected) =
        terminal_semantics::static_projection_tip(analyses.types(), root, &argument.path)
    else {
        return malformed("projected constructor operand requires a finite owned path");
    };
    if selected.id != expected {
        return malformed("projected constructor operand differs from its field carrier");
    }
    Ok(())
}

pub(crate) fn validate_establish_structural_array(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let types = analyses.types();
    let OperationKind::EstablishStructuralArray { elements } = &operation.kind else {
        return malformed("structural array validator received another operation");
    };
    let Some(result) = operation.result.structural() else {
        return malformed("array has no structural result");
    };
    validate_constructor_claims(analyses, result)?;
    if !result.qualifications.is_empty()
        || !super::super::is_op_result_place(machine, operation, result)
    {
        return malformed("array result custody is noncanonical");
    }
    let shape = &types
        .find_declaration(result.structural_type)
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
            let declaration = types.find_declaration(*element).ok_or(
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
        if super::super::validate_structural_path_in(analyses, root, &argument.path)? != element {
            return malformed("array element type differs");
        }
        validate_constructor_projection(
            analyses,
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
        return malformed("machine address validator received another operation");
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
        return malformed("native code layout validator received another operation");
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
        let check = |module: &TerminalModule, body: &TerminalMachine, op: &Operation| {
            let analyses = ModuleAnalyses::new(module).unwrap();
            validate_packed_integer(&analyses, body, op)
        };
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
            panic!("expected structural result");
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
