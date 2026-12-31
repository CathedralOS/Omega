use crate::domain_issuance::issuer_route_authorizes;
use semantic_vocabulary::{Proposition, ScalarDomainId, ValueId};
use terminal_psi::{ScalarReturnSite, TerminalMachine, TerminalModule, Terminator};

use super::*;

pub(super) fn validate_transfers(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
) -> Result<(), ScalarQualificationError> {
    let catalog = &module.types.scalar_qualifications;
    validate_field_types(module)?;
    for contract in module
        .execution
        .declaration_contracts
        .iter()
        .chain(module.machines.iter().map(|machine| &machine.contract))
    {
        for formal in contract
            .parameters
            .iter()
            .chain(&contract.erased_scalar_formals)
        {
            validate_predicate_binding(module, formal, contract.requires.iter())?;
        }
        if let Some(result) = contract.result.scalar_ref() {
            validate_predicate_binding(
                module,
                result,
                contract.ensures.iter().map(|clause| &clause.proposition),
            )?;
        }
    }
    for primitive in &catalog.primitives {
        let declaration = types.find(primitive.structural_type);
        if !declaration.is_some_and(|ty| !{
            let carrier_matches = match ty.shape {
                terminal_psi::StructuralTypeShape::PrimitiveScalar(carrier) => {
                    carrier == primitive.value_type.scalar_type
                }
                // A standalone atomic cell is the home of one resident.
                terminal_psi::StructuralTypeShape::AtomicCell(cell) => {
                    cell.scalar_type() == primitive.value_type.scalar_type
                }
                _ => false,
            };
            !carrier_matches
        }) || (primitive.value_type.qualifications.is_empty()
            && primitive.value_type.secrecy.is_public())
            || (!primitive.value_type.qualifications.is_empty()
                && !qualification_domains(module, primitive.value_type.qualifications).is_some_and(
                    |domains| {
                        !domains.iter().any(|id| {
                            !scalar_domain(module, *id).is_some_and(|domain| {
                                domain.carrier == primitive.value_type.scalar_type
                            })
                        })
                    },
                ))
        {
            return malformed("primitive scalar storage lost its complete declared type");
        }
        let atomic = declaration
            .is_some_and(|ty| matches!(ty.shape, terminal_psi::StructuralTypeShape::AtomicCell(_)));
        if atomic
            && !primitive.value_type.qualifications.is_empty()
            && !atomic_resident_admits_zero(module, primitive.value_type.qualifications)?
        {
            return malformed("atomic resident domain does not admit the cell's initial zero");
        }
    }
    for machine in &module.machines {
        validate_machine_transfers(module, types, machine)
            .map_err(|error| error.in_machine(machine.id))?;
    }
    Ok(())
}

/// A raw field default has no qualified SSA value. Its declared predicates
/// belong to the owner (verified by `validate_field_types`), but its scalar
/// representation and every route needed to issue the membership are immediate.
pub(super) fn validate_pending_scalar(
    module: &TerminalModule,
    machine: &TerminalMachine,
    field: semantic_vocabulary::StructuralFieldId,
    operand: &ValueDeclaration,
    zero_values: &[ValueId],
) -> Result<(), ScalarQualificationError> {
    let set = field_qualifications(module, field);
    let domains = qualification_domains(module, set).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "raw zero field has an absent domain set",
        ),
    )?;
    if domains.is_empty()
        || !operand.qualifications.is_empty()
        || sorted_index_by_u64_id(zero_values, operand.id.get(), |id| id.get()).is_none()
    {
        return malformed("a qualified mutable default must store an unqualified zero");
    }
    let destination = ValueDeclaration {
        qualifications: set,
        ..*operand
    };
    check_successor_prerequisites(module, operand, &destination, |_| false)?;
    for id in domains {
        let domain = scalar_domain(module, *id).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "raw zero field has an absent scalar domain",
            ),
        )?;
        if domain
            .establishment_routes
            .as_deref()
            .is_some_and(|routes| {
                !machine.declaration.as_ref().is_some_and(|declaration| {
                    routes
                        .iter()
                        .any(|route| issuer_route_authorizes(module, machine, declaration, route))
                })
            })
        {
            return malformed("a qualified mutable default has no authorized establishment route");
        }
    }
    Ok(())
}

pub(super) fn scalar_zero_values(machine: &TerminalMachine) -> Vec<ValueId> {
    use semantic_vocabulary::{IeeeFloatValue, IntegerValue};
    use terminal_psi::OperationKind;
    let mut zeros: Vec<_> = machine
        .operations()
        .filter_map(|operation| match operation.kind {
            OperationKind::BooleanConstant { value: false }
            | OperationKind::IntegerConstant {
                value: IntegerValue::Signed(0) | IntegerValue::Unsigned(0),
            }
            | OperationKind::IeeeFloatConstant {
                value: IeeeFloatValue::Binary32(0) | IeeeFloatValue::Binary64(0),
            } => operation.result.scalar_ref().map(|result| result.id),
            _ => None,
        })
        .collect();
    if zeros.len() > 1 && !zeros.is_sorted() {
        zeros.sort_unstable();
    }
    zeros
}

/// The scalar declarations, payload bindings, returns, arguments and
/// stores of one lowered machine.
pub(super) fn validate_machine_transfers(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
) -> Result<(), ScalarQualificationError> {
    use terminal_psi::{OperationKind, TargetMachineCallable};
    let declared = ScalarValues::new(machine)?;
    let zero_values = std::cell::OnceCell::new();
    for declaration in values(machine)
        .chain(machine.result.scalar_ref())
        .chain(&machine.erased_scalar_formals)
    {
        for id in qualification_domains(module, declaration.qualifications).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar value names an absent qualification set",
            ),
        )? {
            if !scalar_domain(module, *id)
                .is_some_and(|domain| !(domain.carrier != declaration.scalar_type))
            {
                return malformed("scalar value's domain has a different carrier");
            }
        }
    }
    for block in &machine.blocks {
        if let Terminator::StructuralCase { cases, .. } = &block.terminator {
            for case in cases {
                let target = machine.block(&case.target).ok_or(
                    ScalarQualificationError::MalformedStructuralFoundation(
                        "scalar payload binding lost its destination",
                    ),
                )?;
                if target.parameters.len() != case.payload_fields.len() {
                    return malformed(
                        "scalar payload binding has a different declared field roster",
                    );
                }
                for (field, parameter) in case.payload_fields.iter().zip(&target.parameters) {
                    if parameter.qualifications != field_qualifications(module, *field) {
                        return malformed(
                            "scalar payload binding does not preserve its complete declared type",
                        );
                    }
                }
            }
        }
        if let Terminator::Return {
            edge,
            value: source,
            ..
        } = &block.terminator
        {
            let source = declared.get(*source)?;
            let Some(result) = machine.result.scalar_ref() else {
                return malformed("scalar return has no declared scalar result");
            };
            if !same_type(source, result)
                && !checked_introduction(
                    module,
                    machine.id,
                    *edge,
                    source,
                    result,
                    ScalarReturnSite::NormalExit,
                )?
            {
                return malformed(
                    "normal return does not preserve its complete declared scalar type",
                );
            }
        }
        if let Some((_, inputs)) = block.terminator.declared_invocation() {
            validate_arguments(module, &declared, inputs)?;
        }
        for operation in &block.operations {
            if let Some(inputs) = operation.declared_invocation() {
                validate_arguments(module, &declared, inputs)?;
                if let TargetMachineCallable::Machine(callee) = inputs.callee {
                    let contract = module
                        .invocation_machine_contract(callee, inputs.required_contract)
                        .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                            "scalar call lost its exact declared contract",
                        ))?;
                    match (operation.result.scalar_ref(), contract.result.scalar_ref()) {
                        (Some(actual), Some(formal)) if same_type(actual, formal) => {}
                        (None, None) => {}
                        _ => {
                            return malformed("scalar call result differs from its declared type");
                        }
                    }
                } else if let TargetMachineCallable::Boundary(boundary) = inputs.callee {
                    let boundary = module.boundary_machine(boundary).ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "scalar call lost its boundary declaration",
                        ),
                    )?;
                    match (operation.result.scalar_ref(), &boundary.result) {
                        (Some(actual), terminal_psi::BoundaryMachineResult::Scalar(formal))
                            if actual.scalar_type == formal.scalar_type
                                && actual.qualifications == formal.qualifications
                                && actual.secrecy == formal.secrecy => {}
                        (
                            None,
                            terminal_psi::BoundaryMachineResult::Unit
                            | terminal_psi::BoundaryMachineResult::Structural(_),
                        ) => {}
                        _ => {
                            return malformed(
                                "boundary scalar result differs from its declared type",
                            );
                        }
                    }
                }
                continue;
            }
            let check_write = |field, value| {
                let actual = declared.get(value)?;
                if actual.qualifications != field_qualifications(module, field)
                    || actual.secrecy != field_secrecy(module, field)
                {
                    return malformed(
                        "scalar field write does not preserve its complete declared type",
                    );
                }
                Ok(())
            };
            match &operation.kind {
                OperationKind::EstablishZeroedStructural {} => {
                    let result = operation.result.structural().ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "zero provisioning lost its structural result",
                        ),
                    )?;
                    if !crate::zeroed_structural_types_and_fields_satisfy_indexed(
                        types,
                        result.structural_type,
                        |ty| {
                            // A resident domain was held to admit zero with
                            // its cell's type (`atomic_resident_admits_zero`).
                            if matches!(ty.shape, terminal_psi::StructuralTypeShape::AtomicCell(_))
                            {
                                return true;
                            }
                            qualification_domains(module, primitive_qualifications(module, ty.id))
                                .is_some_and(|domains| {
                                    domains.iter().all(|id| {
                                        scalar_domain(module, *id).is_some_and(|domain| {
                                            domain.predicate.is_none()
                                                && domain.establishment_routes.is_none()
                                                && domain.has_no_required_memberships()
                                        })
                                    })
                                })
                        },
                        |field| {
                            qualification_domains(module, field_qualifications(module, field.id))
                                .is_some_and(|domains| {
                                    domains.iter().all(|id| {
                                        scalar_domain(module, *id).is_some_and(|domain| {
                                            domain.establishment_routes.is_none()
                                                && domain.has_no_required_memberships()
                                        })
                                    })
                                })
                        },
                    ) {
                        return malformed(
                            "zero provisioning cannot establish routed scalar field membership",
                        );
                    }
                }
                OperationKind::EstablishPrimitiveLocal { value, .. } => {
                    let result = operation.result.structural().ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "primitive initialization lost its storage declaration",
                        ),
                    )?;
                    let expected = primitive_result_domains(module, result)?;
                    let source = declared.get(*value)?;
                    if source.secrecy != primitive_secrecy(module, result.structural_type) {
                        return malformed(
                            "primitive initializer does not preserve declared secrecy",
                        );
                    }
                    let actual = qualification_domains(module, source.qualifications).ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "primitive initializer names an absent qualification set",
                        ),
                    )?;
                    if actual != expected.as_slice() {
                        let zero = machine.operations().any(|definition| {
                            definition
                                .result
                                .scalar_ref()
                                .is_some_and(|result| result.id == source.id)
                                && matches!(
                                    definition.kind,
                                    OperationKind::IntegerConstant {
                                        value: semantic_vocabulary::IntegerValue::Signed(0)
                                            | semantic_vocabulary::IntegerValue::Unsigned(0)
                                    } | OperationKind::BooleanConstant { value: false }
                                )
                        });
                        let free = expected.iter().all(|id| {
                            scalar_domain(module, *id).is_some_and(|domain| {
                                domain.predicate.is_none()
                                    && domain.establishment_routes.is_none()
                                    && domain.has_no_required_memberships()
                            })
                        });
                        if !source.qualifications.is_empty() || !zero || !free {
                            return malformed(
                                "primitive initialization cannot mint its declared scalar membership",
                            );
                        }
                    }
                }
                OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. } => {
                    let result = operation.result.structural().ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "packed integer operation requires an array result",
                        ),
                    )?;
                    let (leaf, _) =
                        crate::scalars::scalar_array::scalar_array_leaf_declaration_with(
                            types,
                            module.types.structural_types.len(),
                            result.structural_type,
                        )
                        .ok_or(
                            ScalarQualificationError::MalformedStructuralFoundation(
                                "packed integer result has no scalar lanes",
                            ),
                        )?;
                    if !scalar_array_leaf_domains(module, result, leaf)?.is_empty() {
                        return malformed(
                            "packed integer arithmetic cannot establish scalar membership",
                        );
                    }
                }
                OperationKind::EstablishScalarArray { elements } => {
                    let result = operation.result.structural().ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "scalar array initialization lost its storage declaration",
                        ),
                    )?;
                    let leaf = if let Some((leaf, count)) =
                        crate::scalars::scalar_array::scalar_array_leaf_declaration_with(
                            types,
                            module.types.structural_types.len(),
                            result.structural_type,
                        ) {
                        if count != elements.len() as u64 {
                            return malformed("scalar array has a different declared leaf count");
                        }
                        leaf
                    } else if let Some((leaf, _)) =
                        crate::scalar_array_application_leaf(types, result.structural_type)
                    {
                        leaf
                    } else {
                        return malformed("scalar array has no exact primitive leaf declaration");
                    };
                    let expected = scalar_array_leaf_domains(module, result, leaf)?;
                    for element in elements {
                        if qualification_domains(module, declared.get(*element)?.qualifications)
                            != Some(expected.as_slice())
                        {
                            return malformed(
                                "scalar array element does not preserve its declared membership",
                            );
                        }
                    }
                }
                OperationKind::StructuralScalarFieldStore { field, value, .. } => {
                    check_write(*field, *value)?
                }
                OperationKind::EstablishRecord { fields }
                | OperationKind::EstablishStructuralCase { fields, .. } => {
                    for field in fields {
                        match field.value {
                            terminal_psi::RecordFieldValue::Scalar { value, .. } => {
                                check_write(field.field, value)?
                            }
                            terminal_psi::RecordFieldValue::PendingScalar { value } => {
                                validate_pending_scalar(
                                    module,
                                    machine,
                                    field.field,
                                    declared.get(value)?,
                                    zero_values.get_or_init(|| scalar_zero_values(machine)),
                                )?
                            }
                            terminal_psi::RecordFieldValue::Uninitialized
                            | terminal_psi::RecordFieldValue::Structural(_) => {}
                        }
                    }
                }
                OperationKind::EstablishScalarCase { fields, .. } => {
                    for field in fields {
                        check_write(field.field, field.value)?;
                    }
                }
                OperationKind::WriteOnlyPrimitiveStore {
                    destination,
                    path,
                    value,
                    ..
                } => {
                    if qualification_domains(module, declared.get(*value)?.qualifications)
                        != Some(
                            storage_qualification_domains(
                                module,
                                types,
                                machine,
                                *destination,
                                path,
                            )?
                            .as_slice(),
                        )
                    {
                        return malformed(
                            "scalar storage write does not preserve its complete declared type",
                        );
                    }
                }
                OperationKind::ElementViewWrite {
                    destination,
                    path,
                    value,
                    ..
                } => {
                    let expected = element_view_qualification_domains(
                        module,
                        types,
                        machine,
                        destination,
                        path,
                    )?;
                    if qualification_domains(module, declared.get(*value)?.qualifications)
                        != Some(expected.as_slice())
                    {
                        return malformed(
                            "scalar element view write does not preserve its complete declared type",
                        );
                    }
                }
                OperationKind::AtomicAccess {
                    place, path, event, ..
                } => {
                    validate_atomic_resident(
                        module, types, machine, &declared, operation, *place, path, event,
                    )?;
                    continue;
                }
                OperationKind::ActivateTaskRegister { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishStructuralLocal {}
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::CpuSupports { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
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
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicFence { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. } => {}
            }
            let Some(result) = operation.result.scalar_ref() else {
                continue;
            };
            let qualified = !result.qualifications.is_empty();
            match &operation.kind {
                OperationKind::ScalarStructuralField { field, .. } => {
                    let expected =
                        qualification_domains(module, field_qualifications(module, *field)).ok_or(
                            ScalarQualificationError::MalformedStructuralFoundation(
                                "scalar field names an absent qualification set",
                            ),
                        )?;
                    if qualification_domains(module, result.qualifications) != Some(expected)
                        || result.secrecy != field_secrecy(module, *field)
                    {
                        return malformed(
                            "scalar field read differs from its declared qualification",
                        );
                    }
                }
                OperationKind::PrimitiveScalarRead { source, path }
                | OperationKind::StructuralLeafCopy { source, path } => {
                    let expected =
                        storage_qualification_domains(module, types, machine, *source, path)?;
                    if qualification_domains(module, result.qualifications)
                        != Some(expected.as_slice())
                    {
                        return malformed(
                            "scalar field read differs from its declared qualification",
                        );
                    }
                }
                OperationKind::ElementViewRead { source, path, .. } => {
                    let expected =
                        element_view_qualification_domains(module, types, machine, source, path)?;
                    if qualification_domains(module, result.qualifications)
                        != Some(expected.as_slice())
                    {
                        return malformed(
                            "scalar field read differs from its declared qualification",
                        );
                    }
                }
                OperationKind::ScalarClassify { value } => {
                    let operand = declared.get(*value)?;
                    if operand.scalar_type != result.scalar_type
                        || operand.qualifications != result.qualifications
                        || !result.secrecy.is_secret()
                    {
                        return malformed(
                            "scalar classification does not preserve carrier and qualifications",
                        );
                    }
                }
                OperationKind::ScalarDeclassify { value, .. } => {
                    let operand = declared.get(*value)?;
                    if !operand.secrecy.is_secret()
                        || operand.scalar_type != result.scalar_type
                        || operand.qualifications != result.qualifications
                        || !result.secrecy.is_public()
                    {
                        return malformed(
                            "scalar release requires secret input and matching public result",
                        );
                    }
                }
                OperationKind::ScalarSelect {
                    condition,
                    when_true,
                    when_false,
                } => {
                    let cond = declared.get(*condition)?;
                    let left = declared.get(*when_true)?;
                    let right = declared.get(*when_false)?;
                    if !cond.scalar_type.is_boolean()
                        || left.scalar_type != right.scalar_type
                        || result.scalar_type != left.scalar_type
                        || left.qualifications != right.qualifications
                        || result.qualifications != left.qualifications
                        || result.secrecy != cond.secrecy.join(left.secrecy).join(right.secrecy)
                    {
                        return malformed(
                            "scalar selection does not preserve carrier, qualifications and secrecy",
                        );
                    }
                }
                _ if qualified => {
                    return malformed(
                        "ordinary scalar operation cannot establish a declared domain",
                    );
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::ReclassifyStorage { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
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
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. } => {}
            }
        }
    }
    Ok(())
}

pub(super) fn element_view_qualification_domains(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    view_argument: &terminal_psi::StructuralArgument,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<Vec<ScalarDomainId>, ScalarQualificationError> {
    let root = machine.structural_place_type(view_argument.place).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar element view lost its declared root",
        ),
    )?;
    let view = crate::runtime_structural_path_tip(types, root, &view_argument.path).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar element view lost its declared carrier",
        ),
    )?;
    let element = match view.shape {
        terminal_psi::StructuralTypeShape::ElementView { element, .. }
        | terminal_psi::StructuralTypeShape::FixedArray { element, .. } => element,
        _ => {
            return Err(ScalarQualificationError::MalformedStructuralFoundation(
                "scalar element view has no declared element type",
            ));
        }
    };
    let set = storage_type_qualifications(module, types, element, path)?;
    if !set.is_empty() {
        return Ok(qualification_domains(module, set)
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "scalar element view names an absent qualification set",
            ))?
            .to_vec());
    }
    let (_, whole, projected) = declared_place_memberships(machine, view_argument.place).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar element view has no declared root",
        ),
    )?;
    if projected.is_empty() {
        return Ok(Vec::new());
    }
    let mut full_path = Vec::with_capacity(view_argument.path.len() + 1 + path.len());
    full_path.extend_from_slice(&view_argument.path);
    full_path.push(terminal_psi::StructuralPathSegment::AllElements);
    full_path.extend_from_slice(path);
    let (selected, _) =
        terminal_psi::StructuralPathQualification::select(whole, projected, &full_path);
    if selected.is_empty() {
        return Ok(Vec::new());
    }
    let tip = crate::runtime_structural_path_tip(types, element, path).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar element view path has no declared carrier",
        ),
    )?;
    let terminal_psi::StructuralTypeShape::PrimitiveScalar(carrier) = tip.shape else {
        return Err(ScalarQualificationError::MalformedStructuralFoundation(
            "scalar element view path does not select a primitive carrier",
        ));
    };
    map_structural_to_scalar_domains(module, tip.id, carrier, &selected)
}

pub(super) fn validate_field_types(
    module: &TerminalModule,
) -> Result<(), ScalarQualificationError> {
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, ContentPlaceVersion, PlaceId, ScalarTerm, ScalarType,
    };
    use terminal_psi::StructuralTypeShape;
    for row in &module.types.scalar_qualifications.fields {
        let mut found = false;
        for owner in &module.types.structural_types {
            let (fields, cases) = match &owner.shape {
                StructuralTypeShape::Record { fields, .. } => (fields.as_slice(), &[][..]),
                StructuralTypeShape::Sum { cases } => (&[][..], cases.as_slice()),
                StructuralTypeShape::Mixed { fields, cases }
                | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                    (fields.as_slice(), cases.as_slice())
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => continue,
            };
            // A payload field belongs to its case: its path names the case,
            // and its predicate is owed only of a value in that case.
            for (field, case) in
                fields
                    .iter()
                    .map(|field| (field, None))
                    .chain(cases.iter().flat_map(|case| {
                        case.fields.iter().map(move |field| (field, Some(case.id)))
                    }))
                    .filter(|(field, _)| field.id == row.field)
            {
                found = true;
                if field.relevance.is_erased()
                    || field.field_type.scalar_type() != Some(row.value_type.scalar_type)
                    || (row.value_type.qualifications.is_empty()
                        && row.value_type.secrecy.is_public())
                {
                    return malformed("scalar field qualification changes its declared carrier");
                }
                if row.value_type.qualifications.is_empty() {
                    continue;
                }
                // An atomic field's resident domains are kept by each atomic
                // event (`validate_atomic_resident`), never by its owner's
                // `requires`: the cell is not a scalar its owner observes.
                if field.field_type.atomic_cell_type().is_some() {
                    for id in qualification_domains(module, row.value_type.qualifications).ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "atomic field names an absent qualification set",
                        ),
                    )? {
                        if !scalar_domain(module, *id)
                            .is_some_and(|domain| !(domain.carrier != row.value_type.scalar_type))
                        {
                            return malformed("atomic field lost its same-carrier domain");
                        }
                    }
                    if !atomic_resident_admits_zero(module, row.value_type.qualifications)? {
                        return malformed(
                            "atomic resident domain does not admit the cell's initial zero",
                        );
                    }
                    continue;
                }
                for id in qualification_domains(module, row.value_type.qualifications).ok_or(
                    ScalarQualificationError::MalformedStructuralFoundation(
                        "scalar field names an absent qualification set",
                    ),
                )? {
                    let domain = scalar_domain(module, *id)
                        .filter(|domain| domain.carrier == row.value_type.scalar_type)
                        .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                            "scalar field lost its same-carrier domain",
                        ))?;
                    let Some(predicate) = &domain.predicate else {
                        continue;
                    };
                    let root =
                        PlaceId::new(1).expect("the default domain has one symbolic self place");
                    let path = match case {
                        None => vec![CanonicalStructuralPathSegment::Field(field.id)],
                        Some(case) => vec![
                            CanonicalStructuralPathSegment::Case(case),
                            CanonicalStructuralPathSegment::Field(field.id),
                        ],
                    };
                    let term = match row.value_type.scalar_type {
                        ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                            version: ContentPlaceVersion::Current,
                            root,
                            path,
                            scalar_type,
                        },
                        ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                            version: ContentPlaceVersion::Current,
                            root,
                            path,
                            width,
                        },
                        _ if predicate.proposition == Proposition::Truth => continue,
                        _ => {
                            return malformed(
                                "scalar field predicate has no declared storage observation",
                            );
                        }
                    };
                    let expected = crate::substitution::clauses::substitute_clause(
                        &predicate.proposition,
                        &mut FieldSubject {
                            subject: predicate.subject,
                            term,
                        },
                    )
                    .map_err(ScalarQualificationError::MalformedStructuralFoundation)?;
                    // A true predicate imposes no default-domain clause,
                    // including on an inactive case. Issuer permission is a
                    // separate obligation and is not granted by this check.
                    let retained = expected == Proposition::Truth
                        || match case {
                            None => retains_predicate(&expected, owner.requires.iter()),
                            Some(case) => owner.requires.iter().any(|clause| {
                                case_guarded(clause, root, case, cases.len())
                                    .is_some_and(|owed| retains_predicate(&expected, owed.iter()))
                            }),
                        };
                    if !retained {
                        return malformed(
                            "scalar field's default domain lost its declared predicate",
                        );
                    }
                }
            }
        }
        if !found {
            return malformed("scalar field qualification has no declared field");
        }
    }
    Ok(())
}
