// Defines `StructuralEffectObservation` and lowers each validated structural-effect operation into
// its concrete semantic observation.

use super::*;
use terminal_psi::StructuralArgument;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StructuralEffectObservation {
    NativeCodeLayoutEstablished {
        destination: semantic_vocabulary::PlaceId,
        machine: semantic_vocabulary::MachineId,
    },
    StorageAddressExposed {
        source: StructuralArgument,
        result: ValueId,
    },
    StorageAlignmentObserved {
        source: StructuralArgument,
        result: ValueId,
    },
    NativeReferenceEstablished {
        address: ValueId,
        element_count: Option<ValueId>,
        destination: PlaceId,
    },
    ReferenceMutabilityUpgraded {
        source: StructuralArgument,
        destination: PlaceId,
    },
    ReferenceEstablished {
        source: terminal_psi::StructuralArgument,
        destination: PlaceId,
    },
    ReferenceReleased {
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
    },
    PackedIntegerUnary {
        operation: semantic_vocabulary::PackedIntegerUnaryOperation,
        destination: PlaceId,
        source: StructuralArgument,
    },
    PackedFloatUnary {
        operation: semantic_vocabulary::PackedFloatUnaryOperation,
        destination: PlaceId,
        source: StructuralArgument,
    },
    PackedIntegerBinary {
        operation: semantic_vocabulary::PackedIntegerBinaryOperation,
        destination: PlaceId,
        left: StructuralArgument,
        right: StructuralArgument,
    },
    PackedFloatBinary {
        operation: semantic_vocabulary::PackedFloatBinaryOperation,
        destination: PlaceId,
        left: StructuralArgument,
        right: StructuralArgument,
    },
    PackedIntegerTernary {
        operation: semantic_vocabulary::PackedIntegerTernaryOperation,
        destination: PlaceId,
        a: StructuralArgument,
        b: StructuralArgument,
        c: StructuralArgument,
    },
    PackedFloatTernary {
        operation: semantic_vocabulary::PackedFloatTernaryOperation,
        destination: PlaceId,
        a: StructuralArgument,
        b: StructuralArgument,
        c: StructuralArgument,
    },
    ScalarArrayEstablished {
        destination: PlaceId,
        elements: Vec<ValueId>,
    },
    PrimitiveLocalEstablished {
        destination: PlaceId,
        value: ValueId,
        range_obligation: Option<semantic_vocabulary::ObligationId>,
    },
    PrimitiveRead {
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        result: ValueId,
    },
    CaseMembershipObserved {
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        case: StructuralCaseId,
        result: ValueId,
    },
    ByteSequenceFieldLengthRead {
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: StructuralFieldId,
        result: ValueId,
    },
    ByteSequenceFieldByteStored {
        destination: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: StructuralFieldId,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: ObligationId,
    },
    ByteSequenceFieldByteRead {
        source: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: StructuralFieldId,
        index: ValueId,
        length: ValueId,
        result: ValueId,
        obligation: ObligationId,
    },
    ByteSequenceStored {
        destination: PlaceId,
        source: PlaceId,
        length: ValueId,
        obligation: ObligationId,
    },
    ByteSequenceFieldStored {
        destination: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: StructuralFieldId,
        source: PlaceId,
        length: ValueId,
        obligation: ObligationId,
    },
    ByteViewFieldStored {
        destination: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: Option<StructuralFieldId>,
        source: PlaceId,
    },
    PrimitiveStored {
        destination: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        value: semantic_vocabulary::ValueId,
    },
    ScalarFieldStored {
        destination: PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: StructuralFieldId,
        value: ValueId,
    },
    ByteSequencePlaceEstablished {
        destination: PlaceId,
    },
    ByteSequenceLengthRead {
        source: StructuralArgument,
        result: ValueId,
    },
    ByteSequencePredicateEvaluated {
        operand: terminal_psi::control_flow::ByteSequenceOperand,
        predicate: terminal_psi::ByteSequencePredicate,
        result: ValueId,
    },
    ByteSequenceEqualEvaluated {
        left: terminal_psi::control_flow::ByteSequenceOperand,
        right: terminal_psi::control_flow::ByteSequenceOperand,
        result: ValueId,
    },
    ByteSequenceRead {
        source: StructuralArgument,
        index: ValueId,
        length: ValueId,
        result: ValueId,
        obligation: ObligationId,
    },
    ByteSequenceWrite {
        destination: StructuralArgument,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: ObligationId,
    },
    ByteSequenceSubslice {
        source: StructuralArgument,
        start: ValueId,
        end: ValueId,
        length: ValueId,
        destination: PlaceId,
        obligation: ObligationId,
    },
    ElementViewEstablished {
        source: terminal_psi::StructuralArgument,
        destination: PlaceId,
        region: terminal_psi::ElementViewRegion,
    },
    ElementCountRead {
        source: terminal_psi::StructuralArgument,
        result: ValueId,
    },
    ElementViewRead {
        source: StructuralArgument,
        index: ValueId,
        length: ValueId,
        result: ValueId,
        obligation: ObligationId,
    },
    ElementViewWrite {
        destination: StructuralArgument,
        path: Vec<terminal_psi::StructuralPathSegment>,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: ObligationId,
    },
    ElementViewSubslice {
        source: StructuralArgument,
        start: ValueId,
        end: ValueId,
        length: ValueId,
        destination: PlaceId,
        obligation: ObligationId,
    },
    ElementViewFixedArray {
        source: StructuralArgument,
        length: ValueId,
        extent: u64,
        destination: PlaceId,
        obligation: ObligationId,
    },
    BooleanFieldEquation(Proposition),
    ScalarFieldEquation(Proposition),
    PortWrite {
        service: ServiceId,
        port: u16,
        value: u8,
    },
    AffinePlaceEstablished {
        destination: PlaceId,
    },
    StructuralArrayEstablished {
        destination: PlaceId,
        elements: Vec<terminal_psi::StructuralArgument>,
    },
    RecordEstablished {
        destination: PlaceId,
        fields: Vec<terminal_psi::RecordFieldInitializer>,
    },
    StructuralCaseEstablished {
        membership: Proposition,
        destination: PlaceId,
        fields: Vec<terminal_psi::RecordFieldInitializer>,
    },
    ScalarCaseEstablished {
        membership: Proposition,
        fields: Vec<terminal_psi::ScalarCaseField>,
    },
}

impl StructuralEffectObservation {}

pub fn structural_effect_leaf_observation(
    operation: &Operation,
) -> Result<Option<StructuralEffectObservation>, OperationSemanticError> {
    let tag = OperationSemanticTag::for_operation(&operation.kind);
    let Some(row) = StructuralEffectSemanticRow::for_tag(tag) else {
        return Ok(None);
    };
    ensure_canonical_structural_effect_rows_valid()?;
    let schema = row.schema;
    validate_structural_effect_result(operation, tag, schema)?;
    let observation = match (schema.action, &operation.kind) {
        (
            StructuralEffectAction::BorrowAt,
            OperationKind::BorrowAt {
                address,
                element_count,
            },
        ) => {
            let result = native_borrow_result(operation, tag, schema)?;
            StructuralEffectObservation::NativeReferenceEstablished {
                address: *address,
                element_count: *element_count,
                destination: result,
            }
        }
        (
            StructuralEffectAction::UpgradeMutability,
            OperationKind::UpgradeMutability { source },
        ) => {
            let destination = native_borrow_result(operation, tag, schema)?;
            if source.access != terminal_psi::StructuralAccess::SharedBorrow {
                return Err(OperationSemanticError::StructuralEffectActionShapeMismatch(
                    tag,
                ));
            }
            StructuralEffectObservation::ReferenceMutabilityUpgraded {
                source: source.clone(),
                destination,
            }
        }
        (
            StructuralEffectAction::EstablishReference,
            OperationKind::EstablishReference { source, .. },
        )
        | (
            StructuralEffectAction::EstablishAccessReference,
            OperationKind::EstablishAccessReference { source, .. },
        ) => {
            let result = operation.result.structural().ok_or(
                OperationSemanticError::StructuralEffectResultShapeMismatch(tag),
            )?;
            if !matches!(
                source.access,
                terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::SharedBorrow
            ) || Some(result.multiplicity) != schema.required_result_multiplicity()
                || !result.qualifications.is_empty()
                || result.projected_qualifications.iter().any(|row| {
                    row.path.first() != Some(&terminal_psi::StructuralPathSegment::Referent)
                })
                || !result.claims.is_empty()
            {
                return Err(OperationSemanticError::StructuralEffectActionShapeMismatch(
                    tag,
                ));
            }
            StructuralEffectObservation::ReferenceEstablished {
                source: source.clone(),
                destination: result.place,
            }
        }
        (
            StructuralEffectAction::ReleaseReference,
            OperationKind::ReleaseReference { source, path },
        ) => StructuralEffectObservation::ReferenceReleased {
            source: *source,
            path: path.clone(),
        },
        (
            StructuralEffectAction::EstablishPrimitiveLocal,
            OperationKind::EstablishPrimitiveLocal {
                value,
                range_obligation,
            },
        ) => {
            let result = operation.result.structural().ok_or(
                OperationSemanticError::StructuralEffectResultShapeMismatch(tag),
            )?;
            StructuralEffectObservation::PrimitiveLocalEstablished {
                destination: result.place,
                value: *value,
                range_obligation: *range_obligation,
            }
        }
        (
            StructuralEffectAction::ExposeStorageAddress,
            OperationKind::StorageAddress { source },
        )
        | (
            StructuralEffectAction::ObserveStorageAlignment,
            OperationKind::StorageAlignment { source },
        ) => {
            use terminal_psi::StorageLocationQuery;
            let query = if matches!(&operation.kind, OperationKind::StorageAddress { .. }) {
                StorageLocationQuery::Address
            } else {
                StorageLocationQuery::Alignment
            };
            let result = operation
                .result
                .scalar()
                .filter(|result| query.admits_result(result.scalar_type))
                .ok_or(OperationSemanticError::StructuralEffectResultShapeMismatch(
                    tag,
                ))?;
            if source.access != terminal_psi::StructuralAccess::SharedBorrow {
                return Err(OperationSemanticError::StructuralEffectResultShapeMismatch(
                    tag,
                ));
            }
            match query {
                StorageLocationQuery::Address => {
                    StructuralEffectObservation::StorageAddressExposed {
                        source: source.clone(),
                        result: result.id,
                    }
                }
                StorageLocationQuery::Alignment => {
                    StructuralEffectObservation::StorageAlignmentObserved {
                        source: source.clone(),
                        result: result.id,
                    }
                }
            }
        }
        (
            StructuralEffectAction::ReadPrimitive,
            OperationKind::PrimitiveScalarRead { source, path },
        ) => {
            let result = operation.result.scalar().ok_or(
                OperationSemanticError::StructuralEffectResultShapeMismatch(tag),
            )?;
            StructuralEffectObservation::PrimitiveRead {
                source: *source,
                path: path.clone(),
                result: result.id,
            }
        }
        (
            StructuralEffectAction::ObserveCaseMembership,
            OperationKind::StructuralCaseMembership { source, path, case },
        ) => StructuralEffectObservation::CaseMembershipObserved {
            source: *source,
            path: path.clone(),
            case: *case,
            result: operation.result.expect_scalar().id,
        },
        (
            StructuralEffectAction::ReadByteSequenceFieldLength,
            OperationKind::StructuralByteSequenceFieldLength {
                source,
                path,
                field,
            },
        ) => StructuralEffectObservation::ByteSequenceFieldLengthRead {
            source: *source,
            path: path.clone(),
            field: *field,
            result: operation.result.expect_scalar().id,
        },
        (
            StructuralEffectAction::StoreByteSequenceFieldByte,
            OperationKind::StructuralByteSequenceFieldByteStore {
                destination,
                path,
                field,
                index,
                value,
                length,
                obligation,
            },
        ) => StructuralEffectObservation::ByteSequenceFieldByteStored {
            destination: *destination,
            path: path.clone(),
            field: *field,
            index: *index,
            value: *value,
            length: *length,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::ReadByteSequenceFieldByte,
            OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                index,
                length,
                obligation,
            },
        ) => StructuralEffectObservation::ByteSequenceFieldByteRead {
            source: *source,
            path: path.clone(),
            field: *field,
            index: *index,
            length: *length,
            result: operation.result.expect_scalar().id,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::EstablishByteSequenceSubslice,
            OperationKind::ByteSequenceSubslice {
                source,
                start,
                end,
                length,
                obligation,
            },
        ) => StructuralEffectObservation::ByteSequenceSubslice {
            source: source.clone(),
            start: *start,
            end: *end,
            length: *length,
            destination: operation
                .result
                .structural()
                .expect("validated structural result")
                .place,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::EstablishElementView,
            OperationKind::EstablishElementView {
                destination,
                source,
                region,
                ..
            },
        )
        | (
            StructuralEffectAction::EstablishMutableElementView,
            OperationKind::EstablishMutableElementView {
                destination,
                source,
                region,
                ..
            },
        ) => {
            operation.result.structural().ok_or(
                OperationSemanticError::StructuralEffectResultShapeMismatch(tag),
            )?;
            StructuralEffectObservation::ElementViewEstablished {
                source: source.clone(),
                destination: *destination,
                region: *region,
            }
        }
        (
            StructuralEffectAction::ReadElementViewLength,
            OperationKind::ElementViewLength { source },
        )
        | (
            StructuralEffectAction::ReadFixedArrayLength,
            OperationKind::FixedArrayLength { source },
        ) => StructuralEffectObservation::ElementCountRead {
            source: source.clone(),
            result: operation.result.expect_scalar().id,
        },
        (
            StructuralEffectAction::ReadElementView,
            OperationKind::ElementViewRead {
                source,
                index,
                length,
                obligation,
                ..
            },
        ) => StructuralEffectObservation::ElementViewRead {
            source: source.clone(),
            index: *index,
            length: *length,
            result: operation.result.expect_scalar().id,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::EstablishElementViewSubslice,
            OperationKind::ElementViewSubslice {
                source,
                start,
                end,
                length,
                obligation,
            },
        ) => StructuralEffectObservation::ElementViewSubslice {
            source: source.clone(),
            start: *start,
            end: *end,
            length: *length,
            destination: operation
                .result
                .structural()
                .expect("validated structural result")
                .place,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::EstablishElementViewFixedArray,
            OperationKind::ElementViewFixedArray {
                source,
                length,
                extent,
                obligation,
            },
        ) => StructuralEffectObservation::ElementViewFixedArray {
            source: source.clone(),
            length: *length,
            extent: *extent,
            destination: operation
                .result
                .structural()
                .ok_or(OperationSemanticError::StructuralEffectResultShapeMismatch(
                    tag,
                ))?
                .place,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::ReadByteSequence,
            OperationKind::ByteSequenceRead {
                source,
                index,
                length,
                obligation,
            },
        ) => StructuralEffectObservation::ByteSequenceRead {
            source: source.clone(),
            index: *index,
            length: *length,
            result: operation.result.expect_scalar().id,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::WriteByteSequence,
            OperationKind::ByteSequenceWrite {
                destination,
                index,
                value,
                length,
                obligation,
            },
        ) => StructuralEffectObservation::ByteSequenceWrite {
            destination: destination.clone(),
            index: *index,
            value: *value,
            length: *length,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::ReadByteSequenceLength,
            OperationKind::ByteSequenceLength { source },
        ) => StructuralEffectObservation::ByteSequenceLengthRead {
            source: source.clone(),
            result: operation.result.expect_scalar().id,
        },
        (
            StructuralEffectAction::EvaluateByteSequencePredicate,
            OperationKind::ByteSequencePredicate { operand, predicate },
        ) => StructuralEffectObservation::ByteSequencePredicateEvaluated {
            operand: operand.clone(),
            predicate: *predicate,
            result: operation.result.expect_scalar().id,
        },
        (
            StructuralEffectAction::EvaluateByteSequenceEqual,
            OperationKind::ByteSequenceEqual { left, right },
        ) => StructuralEffectObservation::ByteSequenceEqualEvaluated {
            left: left.clone(),
            right: right.clone(),
            result: operation.result.expect_scalar().id,
        },
        (
            StructuralEffectAction::WriteElementView,
            OperationKind::ElementViewWrite {
                destination,
                path,
                index,
                value,
                length,
                obligation,
            },
        ) => StructuralEffectObservation::ElementViewWrite {
            destination: destination.clone(),
            path: path.clone(),
            index: *index,
            value: *value,
            length: *length,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::StorePrimitive,
            OperationKind::WriteOnlyPrimitiveStore {
                destination,
                value,
                path,
                ..
            },
        ) => StructuralEffectObservation::PrimitiveStored {
            destination: *destination,
            path: path.clone(),
            value: *value,
        },
        (
            StructuralEffectAction::StoreByteSequence,
            OperationKind::ByteSequenceStore {
                destination,
                source,
                length,
                obligation,
            },
        ) => StructuralEffectObservation::ByteSequenceStored {
            destination: *destination,
            source: *source,
            length: *length,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::StoreByteSequenceField,
            OperationKind::StructuralByteSequenceFieldStore {
                destination,
                path,
                field,
                source,
                length,
                obligation,
            },
        ) => StructuralEffectObservation::ByteSequenceFieldStored {
            destination: *destination,
            path: path.clone(),
            field: *field,
            source: *source,
            length: *length,
            obligation: *obligation,
        },
        (
            StructuralEffectAction::StoreByteViewField,
            OperationKind::StructuralByteViewFieldStore {
                destination,
                path,
                field,
                source,
                ..
            },
        ) => StructuralEffectObservation::ByteViewFieldStored {
            destination: *destination,
            path: path.clone(),
            field: *field,
            source: *source,
        },
        (
            StructuralEffectAction::StoreScalarField,
            OperationKind::StructuralScalarFieldStore {
                destination,
                path,
                field,
                value,
                ..
            },
        ) => StructuralEffectObservation::ScalarFieldStored {
            destination: *destination,
            path: path.clone(),
            field: *field,
            value: *value,
        },
        (
            StructuralEffectAction::PackedIntegerUnary,
            OperationKind::PackedIntegerUnary {
                operation: packed,
                source,
            },
        ) => {
            let result = operation
                .result
                .structural()
                .ok_or(OperationSemanticError::StructuralEffectSchemaMismatch(tag))?;
            StructuralEffectObservation::PackedIntegerUnary {
                operation: *packed,
                destination: result.place,
                source: source.clone(),
            }
        }
        (
            StructuralEffectAction::PackedFloatUnary,
            OperationKind::PackedFloatUnary {
                operation: packed,
                source,
            },
        ) => {
            let result = operation
                .result
                .structural()
                .ok_or(OperationSemanticError::StructuralEffectSchemaMismatch(tag))?;
            StructuralEffectObservation::PackedFloatUnary {
                operation: *packed,
                destination: result.place,
                source: source.clone(),
            }
        }
        (
            StructuralEffectAction::PackedIntegerBinary,
            OperationKind::PackedIntegerBinary {
                operation: packed,
                left,
                right,
            },
        ) => {
            let result = operation
                .result
                .structural()
                .ok_or(OperationSemanticError::StructuralEffectSchemaMismatch(tag))?;
            StructuralEffectObservation::PackedIntegerBinary {
                operation: *packed,
                destination: result.place,
                left: left.clone(),
                right: right.clone(),
            }
        }
        (
            StructuralEffectAction::PackedFloatBinary,
            OperationKind::PackedFloatBinary {
                operation: packed,
                left,
                right,
            },
        ) => {
            let result = operation
                .result
                .structural()
                .ok_or(OperationSemanticError::StructuralEffectSchemaMismatch(tag))?;
            StructuralEffectObservation::PackedFloatBinary {
                operation: *packed,
                destination: result.place,
                left: left.clone(),
                right: right.clone(),
            }
        }
        (
            StructuralEffectAction::PackedIntegerTernary,
            OperationKind::PackedIntegerTernary {
                operation: packed,
                a: first_operand,
                b: second_operand,
                c: third_operand,
            },
        ) => {
            let result = operation
                .result
                .structural()
                .ok_or(OperationSemanticError::StructuralEffectSchemaMismatch(tag))?;
            StructuralEffectObservation::PackedIntegerTernary {
                operation: *packed,
                destination: result.place,
                a: first_operand.clone(),
                b: second_operand.clone(),
                c: third_operand.clone(),
            }
        }
        (
            StructuralEffectAction::PackedFloatTernary,
            OperationKind::PackedFloatTernary {
                operation: packed,
                a: first_operand,
                b: second_operand,
                c: third_operand,
            },
        ) => {
            let result = operation
                .result
                .structural()
                .ok_or(OperationSemanticError::StructuralEffectSchemaMismatch(tag))?;
            StructuralEffectObservation::PackedFloatTernary {
                operation: *packed,
                destination: result.place,
                a: first_operand.clone(),
                b: second_operand.clone(),
                c: third_operand.clone(),
            }
        }
        (
            StructuralEffectAction::EstablishScalarArray,
            OperationKind::EstablishScalarArray { elements },
        ) => {
            let result = operation
                .result
                .structural()
                .ok_or(OperationSemanticError::StructuralEffectSchemaMismatch(tag))?;
            StructuralEffectObservation::ScalarArrayEstablished {
                destination: result.place,
                elements: elements.clone(),
            }
        }
        (
            StructuralEffectAction::EstablishScalarCase,
            OperationKind::EstablishScalarCase {
                result_case,
                fields,
            },
        ) => {
            let result = operation
                .result
                .structural()
                .expect("validated scalar-case structural result");
            StructuralEffectObservation::ScalarCaseEstablished {
                membership: Proposition::StructuralCaseMembership {
                    subject: StructuralCaseSubject::new(result.place, Vec::new()),
                    case: *result_case,
                },
                fields: fields.clone(),
            }
        }
        (
            StructuralEffectAction::EstablishStructuralCase,
            OperationKind::EstablishStructuralCase {
                result_case,
                fields,
            },
        ) => {
            let result = operation
                .result
                .structural()
                .expect("validated structural-case structural result");
            StructuralEffectObservation::StructuralCaseEstablished {
                membership: Proposition::StructuralCaseMembership {
                    subject: StructuralCaseSubject::new(result.place, Vec::new()),
                    case: *result_case,
                },
                destination: result.place,
                fields: fields.clone(),
            }
        }
        (
            StructuralEffectAction::ReadScalarField,
            OperationKind::ScalarStructuralField {
                source,
                path,
                field,
            },
        ) => {
            let result = operation
                .result
                .scalar_ref()
                .expect("validated scalar structural-field result");
            let field_path = path
                .iter()
                .copied()
                .chain(std::iter::once(
                    semantic_vocabulary::CanonicalStructuralPathSegment::Field(*field),
                ))
                .collect();
            let field_term = match result.scalar_type {
                // The ordinary storage read retains the code value.
                // Opaque code has no mathematical field equation.
                ScalarType::Callable(_) => return Ok(None),
                ScalarType::Integer(integer) => {
                    ScalarTerm::integer_field_path(*source, field_path, integer)
                }
                ScalarType::IeeeFloat(format) => {
                    ScalarTerm::ieee_float_field_path(*source, field_path, format)
                }
                ScalarType::BooleanBits(_) => ScalarTerm::boolean_field_path(*source, field_path),
            };
            StructuralEffectObservation::ScalarFieldEquation(Proposition::Equal(
                ScalarTerm::value(result.id, result.scalar_type),
                field_term,
            ))
        }
        (
            StructuralEffectAction::EstablishByteSequencePlace,
            OperationKind::EstablishByteSequenceLiteral { destination, .. },
        ) => StructuralEffectObservation::ByteSequencePlaceEstablished {
            destination: *destination,
        },
        (
            StructuralEffectAction::ReadBooleanField,
            OperationKind::BooleanStructuralField {
                source,
                path,
                field,
            },
        ) => {
            let result = operation
                .result
                .scalar_ref()
                .expect("validated Boolean structural-field result");
            let mut full_path = Vec::with_capacity(path.len() + 1);
            full_path.extend_from_slice(path);
            full_path.push(semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                *field,
            ));
            StructuralEffectObservation::BooleanFieldEquation(Proposition::Equal(
                ScalarTerm::value(result.id, result.scalar_type),
                ScalarTerm::boolean_field_path(*source, full_path),
            ))
        }
        (
            StructuralEffectAction::EmitPortWrite,
            OperationKind::PortWrite {
                service,
                port,
                value,
            },
        ) => StructuralEffectObservation::PortWrite {
            service: *service,
            port: *port,
            value: *value,
        },
        (
            StructuralEffectAction::EstablishAffinePlace,
            OperationKind::EstablishTrivialAffineLocal { destination },
        ) => StructuralEffectObservation::AffinePlaceEstablished {
            destination: *destination,
        },
        (
            StructuralEffectAction::EstablishStructuralArray,
            OperationKind::EstablishStructuralArray { elements },
        ) => {
            let result = operation
                .result
                .structural()
                .expect("validated complete array result");
            StructuralEffectObservation::StructuralArrayEstablished {
                destination: result.place,
                elements: elements.clone(),
            }
        }
        (
            StructuralEffectAction::EstablishNativeCodeLayout,
            OperationKind::EstablishNativeCodeLayout { machine },
        ) => {
            let result = operation.result.structural().ok_or(
                OperationSemanticError::StructuralEffectActionShapeMismatch(tag),
            )?;
            StructuralEffectObservation::NativeCodeLayoutEstablished {
                destination: result.place,
                machine: *machine,
            }
        }
        (StructuralEffectAction::EstablishRecord, OperationKind::EstablishRecord { fields }) => {
            let result = operation
                .result
                .structural()
                .expect("validated scalar-record structural result");
            StructuralEffectObservation::RecordEstablished {
                destination: result.place,
                fields: fields.clone(),
            }
        }
        _ => {
            return Err(OperationSemanticError::StructuralEffectActionShapeMismatch(
                tag,
            ));
        }
    };
    Ok(Some(observation))
}

// Compares two descriptor coordinates while ignoring per-use obligation metadata on runtime indices.
pub fn same_descriptor_coordinate(
    left: &terminal_psi::StructuralArgument,
    right: &terminal_psi::StructuralArgument,
) -> bool {
    left.place == right.place
        && left.access == right.access
        && left.path.len() == right.path.len()
        && left
            .path
            .iter()
            .zip(&right.path)
            .all(|(left, right)| match (left, right) {
                (
                    terminal_psi::StructuralPathSegment::RuntimeIndex { index: left, .. },
                    terminal_psi::StructuralPathSegment::RuntimeIndex { index: right, .. },
                ) => left == right,
                _ => left == right,
            })
}

fn native_borrow_result(
    operation: &Operation,
    tag: OperationSemanticTag,
    schema: StructuralEffectLeafSchema,
) -> Result<PlaceId, OperationSemanticError> {
    let result = operation.result.structural().ok_or(
        OperationSemanticError::StructuralEffectResultShapeMismatch(tag),
    )?;
    if Some(result.multiplicity) != schema.required_result_multiplicity()
        || !result.qualifications.is_empty()
        || !result.projected_qualifications.is_empty()
        || !result.additional_input_qualifications.is_empty()
        || !result.qualification_establishments.is_empty()
        || !result.claims.is_empty()
    {
        return Err(OperationSemanticError::StructuralEffectActionShapeMismatch(
            tag,
        ));
    }
    Ok(result.place)
}
