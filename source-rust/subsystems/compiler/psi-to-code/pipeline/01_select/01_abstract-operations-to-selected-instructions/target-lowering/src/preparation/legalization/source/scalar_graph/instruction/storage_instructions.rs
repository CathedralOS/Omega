// Projects retained structural, byte-sequence, and element-view storage operations into `LegalizedScalarInstructionKind`, validating custody invariants and resolving admitted runtime indices and bounds obligations.

use super::super::Error;
use crate::preparation::LegalizationError;
use legalized_operations::LegalizedScalarInstructionKind;
use semantic_vocabulary::{IntegerSign, IntegerValue, ScalarType};

/// A tag test reads its source, path, tag geometry and selector
/// operands from the retained target row.
pub(crate) fn project_structural_case_membership<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let target_operations::TargetUnitOperation::StructuralCaseMembership {
        psi_operation,
        result,
        source,
        path,
        case,
        case_tag,
        tag_byte_offset,
        tag_byte_size,
        discriminant,
        indices,
        pointer_slots,
    } = targeted
    else {
        return Err(Error::custody());
    };
    if !matches!(result.scalar_type, ScalarType::BooleanBits(_))
        || !matches!(tag_byte_size, 1 | 2 | 4 | 8)
        || pointer_slots.iter().any(|slot| {
            slot.scalar_descriptor
                || slot.index_start > slot.index_end
                || usize::try_from(slot.index_end)
                    .ok()
                    .is_none_or(|end| end > indices.len())
        })
    {
        return Err(Error::custody());
    }
    Ok(LegalizedScalarInstructionKind::StructuralCaseMembership {
        source: *source,
        path: std::sync::Arc::from(path.as_slice()),
        case: *case,
        case_tag: *case_tag,
        tag_byte_offset: *tag_byte_offset,
        tag_byte_size: *tag_byte_size,
        discriminant: *discriminant,
        indices: crate::preparation::legalization::runtime_indices::retained_operands(
            facts,
            machine,
            *psi_operation,
            indices,
        )?
        .into(),
        pointer_slots: std::sync::Arc::from(pointer_slots.as_slice()),
    })
}

/// Every leaf copy (a moved field, a whole value, a transformed
/// value or an empty-run boundary release) keeps its result home,
/// source path, offset and selector operands on the target row.
pub(crate) fn project_structural_leaf_copy<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let target_operations::TargetUnitOperation::StructuralLeafCopy {
        psi_operation,
        result_home,
        source,
        path,
        byte_offset,
        indices,
    } = targeted
    else {
        return Err(Error::custody());
    };
    let Some((operation, result)) = result_home.operation_result() else {
        return Err(Error::custody());
    };
    if operation != *psi_operation {
        return Err(Error::custody());
    }
    Ok(LegalizedScalarInstructionKind::StructuralLeafCopy {
        result: result.clone(),
        source: *source,
        path: path.clone(),
        byte_offset: *byte_offset,
        shape: result_home.layout.shape(),
        indices: crate::preparation::legalization::runtime_indices::retained_operands(
            facts,
            machine,
            *psi_operation,
            indices,
        )?
        .into(),
    })
}

/// A field store keeps its window, offset, value type and selector
/// operands on the target row; its shape comes from the shared
/// type catalog, not from the value's earlier definition.
pub(crate) fn project_structural_field_store<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    types: &crate::preparation::native_geometry::NativeGeometry<'_>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let target_operations::TargetUnitOperation::StoreStructuralField {
        streaming,
        psi_operation,
        destination,
        path,
        field,
        value,
        value_type,
        byte_offset,
        indices,
    } = targeted
    else {
        return Err(Error::custody());
    };
    Ok(LegalizedScalarInstructionKind::StoreStructuralField {
        streaming: *streaming,
        destination: destination.clone(),
        path: std::sync::Arc::from(path.as_slice()),
        field: *field,
        value: *value,
        byte_offset: *byte_offset,
        shape: crate::preparation::structural_inputs::shape(*value_type, types)
            .ok_or(Error::custody())?,
        indices: crate::preparation::legalization::runtime_indices::retained_operands(
            facts,
            machine,
            *psi_operation,
            indices,
        )?
        .into(),
    })
}

/// Length observations use the source, offset and selectors retained
/// by target lowering.
pub(crate) fn project_sequence_length<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    operation: semantic_vocabulary::OperationId,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    use target_operations::{TargetIntegerExpression, TargetScalarExpression, TargetUnitOperation};

    if let TargetUnitOperation::StructuralByteSequenceFieldLength {
        psi_operation,
        source,
        field,
        indices,
        ..
    } = targeted
    {
        if *psi_operation != operation {
            return Err(Error::custody());
        }
        return Ok(
            LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                source: source.clone(),
                field: *field,
                indices: crate::preparation::legalization::runtime_indices::retained_operands(
                    facts, machine, operation, indices,
                )?
                .into(),
            },
        );
    }
    let TargetUnitOperation::ScalarDefinition {
        result_home,
        expression:
            TargetScalarExpression::Integer {
                scalar_type,
                expression,
            },
    } = targeted
    else {
        return Err(Error::custody());
    };
    if result_home.defining_operation != operation
        || result_home.scalar_type != ScalarType::Integer(*scalar_type)
        || scalar_type.sign() != IntegerSign::Unsigned
        || scalar_type.bits() != Some(64)
    {
        return Err(Error::custody());
    }

    let retained_indices = |indices: &[target_operations::TargetStructuralRuntimeIndex]| -> Result<
        std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]>,
        LegalizationError,
    > {
        Ok(
            crate::preparation::legalization::runtime_indices::retained_operands(
                facts, machine, operation, indices,
            )?
            .into(),
        )
    };
    // Length descriptors live at byte offset 0 (length-only carrier) or 8 (after the
    // 8-byte data pointer in a 16-byte view descriptor); reject any other offset.
    Ok(match expression {
        TargetIntegerExpression::Immediate {
            source_value,
            value: IntegerValue::Unsigned(value),
        } if *source_value == result_home.source_value && u64::try_from(*value).is_ok() => {
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(*value))
        }
        TargetIntegerExpression::ByteSequenceLength {
            psi_operation,
            source_value,
            source,
            indices,
            length_byte_offset,
        } if *psi_operation == operation
            && *source_value == result_home.source_value
            && matches!(*length_byte_offset, 0 | 8) =>
        {
            LegalizedScalarInstructionKind::ByteSequenceLength {
                source: source.clone(),
                indices: retained_indices(indices)?,
                length_byte_offset: *length_byte_offset,
            }
        }
        TargetIntegerExpression::ElementViewLength {
            psi_operation,
            source_value,
            source,
            indices,
            length_byte_offset,
        } if *psi_operation == operation
            && *source_value == result_home.source_value
            && matches!(*length_byte_offset, 0 | 8) =>
        {
            LegalizedScalarInstructionKind::ElementViewLength {
                source: source.clone(),
                indices: retained_indices(indices)?,
                length_byte_offset: *length_byte_offset,
            }
        }
        TargetIntegerExpression::BlockParameter(_)
        | TargetIntegerExpression::ScalarHome(_)
        | TargetIntegerExpression::ByteSequenceRead { .. }
        | TargetIntegerExpression::ByteSequenceLength { .. }
        | TargetIntegerExpression::ElementViewRead { .. }
        | TargetIntegerExpression::ElementViewLength { .. }
        | TargetIntegerExpression::Immediate { .. }
        | TargetIntegerExpression::Parameter { .. }
        | TargetIntegerExpression::StructuralField { .. }
        | TargetIntegerExpression::BitwiseNot { .. }
        | TargetIntegerExpression::BitOp { .. }
        | TargetIntegerExpression::IntegerWiden { .. }
        | TargetIntegerExpression::IntegerExactCast { .. }
        | TargetIntegerExpression::BitwiseAnd { .. }
        | TargetIntegerExpression::BitwiseOr { .. }
        | TargetIntegerExpression::BitwiseXor { .. }
        | TargetIntegerExpression::Shift { .. }
        | TargetIntegerExpression::Arithmetic { .. }
        | TargetIntegerExpression::Trapping { .. } => return Err(Error::custody()),
    })
}

pub(crate) fn project_primitive_scalar_read<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let target_operations::TargetUnitOperation::PrimitiveScalarRead {
        storage_scalar,
        psi_operation,
        source,
        path,
        indices,
        ..
    } = targeted
    else {
        return Err(Error::custody());
    };
    // The producer retained the selector's scalar source, stride,
    // extent and proof key.
    Ok(LegalizedScalarInstructionKind::PrimitiveScalarRead {
        storage_scalar: *storage_scalar,
        source: *source,
        path: std::sync::Arc::from(path.as_slice()),
        indices: crate::preparation::legalization::runtime_indices::retained_operands(
            facts,
            machine,
            *psi_operation,
            indices,
        )?
        .into(),
    })
}

pub(crate) fn project_write_only_primitive_store<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let target_operations::TargetUnitOperation::WriteOnlyPrimitiveStore {
        psi_operation,
        destination,
        path,
        source,
        byte_offset,
        byte_size,
        indices,
        ..
    } = targeted
    else {
        return Err(Error::custody());
    };
    Ok(LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore {
        destination: destination.clone(),
        path: std::sync::Arc::from(path.as_slice()),
        value: abstract_operations::AbstractResult {
            value: source.source_value(),
            scalar_type: source.scalar_type(),
        },
        byte_offset: *byte_offset,
        byte_size: u8::try_from(*byte_size).map_err(|cause| Error::custody_with_cause(cause))?,
        indices: crate::preparation::legalization::runtime_indices::retained_operands(
            facts,
            machine,
            *psi_operation,
            indices,
        )?
        .into(),
    })
}

pub(crate) fn project_structural_scalar_field_store<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let target_operations::TargetUnitOperation::StructuralScalarFieldStore {
        psi_operation,
        destination,
        path,
        field,
        storage_scalar,
        field_byte_offset,
        field_byte_size,
        source,
        indices,
        ..
    } = targeted
    else {
        return Err(Error::custody());
    };
    Ok(LegalizedScalarInstructionKind::StructuralScalarFieldStore {
        destination: destination.clone(),
        path: std::sync::Arc::from(path.as_slice()),
        field: *field,
        storage_scalar: *storage_scalar,
        value: abstract_operations::AbstractResult {
            value: source.source_value(),
            scalar_type: source.scalar_type(),
        },
        byte_offset: *field_byte_offset,
        byte_size: *field_byte_size,
        indices: crate::preparation::legalization::runtime_indices::retained_operands(
            facts,
            machine,
            *psi_operation,
            indices,
        )?
        .into(),
    })
}

pub(crate) fn project_subslice<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    use target_operations::{TargetByteView, TargetElementView, TargetUnitOperation};
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 85+ variant TargetUnitOperation catalog"
    )]
    let (result, psi_operation, place, source, indices, start, end, length, obligation) =
        match targeted {
            TargetUnitOperation::ByteSequenceSubslice {
                result,
                view:
                    TargetByteView::Subslice {
                        psi_operation,
                        place,
                        source,
                        indices,
                        start,
                        end,
                        length,
                        obligation,
                    },
            }
            | TargetUnitOperation::ElementViewSubslice {
                result,
                view:
                    TargetElementView::Subslice {
                        psi_operation,
                        place,
                        source,
                        indices,
                        start,
                        end,
                        length,
                        obligation,
                    },
            } => (
                result,
                *psi_operation,
                *place,
                source,
                indices,
                start.operand_value(),
                end.operand_value(),
                *length,
                *obligation,
            ),
            _ => return Err(Error::custody()),
        };
    if place != result.place {
        return Err(Error::custody());
    }
    let indices: std::sync::Arc<[_]> =
        crate::preparation::legalization::runtime_indices::retained_operands(
            facts,
            machine,
            psi_operation,
            indices,
        )?
        .into();
    let accepted_fact = crate::preparation::legalization::obligations::retained_fact(
        facts,
        machine,
        psi_operation,
        obligation,
    )?;
    let kind = if matches!(targeted, TargetUnitOperation::ElementViewSubslice { .. }) {
        LegalizedScalarInstructionKind::ElementViewSubslice {
            result: result.clone(),
            source: source.clone(),
            indices,
            start,
            end,
            length,
            obligation,
            accepted_fact,
        }
    } else {
        LegalizedScalarInstructionKind::ByteSequenceSubslice {
            result: result.clone(),
            source: source.clone(),
            indices,
            start,
            end,
            length,
            obligation,
            accepted_fact,
        }
    };
    Ok(kind)
}

pub(crate) fn project_established_view<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    use target_operations::{TargetElementView, TargetElementViewRegion, TargetUnitOperation};
    let TargetUnitOperation::EstablishElementView {
        result,
        view:
            TargetElementView::Established {
                psi_operation,
                place,
                structural_type,
                source_argument,
                element,
                indices,
                region,
                ..
            },
    } = targeted
    else {
        return Err(Error::custody());
    };
    if *place != result.place || *structural_type != result.structural_type {
        return Err(Error::custody());
    }
    // The source argument and endpoint identities belong to this
    // view, alongside its physical backing recipe. Never recover
    // them from the body that happened to produce the view.
    let region = match region {
        TargetElementViewRegion::WholeCollection => {
            terminal_psi::ElementViewRegion::WholeCollection
        }
        TargetElementViewRegion::WholeRepresentation {
            source_length,
            obligation,
        } => terminal_psi::ElementViewRegion::WholeRepresentation {
            source_length: *source_length,
            obligation: *obligation,
        },
        TargetElementViewRegion::RepresentationBytes {
            start,
            end,
            obligation,
        } => terminal_psi::ElementViewRegion::RepresentationBytes {
            start: start.operand_value(),
            end: end.operand_value(),
            obligation: *obligation,
        },
    };
    let accepted_fact = match region {
        terminal_psi::ElementViewRegion::WholeCollection => None,
        terminal_psi::ElementViewRegion::WholeRepresentation { obligation, .. }
        | terminal_psi::ElementViewRegion::RepresentationBytes { obligation, .. } => Some(
            crate::preparation::legalization::obligations::retained_fact(
                facts,
                machine,
                *psi_operation,
                obligation,
            )?,
        ),
    };
    Ok(LegalizedScalarInstructionKind::EstablishElementView {
        indices: crate::preparation::legalization::runtime_indices::retained_operands(
            facts,
            machine,
            *psi_operation,
            indices,
        )?
        .into(),
        result: result.clone(),
        destination: *place,
        source: source_argument.clone(),
        element: *element,
        region,
        accepted_fact,
    })
}

/// The target row owns the replacement and each selector used to
/// reach its destination.
pub(crate) fn project_byte_view_store<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let target_operations::TargetUnitOperation::StructuralByteViewFieldStore {
        psi_operation,
        destination,
        field,
        source,
        indices,
    } = targeted
    else {
        return Err(Error::custody());
    };
    Ok(
        LegalizedScalarInstructionKind::StructuralByteViewFieldStore {
            destination: destination.clone(),
            field: *field,
            source: *source,
            indices: crate::preparation::legalization::runtime_indices::retained_operands(
                facts,
                machine,
                *psi_operation,
                indices,
            )?
            .into(),
        },
    )
}

pub(crate) fn project_structural_byte_sequence_field_read<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let target_operations::TargetUnitOperation::StructuralByteSequenceFieldRead {
        psi_operation,
        source,
        field,
        indices,
        index,
        length,
        obligation,
        ..
    } = targeted
    else {
        return Err(Error::custody());
    };
    Ok(
        LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
            source: source.clone(),
            field: *field,
            indices: crate::preparation::legalization::runtime_indices::retained_operands(
                facts,
                machine,
                *psi_operation,
                indices,
            )?
            .into(),
            index: index.source_value(),
            length: *length,
            obligation: *obligation,
            accepted_fact: crate::preparation::legalization::obligations::retained_fact(
                facts,
                machine,
                *psi_operation,
                *obligation,
            )?,
        },
    )
}

/// Checked byte reads and writes carry their scalar operands and
/// bounds keys in target lowering.
pub(crate) fn project_byte_access<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    operation: semantic_vocabulary::OperationId,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    use target_operations::{TargetIntegerExpression, TargetScalarExpression, TargetUnitOperation};

    let accepted = |obligation| {
        crate::preparation::legalization::obligations::retained_fact(
            facts, machine, operation, obligation,
        )
    };
    let retained_indices = |indices: &[target_operations::TargetStructuralRuntimeIndex]| -> Result<
        std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]>,
        LegalizationError,
    > {
        Ok(
            crate::preparation::legalization::runtime_indices::retained_operands(
                facts, machine, operation, indices,
            )?
            .into(),
        )
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 85+ variant TargetUnitOperation catalog"
    )]
    match targeted {
        TargetUnitOperation::ScalarDefinition {
            result_home,
            expression:
                TargetScalarExpression::Integer {
                    scalar_type,
                    expression:
                        TargetIntegerExpression::ByteSequenceRead {
                            psi_operation,
                            source_value,
                            source,
                            indices,
                            index,
                            length,
                            obligation,
                        },
                },
        } if *psi_operation == operation
            && result_home.defining_operation == operation
            && result_home.source_value == *source_value
            && result_home.scalar_type == ScalarType::Integer(*scalar_type)
            && scalar_type.sign() == IntegerSign::Unsigned
            && matches!(scalar_type.bits(), Some(8 | 32 | 64)) =>
        {
            Ok(LegalizedScalarInstructionKind::ByteSequenceRead {
                source: source.clone(),
                indices: retained_indices(indices)?,
                index: index.operand_value(),
                length: *length,
                obligation: *obligation,
                accepted_fact: accepted(*obligation)?,
            })
        }
        TargetUnitOperation::ByteSequenceWrite {
            psi_operation,
            destination,
            indices,
            index,
            value,
            length,
            obligation,
        } if *psi_operation == operation => Ok(LegalizedScalarInstructionKind::ByteSequenceWrite {
            destination: destination.clone(),
            indices: retained_indices(indices)?,
            index: index.source_value(),
            value: value.source_value(),
            length: *length,
            obligation: *obligation,
            accepted_fact: accepted(*obligation)?,
        }),
        _ => Err(Error::custody()),
    }
}

pub(crate) fn project_element_view_read<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    operation: semantic_vocabulary::OperationId,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<Option<LegalizedScalarInstructionKind>, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    use target_operations::{
        TargetBooleanExpression, TargetIntegerExpression, TargetScalarExpression,
        TargetUnitOperation,
    };
    use terminal_psi::StructuralPathSegment;

    let TargetUnitOperation::ScalarDefinition {
        result_home,
        expression,
    } = targeted
    else {
        return Ok(None);
    };
    let (owner, result, source, indices, index, length, obligation, path) = match expression {
        TargetScalarExpression::Integer {
            expression:
                TargetIntegerExpression::ElementViewRead {
                    psi_operation,
                    source_value,
                    source,
                    indices,
                    index,
                    length,
                    obligation,
                    path,
                    ..
                },
            ..
        }
        | TargetScalarExpression::Boolean(TargetBooleanExpression::ElementViewRead {
            psi_operation,
            source_value,
            source,
            indices,
            index,
            length,
            obligation,
            path,
            ..
        })
        | TargetScalarExpression::IeeeFloatElementViewRead {
            psi_operation,
            source_value,
            source,
            indices,
            index,
            length,
            obligation,
            path,
            ..
        } => (
            psi_operation,
            source_value,
            source,
            indices,
            index,
            length,
            obligation,
            path,
        ),
        TargetScalarExpression::Source(_)
        | TargetScalarExpression::Boolean(_)
        | TargetScalarExpression::Integer { .. } => return Ok(None),
    };
    // A checked by-value read may choose a runtime element of the
    // slice, but the scalar leaf inside that element is static.
    if *owner != operation
        || result_home.defining_operation != operation
        || result_home.source_value != *result
        || result_home.scalar_type != expression.scalar_type()
        || !path.iter().all(|segment| {
            matches!(
                segment,
                StructuralPathSegment::Field(_) | StructuralPathSegment::FixedIndex(_)
            )
        })
    {
        return Err(Error::custody());
    }
    Ok(Some(LegalizedScalarInstructionKind::ElementViewRead {
        source: source.clone(),
        index: index.operand_value(),
        length: *length,
        obligation: *obligation,
        accepted_fact: crate::preparation::legalization::obligations::retained_fact(
            facts,
            machine,
            operation,
            *obligation,
        )?,
        path: std::sync::Arc::from(path.as_slice()),
        indices: crate::preparation::legalization::runtime_indices::retained_operands(
            facts, machine, operation, indices,
        )?
        .into(),
    }))
}

#[cfg(test)]
mod retained_tests;
