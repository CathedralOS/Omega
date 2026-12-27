// Validates byte-sequence and byte-view operations (field stores, subslices, lengths, reads,
// and writes) against their carrier shapes, access modes, and producer custody.

use super::*;
use semantic_vocabulary::IntegerSign;
use terminal_psi::StructuralAccess;
use terminal_psi::{
    ByteSequenceCarrier, StructuralArgument, StructuralTypeShape,
    nonlinear_multiplicity_pair_pattern,
};
use terminal_semantics::{
    arrival_parameter, arrival_parameter_canonical, byte_owned_call_result,
    byte_parameter_predicates, descriptor_reborrow_matches, fixed_byte_extent,
    projected_field_declaration, runtime_structural_field,
};

pub(crate) fn validate_structural_byte_view_field_store(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let types = analyses.types();
    let OperationKind::StructuralByteViewFieldStore {
        destination,
        path,
        field,
        source,
        ..
    } = &operation.kind
    else {
        unreachable!("dispatched validate_structural_byte_view_field_store")
    };
    if operation.result != OperationResult::Unit || destination == source {
        return malformed("byte view field store requires Unit and a distinct source");
    }
    let shared_view = ByteSequenceCarrier::BorrowedView {
        access: Some(StructuralAccess::SharedBorrow),
    };
    let view_slot = match field {
        Some(field) => {
            let (root_type, carrier_path) =
                field_store_carrier(analyses, machine, *destination, path, *field, canonical_ids)?;
            projected_field_declaration(types, root_type, carrier_path, *field).is_some_and(
                |candidate| candidate.field_type.byte_sequence_carrier() == Some(shared_view),
            )
        }
        None => {
            path.is_empty()
                && structural_place_type(machine, *destination).is_some_and(|home_type| {
                    types
                        .find_declaration(home_type)
                        .is_some_and(|declaration| {
                            matches!(
                                declaration.shape,
                                StructuralTypeShape::ByteSequence(
                                    ByteSequenceCarrier::BorrowedView {
                                        access: None | Some(StructuralAccess::SharedBorrow),
                                    }
                                )
                            )
                        })
                })
        }
    };
    if !view_slot {
        return malformed("byte view field store does not select a shared view slot");
    }
    if !structural_place_type(machine, *source).is_some_and(|source_type| {
        types
            .find_declaration(source_type)
            .is_some_and(|declaration| declaration.shape.is_borrowed_byte_view())
    }) {
        return malformed("byte view field store source has no descriptor carrier");
    }
    Ok(())
}

pub(crate) fn validate_structural_byte_sequence_field_store(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    let OperationKind::StructuralByteSequenceFieldStore {
        destination,
        path,
        field,
        source,
        length,
        ..
    } = &operation.kind
    else {
        unreachable!("dispatched validate_structural_byte_sequence_field_store")
    };
    if operation.result != OperationResult::Unit {
        return malformed("byte field store requires Unit");
    }
    let reference =
        reference_store_carrier(analyses, machine, *destination, path, *field, canonical_ids);
    let (destination_type, carrier_path) = if let Some(reference) = reference {
        reference
    } else if let Some(structural_type) =
        owned_store_carrier(analyses, machine, *destination, path, canonical_ids)
    {
        (structural_type, path.as_slice())
    } else {
        let parameter = if canonical_ids {
            arrival_parameter_canonical(machine, *destination)
        } else {
            arrival_parameter(machine, *destination)
        };
        let Some(parameter) = parameter else {
            return malformed("byte field store destination is not arrival storage");
        };
        if !matches!(
            parameter.access,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
        ) || !matches!(
            parameter.multiplicity,
            nonlinear_multiplicity_pair_pattern!()
        ) || !parameter.qualifications.is_empty()
            || !parameter.projected_qualifications.is_empty()
        {
            return malformed("byte field store has invalid destination custody");
        }
        (parameter.structural_type, path.as_slice())
    };
    if !is_static_structural_scalar_store_path(carrier_path)
        || super::super::super::has_entry_claims(machine, *destination)
        || super::super::super::has_entry_claims(machine, *source)
    {
        return malformed("byte field store has invalid destination custody");
    }
    let parent_type = validate_structural_path_in(analyses, destination_type, carrier_path)?;
    let bounded_field = types
        .find_declaration(parent_type)
        .is_some_and(|declaration| {
            if let StructuralTypeShape::Record { fields, .. } = &declaration.shape {
                fields.iter().any(|candidate| {
                    candidate.id == *field
                        && !candidate.relevance.is_erased()
                        && matches!(
                            candidate.field_type.byte_sequence_carrier(),
                            Some(ByteSequenceCarrier::BoundedOwned { .. })
                        )
                })
            } else {
                false
            }
        });
    if !bounded_field {
        return malformed("byte field store does not select a bounded byte field");
    }
    let Some(source_place) = machine.structural_place(*source) else {
        return malformed("byte field store source is unknown");
    };
    let mut owned_source = false;
    let source_type = match source_place.kind {
        StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        } => structural_type,
        StructuralPlaceKind::Parameter { .. } | StructuralPlaceKind::BlockParameter { .. } => {
            let parameter = if canonical_ids {
                arrival_parameter_canonical(machine, *source)
            } else {
                arrival_parameter(machine, *source)
            };
            let Some(parameter) = parameter.filter(|parameter| {
                parameter.multiplicity == StructuralMultiplicity::Unrestricted
                    && parameter.projected_qualifications.is_empty()
                    && ((parameter.access == StructuralAccess::SharedBorrow
                        && parameter.qualifications.is_empty())
                        || (parameter.access == StructuralAccess::Owned
                            && byte_parameter_predicates(module, parameter).is_some()))
            }) else {
                return malformed("byte field store source is not a readable whole byte carrier");
            };
            owned_source = parameter.access == StructuralAccess::Owned;
            parameter.structural_type
        }
        StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } => {
            let producer = if canonical_ids {
                let Some(producer) = machine.operation(producer) else {
                    return malformed("byte field store source has no producer");
                };
                producer
            } else {
                let mut producers = machine
                    .operations()
                    .filter(|operation| operation.id == producer);
                let Some(producer) = producers.next() else {
                    return malformed("byte field store source has no producer");
                };
                if producers.next().is_some() {
                    return malformed("byte field store source has inexact producer custody");
                }
                producer
            };
            let is_subslice_or_concat = matches!(
                producer.kind,
                OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
            );
            let owned_call = !is_subslice_or_concat
                && byte_owned_call_result(module, machine, *source).is_some();
            if !(owned_call || is_subslice_or_concat)
                || !producer.result.structural().is_some_and(|result| {
                    result.place == *source
                        && result.structural_type == structural_type
                        && result.multiplicity == StructuralMultiplicity::Unrestricted
                        && (owned_call || result.qualifications.is_empty())
                        && result.projected_qualifications.is_empty()
                        && result.claims.is_empty()
                })
            {
                return malformed("byte field store source has inexact producer custody");
            }
            owned_source = owned_call
                || matches!(
                    producer.kind,
                    OperationKind::EstablishByteSequenceConcatenation { .. }
                );
            structural_type
        }
        StructuralPlaceKind::Result
        | StructuralPlaceKind::ProviderAttachment { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. } => {
            return malformed("byte field store source is not an immutable whole view");
        }
    };
    let length_ok = scalar_index
        .unique_scalar_operation(*length)
        .is_some_and(|candidate| {
            matches!(&candidate.kind, OperationKind::ByteSequenceLength { source: measured } if measured.place == *source && measured.path.is_empty())
                && candidate.result.scalar_ref().is_some_and(|result| result.id == *length
                    && matches!(result.scalar_type, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Unsigned && integer.bits() == Some(64)))
        });
    if !types
        .find_declaration(source_type)
        .is_some_and(|declaration| match declaration.shape {
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. }) => {
                !owned_source
            }
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. }) => {
                owned_source
            }
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView { .. })
            | StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => false,
        })
        || !length_ok
    {
        return malformed("byte field store source or exact length is invalid");
    }
    Ok(())
}

pub(crate) fn validate_byte_sequence_subslice(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let types = analyses.types();
    let OperationKind::ByteSequenceSubslice { source, .. } = &operation.kind else {
        unreachable!("dispatched validate_byte_sequence_subslice")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("byte-sequence subslice requires a structural result");
    };
    if !matches!(result.multiplicity, nonlinear_multiplicity_pair_pattern!())
        || !result.qualifications.is_empty()
        || !result.projected_qualifications.is_empty()
        || !result.claims.is_empty()
        || !types
            .find_declaration(result.structural_type)
            .is_some_and(|row| {
                matches!(
                    row.shape,
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
                )
            })
        || !super::super::super::is_op_result_place(machine, operation, result)
    {
        return malformed("byte-sequence subslice requires its exact borrowed result place");
    }
    let (root, selected) = validate_byte_descriptor_source(analyses, machine, source, true)?;
    let source_occurrence_access = if source.path.is_empty() {
        (if canonical_ids {
            arrival_parameter_canonical(machine, source.place)
        } else {
            arrival_parameter(machine, source.place)
        })
        .and_then(|parameter| {
            if parameter.access != StructuralAccess::Owned {
                Some(parameter.access)
            } else {
                terminal_semantics::descriptor_results::descriptor_value_access_in(
                    types,
                    selected,
                    parameter.multiplicity,
                )
            }
        })
        .or_else(|| {
            machine
                .producing_operation(source.place)
                .and_then(|(operation, _)| operation.result.structural())
                .filter(|result| result.place == source.place)
                .or_else(|| {
                    (!canonical_ids).then(|| {
                        machine.operations().find_map(|operation| {
                            operation
                                .result
                                .structural()
                                .filter(|result| result.place == source.place)
                        })
                    })?
                })
                .and_then(|result| {
                    terminal_semantics::descriptor_results::descriptor_value_access_in(
                        types,
                        selected,
                        result.multiplicity,
                    )
                })
        })
        .or_else(|| {
            machine.structural_place(source.place).and_then(|place| {
                matches!(place.kind, StructuralPlaceKind::ByteSequenceLiteral { .. })
                    .then_some(StructuralAccess::SharedBorrow)
            })
        })
    } else {
        runtime_structural_field(types, root, &source.path)
            .and_then(|field| field.field_type.byte_sequence_carrier())
            .and_then(|carrier| match carrier {
                ByteSequenceCarrier::BorrowedView { access }
                | ByteSequenceCarrier::BoundedView { access, .. } => access,
                _ => None,
            })
    };
    let Some(result_access) = terminal_semantics::descriptor_results::descriptor_value_access_in(
        types,
        result.structural_type,
        result.multiplicity,
    ) else {
        return malformed("byte subslice result lacks descriptor permission");
    };
    if !descriptor_reborrow_matches(
        types,
        selected,
        source.access,
        source_occurrence_access,
        result.structural_type,
        result_access,
    ) {
        return malformed("byte subslice must preserve its selected descriptor and access");
    }
    Ok(())
}

pub(crate) fn validate_byte_sequence_length(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::ByteSequenceLength { source } = &operation.kind else {
        unreachable!("dispatched validate_byte_sequence_length")
    };
    super::validate_unsigned_result(
        operation,
        64,
        "byte-sequence length requires an unsigned 64-bit scalar result",
    )?;
    validate_byte_descriptor_source(analyses, machine, source, false)?;
    Ok(())
}

pub(crate) fn validate_byte_sequence_read(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::ByteSequenceRead { source, .. } = &operation.kind else {
        unreachable!("dispatched validate_byte_sequence_read")
    };
    let Some(result) = operation.result.scalar_ref() else {
        return malformed(
            "byte-sequence read requires an unsigned 8-, 32-, or 64-bit scalar result",
        );
    };
    let valid_scalar = matches!(
        result.scalar_type,
        semantic_vocabulary::ScalarType::Integer(integer)
            if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                && !integer.is_address()
                && matches!(integer.bits(), Some(8 | 32 | 64))
    );
    if !valid_scalar || result.qualifications != Default::default() {
        return malformed(
            "byte-sequence read requires an unsigned 8-, 32-, or 64-bit scalar result",
        );
    }
    validate_byte_descriptor_source(analyses, machine, source, false)?;
    Ok(())
}

pub(crate) fn validate_byte_sequence_write(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::ByteSequenceWrite { destination, .. } = &operation.kind else {
        unreachable!("dispatched validate_byte_sequence_write")
    };
    if operation.result != OperationResult::Unit {
        return malformed("storage or fence operation requires Unit");
    }
    if !matches!(
        destination.access,
        StructuralAccess::MutableBorrow | StructuralAccess::Owned
    ) {
        return malformed("byte-sequence write requires mutable access");
    }
    let Some(root) = structural_place_type(machine, destination.place) else {
        return malformed("byte descriptor has no source declaration");
    };
    let selected = validate_structural_path_in(analyses, root, &destination.path)?;
    if !analyses
        .types()
        .find_declaration(selected)
        .is_some_and(|declaration| {
            declaration.shape.is_borrowed_byte_carrier()
                || declaration.shape.is_bounded_owned_byte_sequence()
        })
    {
        return malformed("byte operation requires its exact selected byte descriptor");
    }
    Ok(())
}

fn validate_byte_descriptor_source(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    source: &StructuralArgument,
    borrowed_only: bool,
) -> Result<(StructuralTypeId, StructuralTypeId), CodecError> {
    let types = analyses.types();
    if source.access == StructuralAccess::WriteOnlyBorrow {
        return malformed("byte descriptor requires readable access");
    }
    let Some(root) = structural_place_type(machine, source.place) else {
        return malformed("byte descriptor has no source declaration");
    };
    let selected = validate_structural_path_in(analyses, root, &source.path)?;
    if !types.find_declaration(selected).is_some_and(|declaration| {
        declaration.shape.is_borrowed_byte_carrier()
            || (!borrowed_only
                && (declaration.shape.is_bounded_owned_byte_sequence()
                    || matches!(declaration.shape, StructuralTypeShape::FixedArray { .. })
                        && fixed_byte_extent(types, selected).is_some()))
    }) {
        return malformed("byte operation requires its exact selected byte descriptor");
    }
    Ok((root, selected))
}
