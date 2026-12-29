// Lowers record, sum-case, structural-array, trivial-affine, and zeroed/empty
// structural local establishment into target-unit operations.

use super::RowSite;
use super::aggregate_results::established_home;
use crate::target_lowering::LoweringError;
use abstract_operations::AbstractOperation;
use target_operations::TargetUnitOperation;
use terminal_psi::StructuralPathSegment;
use terminal_psi::{
    StructuralAccess, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
    StructuralTypeShape,
};

pub(crate) fn establish<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    let (psi_operation, result, fields, instantiated, result_case, elements) = match operation {
        AbstractOperation::EstablishRecord {
            psi_operation,
            result,
            fields,
            instantiated,
        } => (
            psi_operation,
            result,
            fields.as_slice(),
            Some(instantiated),
            None,
            None,
        ),
        AbstractOperation::EstablishCase {
            psi_operation,
            result,
            fields,
            result_case,
        } => (
            psi_operation,
            result,
            fields.as_slice(),
            None,
            Some(*result_case),
            None,
        ),
        AbstractOperation::EstablishStructuralArray {
            psi_operation,
            result,
            elements,
        } => (psi_operation, result, &[][..], None, None, Some(elements)),
        _ => return Err(LoweringError::unsupported_control_flow(function.machine)),
    };
    let result_home = super::aggregate_results::home(*psi_operation, result, types)?;
    let shape = &types
        .get(result.structural_type)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?
        .shape;
    let declarations: Vec<(
        Option<semantic_vocabulary::StructuralCaseId>,
        &StructuralFieldDeclaration,
    )> = match (shape, result_case) {
        (StructuralTypeShape::Record { fields, .. }, None) => fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .map(|field| (None, field))
            .collect(),
        (StructuralTypeShape::Sum { cases }, Some(result_case)) => cases
            .iter()
            .find(|case| case.id == result_case)
            .ok_or(LoweringError::unsupported_control_flow(function.machine))?
            .fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .map(|field| (Some(result_case), field))
            .collect(),
        (
            StructuralTypeShape::Mixed {
                fields: common,
                cases,
            }
            | StructuralTypeShape::TargetSum {
                fields: common,
                cases,
                ..
            },
            Some(result_case),
        ) => common
            .iter()
            .filter(|field| !matches!(field.field_type, StructuralFieldType::Erased { .. }))
            .map(|field| (None, field))
            .chain(
                cases
                    .iter()
                    .find(|case| case.id == result_case)
                    .ok_or(LoweringError::unsupported_control_flow(function.machine))?
                    .fields
                    .iter()
                    .filter(|field| !field.relevance.is_erased())
                    .map(|field| (Some(result_case), field)),
            )
            .collect(),
        (
            StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Literal(length),
                ..
            },
            None,
        ) if elements
            .is_some_and(|elements| u64::try_from(elements.len()).ok() == Some(*length)) =>
        {
            Vec::new()
        }
        (StructuralTypeShape::ElementView { access: None, .. }, None)
            if elements.is_some_and(|elements| {
                types
                    .owned_sequence(result.structural_type)
                    .is_ok_and(|layout| {
                        u64::try_from(elements.len()).is_ok_and(|length| length <= layout.capacity)
                    })
            }) =>
        {
            Vec::new()
        }
        _ => return Err(LoweringError::unsupported_control_flow(function.machine)),
    };
    if declarations.len() != fields.len() || live.structural_homes.contains_key(&result.place) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let mut consumed = Vec::new();
    let mut relocations = Vec::new();
    let mut moved_leaves = Vec::new();
    let element_type = match shape {
        StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. } => {
            Some(StructuralFieldType::Structural(*element))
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
        | StructuralTypeShape::TypeParameter => None,
    };
    enum Input<'a> {
        Field(&'a terminal_psi::RecordFieldValue),
        Element(&'a terminal_psi::StructuralArgument),
    }
    let operands = fields
        .iter()
        .zip(declarations.iter().copied())
        .map(|(field, (case, declaration))| {
            if field.field != declaration.id || declaration.relevance.is_erased() {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let mut destination = Vec::new();
            if let Some(case) = case {
                destination.push(terminal_psi::StructuralPathSegment::Case(case));
            }
            destination.push(StructuralPathSegment::Field(declaration.identity));
            Ok((
                instantiated
                    .and_then(|types| types.get(field.field))
                    .unwrap_or(&declaration.field_type),
                Some(declaration),
                destination,
                Input::Field(&field.value),
            ))
        })
        .chain(
            elements
                .into_iter()
                .flatten()
                .enumerate()
                .map(|(index, argument)| {
                    Ok((
                        element_type
                            .as_ref()
                            .ok_or(LoweringError::unsupported_control_flow(function.machine))?,
                        None,
                        vec![StructuralPathSegment::FixedIndex(index as u64)],
                        Input::Element(argument),
                    ))
                }),
        );
    for operand in operands {
        let (field_type, field_declaration, destination, value) = operand?;
        match value {
            Input::Field(terminal_psi::RecordFieldValue::Uninitialized) => continue,
            Input::Field(
                field @ (terminal_psi::RecordFieldValue::Scalar { value, .. }
                | terminal_psi::RecordFieldValue::PendingScalar { value }),
            ) => {
                let range_obligation = field.range_obligation();
                let source = super::scalar_sources::source(*value, function, live)?;
                let scalar_matches = field_type.scalar_type() == Some(source.scalar_type())
                    || matches!(
                        (field_type.scalar_type(), source.scalar_type()),
                        (
                            Some(semantic_vocabulary::ScalarType::Callable(_)),
                            semantic_vocabulary::ScalarType::Callable(_),
                        )
                    );
                if !scalar_matches
                    || terminal_semantics::scalar_field_requires_evidence(field_type)
                        != range_obligation.is_some()
                {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
            }
            Input::Field(terminal_psi::RecordFieldValue::Structural(argument))
            | Input::Element(argument) => {
                let byte_carrier = match field_type {
                    StructuralFieldType::Structural(child) => {
                        types
                            .get(*child)
                            .and_then(|declaration| match declaration.shape {
                                StructuralTypeShape::ByteSequence(carrier) => Some(carrier),
                                StructuralTypeShape::Opaque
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
                                | StructuralTypeShape::TypeParameter => None,
                            })
                    }
                    field_type @ StructuralFieldType::Scalar(_)
                    | field_type @ StructuralFieldType::Atomic(_)
                    | field_type @ StructuralFieldType::AtomicBoundedInteger(_)
                    | field_type @ StructuralFieldType::BoundedInteger(_)
                    | field_type @ StructuralFieldType::RefinedScalar(_)
                    | field_type @ StructuralFieldType::IeeeFloat(_)
                    | field_type @ StructuralFieldType::ByteSequence(_)
                    | field_type @ StructuralFieldType::PredicateByteSequence { .. }
                    | field_type @ StructuralFieldType::Erased { .. } => {
                        field_type.byte_sequence_carrier()
                    }
                }
                .filter(|carrier| {
                    matches!(
                        carrier,
                        terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                    )
                });
                let descriptor_member = match field_type {
                    StructuralFieldType::Structural(child) => {
                        types.get(*child).is_some_and(|child| {
                            matches!(child.shape, StructuralTypeShape::ElementView { .. })
                                || child.shape.is_borrowed_byte_carrier()
                        })
                    }
                    field_type @ StructuralFieldType::Scalar(_)
                    | field_type @ StructuralFieldType::Atomic(_)
                    | field_type @ StructuralFieldType::AtomicBoundedInteger(_)
                    | field_type @ StructuralFieldType::BoundedInteger(_)
                    | field_type @ StructuralFieldType::RefinedScalar(_)
                    | field_type @ StructuralFieldType::IeeeFloat(_)
                    | field_type @ StructuralFieldType::ByteSequence(_)
                    | field_type @ StructuralFieldType::PredicateByteSequence { .. }
                    | field_type @ StructuralFieldType::Erased { .. } => field_type
                        .byte_sequence_carrier()
                        .is_some_and(|carrier| carrier.is_borrowed()),
                };
                let atomic = field_type.atomic_cell_type();
                let nested = match field_type {
                    _ if atomic.is_some() => field_declaration
                        .and_then(|field| {
                            terminal_semantics::StructuralDeclarations::inline_carrier(
                                &types.declarations(),
                                field,
                            )
                        })
                        .filter(|carrier| {
                            matches!(carrier.shape, StructuralTypeShape::AtomicCell(cell)
                                if Some(cell) == atomic)
                        })
                        .map(|carrier| carrier.id)
                        .ok_or(LoweringError::unsupported_control_flow(function.machine))?,
                    StructuralFieldType::Structural(nested) => *nested,
                    _ if byte_carrier.is_some() => {
                        let nested = live
                            .structural_observation_type(function, argument.place)
                            .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
                        if !types.get(nested).is_some_and(|declaration| {
                            Some(&declaration.shape)
                                == byte_carrier.map(StructuralTypeShape::ByteSequence).as_ref()
                        }) {
                            return Err(LoweringError::unsupported_control_flow(function.machine));
                        }
                        nested
                    }
                    _ if descriptor_member => {
                        let nested = live
                            .structural_observation_type(function, argument.place)
                            .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
                        let expected = field_declaration.and_then(|field| {
                            terminal_semantics::StructuralDeclarations::inline_carrier(
                                &types.declarations(),
                                field,
                            )
                        });
                        if expected.is_none_or(|declaration| {
                            terminal_semantics::borrowed_referent_presentation(
                                types.declarations(),
                                nested,
                                declaration.id,
                            ) != Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
                        }) {
                            return Err(LoweringError::InvalidStructuralValueInput {
                                machine: function.machine,
                                place: argument.place,
                                reason: "the view descriptor differs from its receiving field carrier",
                            });
                        }
                        nested
                    }
                    StructuralFieldType::Scalar(_)
                    | StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
                    | StructuralFieldType::BoundedInteger(_)
                    | StructuralFieldType::RefinedScalar(_)
                    | StructuralFieldType::IeeeFloat(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
                    | StructuralFieldType::Erased { .. } => {
                        return Err(LoweringError::unsupported_control_flow(function.machine));
                    }
                };
                let reference_bearing = super::references::contains_reference(types, nested);
                let (selected, multiplicity) =
                    super::aggregate_results::value_input(function, types, live, argument)?;
                if selected != nested
                    || atomic.is_some() && multiplicity == StructuralMultiplicity::Unrestricted
                {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                // Non-unrestricted (affine/linear) inputs cannot be consumed
                // twice by the same aggregate construction, including via
                // overlapping parent/child paths in the same place.
                if argument.access != StructuralAccess::Owned
                    || (byte_carrier.is_some()
                        && multiplicity != StructuralMultiplicity::Unrestricted)
                    || (multiplicity != StructuralMultiplicity::Unrestricted
                        && consumed.iter().any(
                            |(place, path): &(
                                semantic_vocabulary::PlaceId,
                                Vec<terminal_psi::StructuralPathSegment>,
                            )| {
                                *place == argument.place
                                    && (path.starts_with(&argument.path)
                                        || argument.path.starts_with(path))
                            },
                        ))
                {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                if multiplicity != StructuralMultiplicity::Unrestricted {
                    consumed.push((argument.place, argument.path.to_vec()));
                }
                if reference_bearing && !descriptor_member {
                    super::references::subtree_leaves(
                        function,
                        types,
                        live,
                        &destination,
                        nested,
                        argument,
                        multiplicity != StructuralMultiplicity::Unrestricted,
                        &mut relocations,
                        &mut moved_leaves,
                    )?;
                }
            }
        }
    }
    if !live
        .references
        .entries_for_first_key(&result.place)
        .is_empty()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    for (place, path) in consumed {
        if path.is_empty() {
            live.structural_homes.remove(&place);
        }
    }
    super::references::relocate_leaves(live, Some(result.place), relocations, moved_leaves);
    live.structural_homes.insert(
        result.place,
        super::LiveStructuralHome::operation(*psi_operation, result, result_home.layout.shape()),
    );
    operations.push(if let Some(elements) = elements {
        TargetUnitOperation::EstablishStructuralArray {
            psi_operation: *psi_operation,
            result_home,
            elements: std::sync::Arc::from(elements.as_slice()),
        }
    } else {
        match result_case {
            Some(result_case) => TargetUnitOperation::EstablishCase {
                psi_operation: *psi_operation,
                result_home,
                result_case,
                fields: std::sync::Arc::from(fields),
            },
            None => TargetUnitOperation::EstablishRecord {
                psi_operation: *psi_operation,
                result_home,
                instantiated: instantiated.cloned().unwrap_or_default(),
                fields: std::sync::Arc::from(fields),
            },
        }
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn establish_trivial_affine_local<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::EstablishTrivialAffineLocal {
        psi_operation,
        place,
        structural_type,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    if !matches!(
        place.kind,
        semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal {
            structural_type: declared,
            construction: None,
            ..
        } if declared == structural_type.id
    ) || types.get(structural_type.id).copied() != Some(structural_type)
        || !matches!(&structural_type.shape, StructuralTypeShape::Record { fields, .. } if fields.is_empty())
        || live.structural_homes.contains_key(&place.id)
        || live
            .trivial_affine_locals
            .insert(place.id, (*psi_operation, structural_type.id))
            .is_some()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    operations.push(TargetUnitOperation::EstablishTrivialAffineLocal {
        psi_operation: *psi_operation,
        place: *place,
        structural_type: structural_type.clone(),
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn establish_structural_local<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::EstablishStructuralLocal {
        psi_operation,
        result,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let result_home = established_home(live, *psi_operation, result, types, function.machine)?;
    if types
        .get(result.structural_type)
        .is_some_and(|declaration| declaration.shape.is_view_descriptor())
        && live
            .views
            .insert(result.place, (*psi_operation, result.structural_type))
            .is_some()
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    operations.push(TargetUnitOperation::EstablishStructuralLocal {
        psi_operation: *psi_operation,
        result_home,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn establish_zeroed_structural<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::EstablishZeroedStructural {
        psi_operation,
        result,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let result_home = established_home(live, *psi_operation, result, types, function.machine)?;
    operations.push(TargetUnitOperation::EstablishZeroedStructural {
        psi_operation: *psi_operation,
        result_home,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}
