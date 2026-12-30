// Checks reference and view-descriptor compatibility, reborrow access
// ceilings, scalar view admission, and projection accessibility.

use crate::descriptors::descriptor_results::descriptor_value_access_in;
use crate::runtime_structural_path_tip;
use semantic_vocabulary::IntegerSign;
use semantic_vocabulary::{ScalarType, StructuralTypeId};
use terminal_psi::types::representation_views::{
    reference_storage_byte_width, reference_storage_view_is_compatible,
    scalar_reference_view_is_total,
};

pub fn shared_descriptor_copy_matches<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    source: StructuralTypeId,
    occurrence_access: Option<StructuralAccess>,
    destination: StructuralTypeId,
    destination_multiplicity: terminal_psi::StructuralMultiplicity,
) -> bool {
    let Some(source) = crate::structural_declaration(types.clone(), source) else {
        return false;
    };
    let Some(destination) = crate::structural_declaration(types.clone(), destination) else {
        return false;
    };
    descriptor_geometry_matches(&source.shape, &destination.shape)
        && descriptor_declared_access(&source.shape)
            .flatten()
            .or(occurrence_access)
            == Some(StructuralAccess::SharedBorrow)
        && descriptor_value_access_in(types, destination.id, destination_multiplicity)
            == Some(StructuralAccess::SharedBorrow)
}

pub fn descriptor_copy_matches<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    source: StructuralTypeId,
    occurrence_access: Option<StructuralAccess>,
    destination: StructuralTypeId,
    destination_multiplicity: terminal_psi::StructuralMultiplicity,
) -> bool {
    let Some(source) = crate::structural_declaration(types.clone(), source) else {
        return false;
    };
    let Some(destination) = crate::structural_declaration(types.clone(), destination) else {
        return false;
    };
    let Some(source_access) = descriptor_declared_access(&source.shape)
        .flatten()
        .or(occurrence_access)
    else {
        return false;
    };
    let Some(destination_access) =
        descriptor_value_access_in(types, destination.id, destination_multiplicity)
    else {
        return false;
    };
    descriptor_geometry_matches(&source.shape, &destination.shape)
        && (source_access == destination_access
            || (source_access == StructuralAccess::MutableBorrow
                && destination_access == StructuralAccess::SharedBorrow))
}

pub fn descriptor_value_transfer_matches<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    source: StructuralTypeId,
    destination: StructuralTypeId,
    multiplicity: terminal_psi::StructuralMultiplicity,
) -> bool {
    let Some(source_access) = descriptor_value_access_in(types.clone(), source, multiplicity)
    else {
        return false;
    };
    descriptor_value_access_in(types.clone(), destination, multiplicity) == Some(source_access)
        && crate::borrowed_referent_presentation(types, source, destination)
            == Some(crate::BorrowedReferentPresentation::Unchanged)
}

/// Checks whether a successor argument matches its target parameter, allowing
/// canonical view descriptor transfers while keeping borrowed storage exact.
pub fn successor_argument_carrier_matches(
    types: &[StructuralTypeDeclaration],
    tail: Option<(
        crate::calls::NominalTailCalls<'_>,
        &terminal_psi::Terminator,
    )>,
    source: StructuralTypeId,
    argument: &terminal_psi::StructuralArgument,
    parameter: &terminal_psi::StructuralParameterDeclaration,
) -> bool {
    successor_argument_carrier_matches_in(types.iter(), types, tail, source, argument, parameter)
}

pub(crate) fn successor_argument_carrier_matches_indexed(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    tail: Option<(
        crate::calls::NominalTailCalls<'_>,
        &terminal_psi::Terminator,
    )>,
    source: StructuralTypeId,
    argument: &terminal_psi::StructuralArgument,
    parameter: &terminal_psi::StructuralParameterDeclaration,
) -> bool {
    successor_argument_carrier_matches_in(types, types.types(), tail, source, argument, parameter)
}

fn successor_argument_carrier_matches_in<'types>(
    declarations: impl crate::StructuralDeclarations<'types>,
    types: &'types [StructuralTypeDeclaration],
    tail: Option<(
        crate::calls::NominalTailCalls<'_>,
        &terminal_psi::Terminator,
    )>,
    source: StructuralTypeId,
    argument: &terminal_psi::StructuralArgument,
    parameter: &terminal_psi::StructuralParameterDeclaration,
) -> bool {
    crate::borrowed_projection_type(
        declarations.clone(),
        source,
        &argument.path,
        Some(parameter.structural_type),
    )
    .is_some_and(|actual| {
        actual == parameter.structural_type
            || tail
                .is_some_and(|(calls, at)| calls.argument_matches(at, actual, argument, parameter))
            || (argument.path.is_empty()
                && argument.access == StructuralAccess::Owned
                && parameter.access == StructuralAccess::Owned
                && descriptor_value_transfer_matches(
                    declarations.clone(),
                    actual,
                    parameter.structural_type,
                    parameter.multiplicity,
                ))
            || declarations
                .find_declaration(parameter.structural_type)
                .is_some_and(|row| row.shape.is_canonical_view_descriptor())
                && structural_actual_matches(
                    types,
                    (actual, argument.access),
                    (parameter.structural_type, parameter.access),
                )
    })
}

pub(crate) fn structural_actual_matches(
    types: &[StructuralTypeDeclaration],
    actual: (StructuralTypeId, StructuralAccess),
    formal: (StructuralTypeId, StructuralAccess),
) -> bool {
    structural_actual_matches_indexed(types, None, actual, formal)
}

pub(crate) fn structural_actual_matches_indexed(
    types: &[StructuralTypeDeclaration],
    type_index: Option<&crate::descriptor_lifetimes::StructuralTypeIndex<'_>>,
    actual: (StructuralTypeId, StructuralAccess),
    formal: (StructuralTypeId, StructuralAccess),
) -> bool {
    if actual == formal {
        return true;
    }
    if actual.1 != formal.1 || formal.1 == StructuralAccess::Owned {
        return false;
    }
    let (Some(actual_type), Some(formal_type)) = (match type_index {
        Some(index) => (index.find(actual.0), index.find(formal.0)),
        None => (
            terminal_psi::find_structural_type(types, actual.0),
            terminal_psi::find_structural_type(types, formal.0),
        ),
    }) else {
        return false;
    };
    // Allow borrow access to sit on either the descriptor or parameter without
    // altering declared facts or widening referent permissions.
    actual_type.declaration_identity == formal_type.declaration_identity
        && actual_type.quotient_carrier == formal_type.quotient_carrier
        && actual_type.owns_linear_claim == formal_type.owns_linear_claim
        && actual_type.no_code_affine_cleanup == formal_type.no_code_affine_cleanup
        && actual_type.descriptor_cleanup == formal_type.descriptor_cleanup
        && actual_type.nominal_cleanup == formal_type.nominal_cleanup
        && actual_type.scalar_restriction == formal_type.scalar_restriction
        && actual_type.requires == formal_type.requires
        && crate::descriptor_reborrow_shapes_match(
            &actual_type.shape,
            actual.1,
            Some(actual.1),
            &formal_type.shape,
            formal.1,
        )
}

pub fn descriptor_reborrow_matches<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    source: StructuralTypeId,
    source_access: StructuralAccess,
    source_occurrence_access: Option<StructuralAccess>,
    destination: StructuralTypeId,
    requested_access: StructuralAccess,
) -> bool {
    let Some(source) = crate::structural_declaration(types.clone(), source) else {
        return false;
    };
    let Some(destination) = crate::structural_declaration(types.clone(), destination) else {
        return false;
    };
    descriptor_reborrow_shapes_match(
        &source.shape,
        source_access,
        source_occurrence_access,
        &destination.shape,
        requested_access,
    )
}

pub fn descriptor_reborrow_shapes_match(
    source: &StructuralTypeShape,
    source_access: StructuralAccess,
    source_occurrence_access: Option<StructuralAccess>,
    destination: &StructuralTypeShape,
    requested_access: StructuralAccess,
) -> bool {
    if !descriptor_geometry_matches(source, destination) || !requested_access.admits(source_access)
    {
        return false;
    }
    let source_ceiling = descriptor_declared_access(source).flatten();
    let admits = |access| requested_access.admits_referent(access);
    // At least one source must authorize the loan. Each supplied ceiling
    // independently restricts it, including the destination's declaration.
    (source_occurrence_access.is_some() || source_ceiling.is_some())
        && !source_occurrence_access.is_some_and(|value| !admits(value))
        && !source_ceiling.is_some_and(|value| !admits(value))
        && !descriptor_declared_access(destination)
            .flatten()
            .is_some_and(|value| !admits(value))
}

/// Finds the shared descriptor backing a mutability upgrade, checking that
/// canonical input views carry shared permission from their parameter or producer.
pub fn mutability_upgrade_source<'a>(
    machine: &terminal_psi::TerminalMachine,
    types: &'a [StructuralTypeDeclaration],
    source: &terminal_psi::StructuralArgument,
    destination: &StructuralTypeShape,
) -> Option<&'a StructuralTypeDeclaration> {
    if source.access != StructuralAccess::SharedBorrow {
        return None;
    }
    let root = machine.structural_place_type(source.place)?;
    let input = runtime_structural_path_tip(types.iter(), root, &source.path)?;
    let permission = if input.shape.is_canonical_view_descriptor() {
        crate::structural_projection_authority(machine, types, source)
    } else {
        None
    };
    mutability_upgrade_shapes_match(&input.shape, permission, destination).then_some(input)
}

/// Checks that a mutability upgrade changes only access permission (shared to
/// mutable) while preserving descriptor geometry and explicit mutable ABI.
pub fn mutability_upgrade_shapes_match(
    source: &StructuralTypeShape,
    source_occurrence_access: Option<StructuralAccess>,
    destination: &StructuralTypeShape,
) -> bool {
    use StructuralAccess::{MutableBorrow, SharedBorrow};
    match (source, destination) {
        (
            StructuralTypeShape::Reference {
                referent: from,
                access: SharedBorrow,
            },
            StructuralTypeShape::Reference {
                referent: to,
                access: MutableBorrow,
            },
        ) => from == to,
        _ => {
            descriptor_geometry_matches(source, destination)
                && stored_reference_access(source).or(source_occurrence_access)
                    == Some(SharedBorrow)
                && stored_reference_access(destination) == Some(MutableBorrow)
        }
    }
}

pub fn stored_reference_access(shape: &StructuralTypeShape) -> Option<StructuralAccess> {
    match shape {
        StructuralTypeShape::Reference { access, .. } => Some(*access),
        _ => descriptor_declared_access(shape).flatten(),
    }
}

pub(crate) fn descriptor_declared_access(
    shape: &StructuralTypeShape,
) -> Option<Option<StructuralAccess>> {
    match shape {
        StructuralTypeShape::ElementView { access, .. }
        | StructuralTypeShape::ByteSequence(
            terminal_psi::ByteSequenceCarrier::BorrowedView { access }
            | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. },
        ) => Some(*access),
        _ => None,
    }
}

pub fn descriptor_geometry_matches(
    source: &StructuralTypeShape,
    destination: &StructuralTypeShape,
) -> bool {
    use terminal_psi::ByteSequenceCarrier;
    match (source, destination) {
        (
            StructuralTypeShape::ElementView {
                element: source, ..
            },
            StructuralTypeShape::ElementView {
                element: destination,
                ..
            },
        ) => source == destination,
        (
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. }),
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. }),
        ) => true,
        (
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
                capacity: source,
                ..
            }),
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
                capacity: destination,
                ..
            }),
        ) => source == destination,
        _ => false,
    }
}

pub fn is_copyable_carrier<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    structural_type: StructuralTypeId,
) -> bool {
    let declared_copyable = types
        .unique(structural_type)
        .is_some_and(|row| row.is_copyable() && !row.owns_linear_claim);
    declared_copyable || is_shared_reference_carrier(types, structural_type)
}

pub(crate) fn is_shared_reference_carrier<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    mut structural_type: StructuralTypeId,
) -> bool {
    let mut visited = Vec::new();
    loop {
        let Some(declaration) = types.unique(structural_type) else {
            return false;
        };
        if declaration.quotient_carrier.is_some() {
            return false;
        }
        match declaration.shape {
            StructuralTypeShape::Reference { access, .. } => {
                return access == StructuralAccess::SharedBorrow;
            }
            StructuralTypeShape::ElementView {
                access: Some(access),
                ..
            }
            | StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(access),
                }
                | terminal_psi::ByteSequenceCarrier::BoundedView {
                    access: Some(access),
                    ..
                },
            ) => {
                return access == StructuralAccess::SharedBorrow;
            }
            StructuralTypeShape::FixedArray { element, .. } => {
                if element == structural_type || visited.contains(&element) {
                    return false;
                }
                visited.push(structural_type);
                structural_type = element;
            }
            _ => return false,
        }
    }
}

pub fn reference_source_storage_path<'types, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &'path [terminal_psi::StructuralPathSegment],
) -> &'path [terminal_psi::StructuralPathSegment] {
    if let Some((terminal_psi::StructuralPathSegment::Referent, prefix)) = path.split_last()
        && (runtime_structural_path_tip(types.clone(), root, prefix).is_some_and(|tip| {
            !matches!(
                tip.shape,
                terminal_psi::StructuralTypeShape::Reference { .. }
            )
        }) || crate::runtime_structural_field(types, root, prefix)
            .is_some_and(|field| field.field_type.byte_sequence_carrier().is_some()))
    {
        prefix
    } else {
        path
    }
}

pub fn reference_source_projection_compatible<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
    reference: StructuralTypeId,
) -> bool {
    let path = reference_source_storage_path(types.clone(), root, path);
    if let Some(StructuralTypeShape::Reference {
        access: StructuralAccess::SharedBorrow,
        referent,
    }) = crate::structural_shape(types.clone(), reference)
        && let Some(target) = crate::structural_declaration(types.clone(), *referent)
        && matches!(target.shape, StructuralTypeShape::PrimitiveScalar(_))
    {
        let Some(source) = crate::borrowed_primitive_projection_declaration(
            types.clone(),
            root,
            path,
            Some(*referent),
        ) else {
            return false;
        };
        return (source == *referent || target.scalar_restriction.is_none())
            && reference_source_compatible(types, source, reference);
    }
    if let Some(field) = crate::runtime_structural_field(types.clone(), root, path)
        && let Some(carrier) = field.field_type.byte_sequence_carrier()
        && let Some(StructuralTypeShape::Reference { referent, .. }) =
            crate::structural_shape(types.clone(), reference)
        && crate::structural_declaration(types.clone(), *referent)
            .is_some_and(|row| row.shape == StructuralTypeShape::ByteSequence(carrier))
    {
        return true;
    }
    if let Some(source) = crate::runtime_structural_path_tip(types.clone(), root, path) {
        return reference_source_compatible(types, source.id, reference);
    }
    if let Some(source) = crate::primitive_projection_declaration(types.clone(), root, path) {
        return reference_source_compatible(types, source, reference);
    }
    let Some(field) = crate::runtime_structural_field(types.clone(), root, path) else {
        return false;
    };
    let Some(carrier) = field.field_type.byte_sequence_carrier() else {
        return false;
    };
    let Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) =
        crate::structural_shape(types.clone(), reference)
    else {
        return false;
    };
    crate::structural_declaration(types.clone(), *referent)
        .is_some_and(|row| row.shape == terminal_psi::StructuralTypeShape::ByteSequence(carrier))
}

pub fn reference_source_projection_accessible<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    multiplicity: terminal_psi::StructuralMultiplicity,
    mut authority: terminal_psi::StructuralAccess,
    path: &[terminal_psi::StructuralPathSegment],
    requested: terminal_psi::StructuralAccess,
) -> bool {
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralPathSegment, StructuralTypeShape,
    };
    if authority == StructuralAccess::Owned
        && multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted
        && crate::descriptors::descriptor_results::is_shared_descriptor(types.clone(), root)
    {
        authority = StructuralAccess::SharedBorrow;
    }
    if !requested.admits(authority) {
        return false;
    }
    let path = reference_source_storage_path(types.clone(), root, path);
    // Track where the current storage region begins so we can distinguish a
    // direct parameter view (at `region_start`, whose permission comes from
    // `authority`) from a nested view field (past `region_start`, which has no
    // outer parameter authority and defaults to shared-only when undeclared).
    let mut region_start = 0;
    for (position, segment) in path.iter().enumerate() {
        let prefix = &path[..position];
        match segment {
            StructuralPathSegment::Referent => {
                let Some(StructuralTypeShape::Reference { access, .. }) =
                    runtime_structural_path_tip(types.clone(), root, prefix)
                        .map(|declaration| &declaration.shape)
                else {
                    return false;
                };
                if !StructuralAccess::SharedBorrow.admits(authority)
                    || !requested.admits_referent(*access)
                {
                    return false;
                }
                authority = *access;
                region_start = position + 1;
            }
            StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. } => {
                let declaration = runtime_structural_path_tip(types.clone(), root, prefix);
                if let Some(StructuralTypeShape::ElementView { access, .. }) =
                    declaration.map(|row| &row.shape)
                {
                    match access {
                        Some(access) if !requested.admits_referent(*access) => return false,
                        None if position != region_start
                            && requested != StructuralAccess::SharedBorrow =>
                        {
                            return false;
                        }
                        Some(_) | None => {}
                    }
                }
                let carrier = crate::runtime_structural_field(types.clone(), root, prefix)
                    .and_then(|field| field.field_type.byte_sequence_carrier())
                    .or_else(|| {
                        declaration.and_then(|row| match row.shape {
                            StructuralTypeShape::ByteSequence(carrier) => Some(carrier),
                            _ => None,
                        })
                    });
                match carrier {
                    Some(
                        ByteSequenceCarrier::BorrowedView {
                            access: Some(access),
                        }
                        | ByteSequenceCarrier::BoundedView {
                            access: Some(access),
                            ..
                        },
                    ) if !requested.admits_referent(access) => return false,
                    Some(
                        ByteSequenceCarrier::BorrowedView { access: None }
                        | ByteSequenceCarrier::BoundedView { access: None, .. },
                    ) if position != region_start
                        && requested != StructuralAccess::SharedBorrow =>
                    {
                        return false;
                    }
                    Some(
                        ByteSequenceCarrier::BorrowedView { .. }
                        | ByteSequenceCarrier::BoundedView { .. }
                        | ByteSequenceCarrier::BoundedOwned { .. },
                    )
                    | None => {}
                }
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::Case(_)
            | StructuralPathSegment::Field(_)
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. } => {}
        }
    }
    true
}

pub fn descriptor_source_projection_accessible<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    multiplicity: terminal_psi::StructuralMultiplicity,
    authority: terminal_psi::StructuralAccess,
    path: &[terminal_psi::StructuralPathSegment],
    requested: terminal_psi::StructuralAccess,
) -> bool {
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralPathSegment, StructuralTypeShape,
    };
    if !reference_source_projection_accessible(
        types.clone(),
        root,
        multiplicity,
        authority,
        path,
        requested,
    ) {
        return false;
    }
    let path = reference_source_storage_path(types.clone(), root, path);
    let region_start = path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)
        .map_or(0, |position| position + 1);
    if let Some(StructuralTypeShape::ElementView { access, .. }) =
        runtime_structural_path_tip(types.clone(), root, path).map(|row| &row.shape)
    {
        match access {
            Some(access) if !requested.admits_referent(*access) => return false,
            None if path.len() != region_start && requested != StructuralAccess::SharedBorrow => {
                return false;
            }
            Some(_) | None => {}
        }
    }
    let carrier = crate::runtime_structural_field(types.clone(), root, path)
        .and_then(|field| field.field_type.byte_sequence_carrier())
        .or_else(|| {
            runtime_structural_path_tip(types.clone(), root, path).and_then(|row| match row.shape {
                StructuralTypeShape::ByteSequence(carrier) => Some(carrier),
                _ => None,
            })
        });
    if let Some(
        ByteSequenceCarrier::BorrowedView { access }
        | ByteSequenceCarrier::BoundedView { access, .. },
    ) = carrier
    {
        match access {
            Some(access) if !requested.admits_referent(access) => return false,
            None if path.len() != region_start && requested != StructuralAccess::SharedBorrow => {
                return false;
            }
            Some(_) | None => {}
        }
    }
    true
}

pub fn reference_byte_field_compatible<'types, 'domains>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domains terminal_psi::StructuralDomainDeclaration> + Clone,
    root: StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
    reference: StructuralTypeId,
    memberships: &[terminal_psi::StructuralPathQualification],
) -> bool {
    let Some(terminal_psi::StructuralTypeShape::Reference { referent, access }) =
        crate::structural_shape(types.clone(), reference)
    else {
        return false;
    };
    let Some(terminal_psi::StructuralTypeShape::ByteSequence(
        terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity },
    )) = crate::structural_shape(types.clone(), *referent)
    else {
        return false;
    };
    let Some(field) = crate::runtime_structural_field(types, root, path) else {
        return false;
    };
    if field.field_type.byte_sequence_carrier()
        != Some(terminal_psi::ByteSequenceCarrier::BoundedOwned {
            capacity: *capacity,
        })
        || memberships
            .iter()
            .any(|row| row.path.as_ref() != [terminal_psi::StructuralPathSegment::Referent])
    {
        return false;
    }
    let qualifications = memberships.iter().map(|row| row.domain).collect::<Vec<_>>();
    let Some(required) =
        crate::byte_qualification_predicates_in(domains, *referent, &qualifications)
    else {
        return false;
    };
    let predicates = field.field_type.byte_predicates();
    predicates.implies(required)
        && (*access == terminal_psi::StructuralAccess::SharedBorrow || required.implies(predicates))
}
pub fn reference_storage_export_byte_width(
    logical: ScalarType,
    access: StructuralAccess,
) -> Option<u8> {
    let width = reference_storage_byte_width(logical)?;
    if access == StructuralAccess::MutableBorrow {
        return Some(width);
    }
    // A shared scalar reference may arrive backed by any compatible stored
    // scalar codec. Only export a fixed byte width when every compatible
    // stored scalar has the exact same byte footprint as `logical`.
    let same_width = |stored| {
        !reference_storage_view_is_compatible(stored, logical)
            || reference_storage_byte_width(stored) == Some(width)
    };
    for stored in [
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64),
    ] {
        if !same_width(stored) {
            return None;
        }
    }
    for bits in (8..=128).step_by(8) {
        for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
            let integer = semantic_vocabulary::IntegerType::new(sign, bits).ok()?;
            if !same_width(ScalarType::Integer(integer)) {
                return None;
            }
        }
    }
    Some(width)
}

pub fn reference_storage_source_compatible<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    source: StructuralTypeId,
    reference: StructuralTypeId,
    stored: Option<ScalarType>,
) -> bool {
    crate::ReferenceStorageGeometry::new(types, |application| {
        Err(crate::StorageGeometryError::UnresolvedExtent(application))
    })
    .source_compatible(source, reference, stored)
}

pub(crate) fn plain_storage<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
) -> bool {
    storage_scalars_satisfy(types, root, active, &|scalar| {
        reference_storage_byte_width(scalar).is_some()
    })
}

pub(super) fn is_byte_scalar(scalar: ScalarType) -> bool {
    matches!(scalar, ScalarType::Integer(integer) if !integer.is_address()
        && integer.bits() == Some(8) && integer.sign() == IntegerSign::Unsigned)
}

pub(super) fn storage_scalars_satisfy<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
    accepts: &impl Fn(ScalarType) -> bool,
) -> bool {
    if active.len() >= 128 || active.contains(&root) {
        return false;
    }
    let Some(declaration) = crate::structural_declaration(types.clone(), root) else {
        return false;
    };
    active.push(root);
    let valid = match &declaration.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => accepts(*scalar),
        StructuralTypeShape::FixedArray { element, .. } => {
            storage_scalars_satisfy(types.clone(), *element, active, accepts)
        }
        StructuralTypeShape::Sum { .. } => terminal_psi::sum_zero_sentinel_total_integer_by(
            |id| types.find_declaration(id),
            declaration,
        )
        .is_some_and(|integer| accepts(ScalarType::Integer(integer))),
        StructuralTypeShape::Record { fields, storage }
            if !matches!(
                storage,
                terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_)
            ) =>
        {
            fields
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .all(|field| match field.field_type {
                    terminal_psi::StructuralFieldType::Structural(child) => {
                        storage_scalars_satisfy(types.clone(), child, active, accepts)
                    }
                    terminal_psi::StructuralFieldType::Atomic(_)
                    | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_) => false,
                    _ => field.field_type.scalar_type().is_some_and(accepts),
                })
        }
        _ => false,
    };
    active.pop();
    valid
}
use terminal_psi::{StructuralAccess, StructuralTypeDeclaration, StructuralTypeShape};

/// Returns true if a reference with `access` may view `stored` scalar storage
/// as `presented` (wiki/spec/layouts/recasts.md#shared-and-mutable-views).
///
/// Shared views require every stored bit pattern to be valid in `presented`;
/// write-only views require the reverse; mutable views require both. Owned
/// values are never recast in place. Checks representation validity only.
pub fn scalar_reference_view_admits(
    access: StructuralAccess,
    stored: ScalarType,
    presented: ScalarType,
) -> bool {
    let reads = || scalar_reference_view_is_total(stored, presented);
    let writes = || scalar_reference_view_is_total(presented, stored);
    match access {
        StructuralAccess::Owned => stored == presented,
        StructuralAccess::SharedBorrow => reads(),
        StructuralAccess::WriteOnlyBorrow => writes(),
        StructuralAccess::MutableBorrow => reads() && writes(),
    }
}

/// Resolves the field type exposed to a borrow with `access` expecting
/// `expected`. Shared by native lowering and the Psi interpreter so scalar
/// field recasts use one rule.
pub fn borrowed_field_presentation(
    field: &terminal_psi::StructuralFieldType,
    access: StructuralAccess,
    expected: Option<&StructuralTypeDeclaration>,
) -> Option<terminal_psi::StructuralFieldType> {
    let presentation = field.borrowed_presentation_type(access, expected)?;
    if let Some(expected) = expected
        && presentation != terminal_psi::StructuralFieldType::Structural(expected.id)
        && expected.scalar_restriction.is_none()
        && !expected.owns_linear_claim
        && expected.requires.is_empty()
        && let StructuralTypeShape::PrimitiveScalar(presented) = expected.shape
        && let Some(StructuralTypeShape::PrimitiveScalar(stored)) =
            presentation.canonical_leaf_shape()
        && scalar_reference_view_admits(access, stored, presented)
    {
        return Some(terminal_psi::StructuralFieldType::Structural(expected.id));
    }
    Some(presentation)
}

pub fn shared_byte_descriptor_storage_matches(
    source: terminal_psi::ByteSequenceCarrier,
    referent: terminal_psi::ByteSequenceCarrier,
) -> bool {
    use terminal_psi::ByteSequenceCarrier::BorrowedView;
    source == (BorrowedView { access: None })
        && referent
            == (BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            })
}

fn shared_byte_descriptor_reference_shapes(
    source: &StructuralTypeShape,
    referent: &StructuralTypeShape,
    access: StructuralAccess,
) -> bool {
    access == StructuralAccess::SharedBorrow
        && matches!((source, referent),
            (StructuralTypeShape::ByteSequence(source), StructuralTypeShape::ByteSequence(referent))
                if shared_byte_descriptor_storage_matches(*source, *referent))
}

/// Checks a shared borrow of an incoming mutable view's descriptor slot,
/// verifying the backing parameter carries mutable access.
pub fn shared_direct_byte_descriptor_source(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    source: &terminal_psi::StructuralArgument,
    reference: StructuralTypeId,
) -> Option<bool> {
    let StructuralTypeShape::Reference { access, referent } =
        module.structural_type(reference)?.shape
    else {
        return None;
    };
    let target = module.structural_type(referent)?;
    let direct_byte_view =
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: None,
        });
    if !shared_byte_descriptor_reference_shapes(&direct_byte_view, &target.shape, access) {
        return None;
    }
    let root = machine.structural_place_type(source.place)?;
    let types = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let path = reference_source_storage_path(&types, root, &source.path);
    let actual = crate::runtime_structural_path_tip(&types, root, path)?;
    if actual.shape != direct_byte_view {
        return None;
    }
    Some(
        source.access == access
            && source.path.is_empty()
            && crate::arrival_parameter(machine, source.place).is_some_and(|parameter| {
                parameter.structural_type == root
                    && parameter.access == StructuralAccess::MutableBorrow
            }),
    )
}

pub fn reference_source_compatible<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    source: StructuralTypeId,
    reference: StructuralTypeId,
) -> bool {
    let Some(StructuralTypeShape::Reference { referent, access }) =
        crate::structural_shape(types.clone(), reference)
    else {
        return false;
    };
    reference_referent_compatible(types, source, *referent, *access)
}

/// Checks whether `source` can be referenced as `referent` under `access`.
pub fn reference_referent_compatible<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    source: StructuralTypeId,
    referent: StructuralTypeId,
    access: StructuralAccess,
) -> bool {
    let Some(source_declaration) = crate::structural_declaration(types.clone(), source) else {
        return false;
    };
    if source == referent {
        return true;
    }
    let Some(referent_declaration) = crate::structural_declaration(types, referent) else {
        return false;
    };
    if shared_byte_descriptor_reference_shapes(
        &source_declaration.shape,
        &referent_declaration.shape,
        access,
    ) {
        return true;
    }
    if matches!(
        source_declaration.shape,
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedOwned { .. })
    ) && referent_declaration.shape == source_declaration.shape
    {
        return true;
    }
    let (
        StructuralTypeShape::PrimitiveScalar(source_scalar),
        StructuralTypeShape::PrimitiveScalar(target_scalar),
    ) = (&source_declaration.shape, &referent_declaration.shape)
    else {
        return false;
    };
    let source_restricted = source_declaration.scalar_restriction.is_some()
        || source_declaration.owns_linear_claim
        || !source_declaration.requires.is_empty();
    let target_restricted = referent_declaration.scalar_restriction.is_some()
        || referent_declaration.owns_linear_claim
        || !referent_declaration.requires.is_empty();
    let invariants_admit = match access {
        StructuralAccess::Owned => false,
        StructuralAccess::SharedBorrow => !target_restricted,
        StructuralAccess::WriteOnlyBorrow => {
            !source_restricted && !referent_declaration.owns_linear_claim
        }
        StructuralAccess::MutableBorrow => !source_restricted && !target_restricted,
    };
    invariants_admit && scalar_reference_view_admits(access, *source_scalar, *target_scalar)
}
#[cfg(test)]
mod scalar_view_admission_tests;
