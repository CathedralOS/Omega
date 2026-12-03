#[cfg(test)]
mod tests;

use crate::exactly_one::exactly_one;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Static, IntegerSign, IntegerType, Proposition,
    ScalarReadProjection, ScalarTerm, ScalarType, StructuralTypeId,
};
use terminal_psi::{
    ByteSequenceCarrier, Operation, OperationKind, ScalarApplications, StructuralAccess,
    StructuralFieldDeclaration, StructuralFieldType, StructuralTypeDeclaration,
    StructuralTypeShape,
};

/// A read returns the immutable value of its exact catalog application.
/// This supplies no numeric measurement: layout and evaluation still owe
/// their own admission. The declaration fixes the result's carrier.
pub fn scalar_application_read_equation(
    applications: &ScalarApplications,
    operation: &Operation,
) -> Result<Option<Proposition>, &'static str> {
    let OperationKind::ReadScalarApplication { application } = operation.kind else {
        return Ok(None);
    };
    let carrier = applications
        .declaration(application)
        .and_then(|declaration| declaration.scalar_type())
        .ok_or("scalar application read has no catalog declaration")?;
    let result = operation
        .result
        .scalar_ref()
        .filter(|result| result.scalar_type == carrier)
        .ok_or("scalar application read result differs from its declared carrier")?;
    Ok(Some(Proposition::Equal(
        ScalarTerm::value(result.id, carrier),
        ScalarTerm::Application {
            application,
            scalar_type: carrier,
        },
    )))
}

/// Every valid data carrier has a positive power-of-two alignment on every
/// target (`align_of::<T>() >= 1`). This supplies no target-specific layout
/// number; concrete sizes and stronger alignments stay deferred to target
/// installation.
pub fn layout_observation_bound(
    applications: &ScalarApplications,
    subject: &ScalarTerm,
) -> Option<Proposition> {
    let ScalarTerm::Application {
        application,
        scalar_type,
    } = subject
    else {
        return None;
    };
    let Some(terminal_psi::ScalarApplication::LayoutObservation {
        measurement: terminal_psi::LayoutMeasurement::Alignment,
        scalar_type: declared,
        ..
    }) = applications.declaration(*application)
    else {
        return None;
    };
    if *declared != *scalar_type {
        return None;
    }
    let integer = scalar_type.as_integer()?;
    Some(Proposition::LessOrEqual(
        ScalarTerm::Integer {
            scalar_type: integer,
            value: semantic_vocabulary::IntegerValue::Unsigned(1),
        },
        subject.clone(),
    ))
}

/// The source path identifies the array whose declared element count a read returns.
/// A nested selector is still part of the operation and carries its own bounds proof.
pub fn fixed_array_length<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    machine: &terminal_psi::TerminalMachine,
    operation: &Operation,
) -> Result<terminal_psi::ArrayExtent, &'static str> {
    let OperationKind::FixedArrayLength { source } = &operation.kind else {
        return Err("fixed-array length requires a fixed-array observation");
    };
    let count = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
    if operation
        .result
        .scalar_ref()
        .map(|result| result.scalar_type)
        != Some(ScalarType::Integer(count))
        || source.access != StructuralAccess::SharedBorrow
    {
        return Err("fixed-array length requires readable storage and a u64 result");
    }
    let root = machine
        .structural_place_type(source.place)
        .ok_or("fixed-array length has no declared root")?;
    let selected = crate::runtime_structural_path_tip(types, root, &source.path)
        .ok_or("fixed-array length has no declared projection")?;
    match selected.shape {
        StructuralTypeShape::FixedArray { length, .. } => Ok(length),
        _ => Err("fixed-array length selected another storage shape"),
    }
}

/// Every observation returns a positive guarantee bounded above by the
/// location's declared alignment cap when that cap is target independent.
/// A fresh inline allocation (including a whole-collection view or direct
/// reference to one) additionally proves the alignment shared by its base,
/// offset and selected carrier. An arbitrary borrowed referent or
/// representation view has no lower bound above one.
pub fn storage_alignment_fact(
    types: &[StructuralTypeDeclaration],
    machine: &terminal_psi::TerminalMachine,
    operation: &Operation,
) -> Result<Option<Proposition>, &'static str> {
    let OperationKind::StorageAlignment { source } = &operation.kind else {
        return Ok(None);
    };
    let result = operation
        .result
        .scalar_ref()
        .filter(|result| {
            terminal_psi::StorageLocationQuery::Alignment.admits_result(result.scalar_type)
        })
        .ok_or("storage alignment must return u64")?;
    let subject = ScalarTerm::value(result.id, result.scalar_type);
    let (minimum, maximum) = storage_alignment_bounds(types, machine, source.place, &source.path);
    Ok(storage_alignment_proposition(subject, minimum, maximum))
}

/// Target-independent `(minimum, maximum)` bounds for a `StorageAlignment`
/// observation. `minimum` is at least `1`; `maximum` is `Some(cap)` when the
/// declared region's alignment cap does not depend on target carrier sizes.
pub fn storage_alignment_bounds(
    types: &[StructuralTypeDeclaration],
    machine: &terminal_psi::TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> (u64, Option<u64>) {
    if let Some(bounds) = fresh_inline_alignment(types, machine, place, path) {
        return (*bounds.start(), Some(*bounds.end()));
    }
    (1, storage_alignment_cap(types, machine, place, path))
}

fn storage_alignment_cap(
    types: &[StructuralTypeDeclaration],
    machine: &terminal_psi::TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<u64> {
    let root = machine.structural_place_type(place)?;
    let mut geometry = crate::ReferenceStorageGeometry::new(types.iter(), |id| {
        Err(crate::StorageGeometryError::UnresolvedExtent(id))
    });
    geometry.location_alignment_limit(root, path)
}

fn storage_alignment_proposition(
    subject: ScalarTerm,
    minimum: u64,
    maximum: Option<u64>,
) -> Option<Proposition> {
    let ty = subject.scalar_type();
    if !terminal_psi::StorageLocationQuery::Alignment.admits_result(ty) {
        return None;
    }
    let integer = ty.as_integer()?;
    let lower = Proposition::LessOrEqual(
        ScalarTerm::Integer {
            scalar_type: integer,
            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(minimum)),
        },
        subject.clone(),
    );
    let Some(cap) = maximum.filter(|cap| *cap >= minimum) else {
        return Some(lower);
    };
    let upper = Proposition::LessOrEqual(
        subject,
        ScalarTerm::Integer {
            scalar_type: integer,
            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(cap)),
        },
    );
    Some(Proposition::Conjunction(vec![lower, upper]))
}

/// The lower bound of a location alignment, intrinsic to every admitted
/// observation. A fresh allocation can establish a stronger lower bound.
fn storage_alignment_lower_bound(subject: ScalarTerm, minimum: Option<u64>) -> Option<Proposition> {
    storage_alignment_proposition(subject, minimum.unwrap_or(1), None)
}

/// The fact about the value of a formed structural observation, including
/// when contract formation has given the observation a local scalar name.
pub fn structural_observation_bound(
    path: &[ScalarReadProjection],
    subject: &ScalarTerm,
) -> Option<Proposition> {
    match path.last()? {
        ScalarReadProjection::Alignment => storage_alignment_lower_bound(subject.clone(), None),
        _ => None,
    }
}

/// Target-independent upper bound (`subject <= cap`) for a formed contract
/// alignment observation (`align_of(view)`), matching the runtime cap both
/// engines enforce.
pub fn structural_observation_upper_bound(
    types: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
    subject: &ScalarTerm,
) -> Option<Proposition> {
    let (ScalarReadProjection::Alignment, prefix) = path.split_last()? else {
        return None;
    };
    let ty = subject.scalar_type();
    if !terminal_psi::StorageLocationQuery::Alignment.admits_result(ty) {
        return None;
    }
    let integer = ty.as_integer()?;
    let mut current = root;
    let mut static_steps = Vec::with_capacity(prefix.len());
    for step in prefix {
        match step {
            ScalarReadProjection::Static(segment) => static_steps.push(*segment),
            ScalarReadProjection::Referent => static_steps.push(Static::Referent),
            ScalarReadProjection::Index(_) => {
                let canonical =
                    crate::canonical_structural_storage_path(types.iter(), current, &static_steps)?;
                let parent = crate::runtime_structural_path_tip(types.iter(), current, &canonical)?;
                match &parent.shape {
                    StructuralTypeShape::ElementView { element, .. }
                    | StructuralTypeShape::FixedArray { element, .. } => {
                        current = *element;
                        static_steps.clear();
                    }
                    shape if shape.is_borrowed_byte_carrier() => {
                        return Some(Proposition::LessOrEqual(
                            subject.clone(),
                            ScalarTerm::Integer {
                                scalar_type: integer,
                                value: semantic_vocabulary::IntegerValue::Unsigned(1),
                            },
                        ));
                    }
                    _ => return None,
                }
            }
            ScalarReadProjection::Extent | ScalarReadProjection::Alignment => return None,
        }
    }
    let canonical = crate::canonical_structural_storage_path(types.iter(), current, &static_steps)?;
    let mut geometry = crate::ReferenceStorageGeometry::new(types.iter(), |id| {
        Err(crate::StorageGeometryError::UnresolvedExtent(id))
    });
    let cap = geometry.location_alignment_limit(current, &canonical)?;
    Some(Proposition::LessOrEqual(
        subject.clone(),
        ScalarTerm::Integer {
            scalar_type: integer,
            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(cap)),
        },
    ))
}

/// An exact live alignment is known when the fresh allocation's guaranteed
/// base and offset meet the same cap used by the selected location view.
pub fn known_storage_alignment(
    types: &[StructuralTypeDeclaration],
    machine: &terminal_psi::TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<u64> {
    let bounds = fresh_inline_alignment(types, machine, place, path)?;
    (bounds.start() == bounds.end()).then_some(*bounds.end())
}

fn descriptor_place_is_immutable(
    machine: &terminal_psi::TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    producer: semantic_vocabulary::OperationId,
) -> bool {
    use access_vocabulary::AccessOperation;
    for operation in machine.operations() {
        if operation.id == producer {
            continue;
        }
        if operation
            .result
            .structural()
            .is_some_and(|result| result.place == place)
        {
            return false;
        }
        for (used, access) in operation.kind.storage_uses() {
            let touches_place = match used {
                terminal_psi::StructuralStorageUse::Place(used_place) => used_place == place,
                terminal_psi::StructuralStorageUse::Projection(projection) => {
                    projection.root == place
                }
                terminal_psi::StructuralStorageUse::Canonical { root, .. }
                | terminal_psi::StructuralStorageUse::ObservedField { root, .. } => root == place,
                terminal_psi::StructuralStorageUse::Element { .. }
                | terminal_psi::StructuralStorageUse::Type(_) => false,
            };
            if touches_place
                && matches!(
                    access,
                    Some(
                        AccessOperation::Write
                            | AccessOperation::CompoundMutation
                            | AccessOperation::Take
                            | AccessOperation::Swap
                    )
                )
            {
                return false;
            }
        }
    }
    true
}

fn constant_u64_value(
    machine: &terminal_psi::TerminalMachine,
    value: semantic_vocabulary::ValueId,
) -> Option<u64> {
    let mut found = None;
    for operation in machine.operations() {
        if operation
            .result
            .scalar_ref()
            .is_some_and(|result| result.id == value)
        {
            if found.is_some() {
                return None;
            }
            let OperationKind::IntegerConstant { value: literal } = operation.kind else {
                return None;
            };
            found = match literal {
                semantic_vocabulary::IntegerValue::Unsigned(n) => u64::try_from(n).ok(),
                semantic_vocabulary::IntegerValue::Signed(n) => u64::try_from(n).ok(),
            };
        }
    }
    found
}

fn fresh_inline_alignment(
    types: &[StructuralTypeDeclaration],
    machine: &terminal_psi::TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<std::ops::RangeInclusive<u64>> {
    let original_root = machine.structural_place_type(place)?;
    let mut current_place = place;
    let mut current_path: Vec<terminal_psi::StructuralPathSegment> = path
        .iter()
        .map(|segment| match segment {
            terminal_psi::StructuralPathSegment::RuntimeIndex { index, .. } => {
                constant_u64_value(machine, *index)
                    .map(terminal_psi::StructuralPathSegment::FixedIndex)
                    .unwrap_or_else(|| segment.clone())
            }
            _ => segment.clone(),
        })
        .collect();
    for _ in 0..16 {
        let (producer, root) = machine.producing_operation(current_place)?;
        match &producer.kind {
            OperationKind::MoveStructuralValue { source }
                if source.path.is_empty()
                    && descriptor_place_is_immutable(machine, current_place, producer.id) =>
            {
                current_place = source.place;
                continue;
            }
            OperationKind::EstablishElementView {
                source,
                region: terminal_psi::ElementViewRegion::WholeCollection,
                ..
            }
            | OperationKind::EstablishMutableElementView {
                source,
                region: terminal_psi::ElementViewRegion::WholeCollection,
                ..
            } if !current_path.is_empty()
                && matches!(
                    current_path[0],
                    terminal_psi::StructuralPathSegment::FixedIndex(_)
                )
                && descriptor_place_is_immutable(machine, current_place, producer.id) =>
            {
                let mut next_path = source.path.clone();
                next_path.extend(current_path);
                current_place = source.place;
                current_path = next_path;
                continue;
            }
            OperationKind::EstablishReference {
                source,
                storage: None,
            } if matches!(
                current_path.first(),
                Some(terminal_psi::StructuralPathSegment::Referent)
            ) && descriptor_place_is_immutable(machine, current_place, producer.id) =>
            {
                let mut next_path = source.path.clone();
                next_path.extend_from_slice(&current_path[1..]);
                current_place = source.place;
                current_path = next_path;
                continue;
            }
            OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::EstablishStructuralLocal {}
            | OperationKind::EstablishZeroedStructural {}
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. } => {
                if !crate::projection_stays_in_inline_storage(types.iter(), root, &current_path) {
                    return None;
                }
                let mut geometry = crate::ReferenceStorageGeometry::new(types.iter(), |id| {
                    Err(crate::StorageGeometryError::UnresolvedExtent(id))
                });
                // A cap is not a floor. Only a real contiguous region inside this
                // fresh, aligned allocation establishes the base-and-offset guarantee.
                let (_, base_alignment) = geometry.layout(root).ok()?;
                let guarantee = geometry
                    .region(root, &current_path)?
                    .alignment_at(base_alignment)?;
                let cap = geometry.location_alignment_limit(original_root, path)?;
                return Some(guarantee.min(cap)..=cap);
            }
            _ => return None,
        }
    }
    None
}

#[derive(Clone, Copy)]
enum Target {
    Declaration(StructuralTypeId),
    Bytes(ByteSequenceCarrier),
    Scalar(ScalarType),
}

pub fn structural_read_scalar_type<'a>(
    types: impl Iterator<Item = &'a StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
) -> Option<ScalarType> {
    structural_read_type_with_extents(types, root, path, |_, _| ())
}

/// Report the declared extent at each indexed projection. A view's current
/// length is a storage observation; its capacity cannot establish a bound.
pub fn structural_read_type_with_extents<'a>(
    types: impl Iterator<Item = &'a StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
    indexed: impl FnMut(usize, Option<terminal_psi::ArrayExtent>),
) -> Option<ScalarType> {
    structural_read_type_with_crossings(types, root, path, indexed, |_, _| ())
}

/// As `structural_read_type_with_extents`, also reporting the position and
/// access of the stored reference at each `Referent` crossing, so a reader can tell a
/// referent no one may write from one behind an exclusive reference.
pub fn structural_read_type_with_crossings<'a>(
    types: impl Iterator<Item = &'a StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
    indexed: impl FnMut(usize, Option<terminal_psi::ArrayExtent>),
    crossed: impl FnMut(usize, StructuralAccess),
) -> Option<ScalarType> {
    scalar_read_endpoint(types, root, path, indexed, crossed).map(|(scalar, _)| scalar)
}

/// The exact declared scalar storage reached by a borrowed path. A computed
/// scalar observation such as the extent of a view does not select storage.
pub fn indexed_borrowed_scalar_declaration<'a>(
    types: impl Iterator<Item = &'a StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
) -> Option<StructuralTypeId> {
    scalar_read_endpoint(types, root, path, |_, _| (), |_, _| ())?.1
}

fn scalar_read_endpoint<'a>(
    types: impl Iterator<Item = &'a StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
    mut indexed: impl FnMut(usize, Option<terminal_psi::ArrayExtent>),
    mut crossed: impl FnMut(usize, StructuralAccess),
) -> Option<(ScalarType, Option<StructuralTypeId>)> {
    let declaration = |identity| {
        let mut matches = types.clone().filter(|candidate| candidate.id == identity);
        let found = matches.next()?;
        matches.next().is_none().then_some(found)
    };
    let mut target = Target::Declaration(root);
    let mut case_fields: Option<&[StructuralFieldDeclaration]> = None;
    for (position, projection) in path.iter().enumerate() {
        match projection {
            ScalarReadProjection::Static(Static::Referent) => return None,
            ScalarReadProjection::Alignment => {
                if position + 1 != path.len() || case_fields.is_some() {
                    return None;
                }
                if let Target::Declaration(root) = target {
                    declaration(root)?;
                }
                return Some((
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).ok()?),
                    None,
                ));
            }
            ScalarReadProjection::Extent => {
                if position + 1 != path.len() {
                    return None;
                }
                if case_fields.is_some() {
                    return None;
                }
                let carrier = match target {
                    Target::Declaration(root) => match declaration(root)?.shape {
                        StructuralTypeShape::ElementView { access, .. } => {
                            if access == Some(StructuralAccess::WriteOnlyBorrow) {
                                return None;
                            }
                            None
                        }
                        StructuralTypeShape::ByteSequence(carrier) => Some(carrier),
                        _ => return None,
                    },
                    Target::Bytes(carrier) => Some(carrier),
                    Target::Scalar(_) => return None,
                };
                if matches!(
                    carrier,
                    Some(
                        ByteSequenceCarrier::BorrowedView {
                            access: Some(StructuralAccess::WriteOnlyBorrow)
                        } | ByteSequenceCarrier::BoundedView {
                            access: Some(StructuralAccess::WriteOnlyBorrow),
                            ..
                        }
                    )
                ) {
                    return None;
                }
                target = Target::Scalar(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).ok()?,
                ));
            }
            ScalarReadProjection::Referent => {
                if case_fields.is_some() {
                    return None;
                }
                let Target::Declaration(root) = target else {
                    return None;
                };
                let StructuralTypeShape::Reference { referent, access } = declaration(root)?.shape
                else {
                    return None;
                };
                if !matches!(access, terminal_psi::reading_borrow_pair_pattern!()) {
                    return None;
                }
                crossed(position, access);
                target = Target::Declaration(referent);
            }
            ScalarReadProjection::Static(Static::Case(identity)) => {
                if case_fields.is_some() {
                    return None;
                }
                let Target::Declaration(root) = target else {
                    return None;
                };
                let (terminal_psi::sum_or_mixed_shape_pattern!(cases)) = &declaration(root)?.shape
                else {
                    return None;
                };
                case_fields = Some(&exactly_one(cases.iter(), |case| case.id == *identity)?.fields);
            }
            ScalarReadProjection::Static(Static::Field(identity)) => {
                let Target::Declaration(root) = target else {
                    return None;
                };
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &declaration(root)?.shape {
                        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields,
                        _ => return None,
                    },
                };
                let field = exactly_one(fields.iter(), |field| field.id == *identity)?;
                if field.relevance.is_erased() {
                    let StructuralFieldType::Erased {
                        scalar: Some(scalar),
                        ..
                    } = &field.field_type
                    else {
                        return None;
                    };
                    if position + 1 != path.len() {
                        return None;
                    }
                    target = Target::Scalar(*scalar);
                    continue;
                }
                target = match &field.field_type {
                    StructuralFieldType::Structural(child) => Target::Declaration(*child),
                    StructuralFieldType::ByteSequence(carrier)
                    | StructuralFieldType::PredicateByteSequence { carrier, .. } => {
                        Target::Bytes(*carrier)
                    }
                    StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
                    | StructuralFieldType::Erased { .. } => {
                        return None;
                    }
                    other => Target::Scalar(other.scalar_type()?),
                };
            }
            ScalarReadProjection::Static(Static::FixedIndex(_))
            | ScalarReadProjection::Index(_) => {
                if case_fields.is_some() {
                    return None;
                }
                let fixed = match projection {
                    ScalarReadProjection::Static(Static::FixedIndex(index)) => Some(*index),
                    ScalarReadProjection::Index(index) => {
                        index.validate().ok()?;
                        if index.scalar_type().as_integer()?.is_address() {
                            return None;
                        }
                        // Bounds on a scalar-term selector are a contract
                        // formation proof obligation (`0 <= index < length`),
                        // not a structural type rejection.
                        None
                    }
                    _ => unreachable!(),
                };
                if let Target::Declaration(root) = target {
                    target = match &declaration(root)?.shape {
                        StructuralTypeShape::FixedArray { element, length } => {
                            indexed(position, Some(*length));
                            if let terminal_psi::ArrayExtent::Literal(length) = length
                                && fixed.is_some_and(|index| index >= *length)
                            {
                                return None;
                            }
                            Target::Declaration(*element)
                        }
                        StructuralTypeShape::ElementView {
                            access: Some(StructuralAccess::WriteOnlyBorrow),
                            ..
                        } => return None,
                        StructuralTypeShape::ElementView { element, .. } => {
                            indexed(position, None);
                            Target::Declaration(*element)
                        }
                        StructuralTypeShape::ByteSequence(carrier) => Target::Bytes(*carrier),
                        _ => return None,
                    };
                    if !matches!(target, Target::Bytes(_)) {
                        continue;
                    }
                }
                let Target::Bytes(carrier) = target else {
                    return None;
                };
                indexed(position, None);
                match carrier {
                    ByteSequenceCarrier::BorrowedView {
                        access: Some(StructuralAccess::WriteOnlyBorrow),
                    }
                    | ByteSequenceCarrier::BoundedView {
                        access: Some(StructuralAccess::WriteOnlyBorrow),
                        ..
                    } => return None,
                    ByteSequenceCarrier::BoundedView { capacity, .. }
                    | ByteSequenceCarrier::BoundedOwned { capacity }
                        if fixed.is_some_and(|index| index >= capacity) =>
                    {
                        return None;
                    }
                    _ => {}
                }
                target = Target::Scalar(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).ok()?,
                ));
            }
        }
    }
    if case_fields.is_some() {
        return None;
    }
    match target {
        Target::Scalar(scalar) => Some((scalar, None)),
        Target::Declaration(root) => match declaration(root)?.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => Some((scalar, Some(root))),
            _ => None,
        },
        Target::Bytes(_) => None,
    }
}
