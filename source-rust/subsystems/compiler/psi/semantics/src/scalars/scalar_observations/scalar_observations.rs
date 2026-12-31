// Target-independent scalar observations over storage and catalog metadata:
// `ReadScalarApplication` equations, layout alignment lower bounds, fixed-array
// length queries, `StorageAlignment` bounds (including fresh inline allocation
// tracking), and structural read-projection endpoint typing.
//
// For `StorageAlignment`, we trace the queried place back through
// immutable whole-value moves, whole-collection views, and local references; if
// it originates in a fresh inline allocation whose projection stays inline, we
// compute its exact alignment floor via `ReferenceStorageGeometry` and cap it
// by `location_alignment_limit`. Otherwise we fall back to `[1, cap]` (or
// `[1, None]` when the cap depends on target sizes).
//
// Scope boundary: this module never substitutes concrete target type sizes or
// target-chosen alignments; target-dependent bounds are deferred to
// `scalar_target_ranges` and target layout passes. Dynamic array index bounds
// are likewise left to contract proof checks rather than structural read typing.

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

/// Returns the equality linking a `ReadScalarApplication` result to its
/// catalog application (without supplying any target-specific numeric value).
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

/// Returns `align_of::<T>() >= 1` for layout alignment observations; concrete
/// sizes and stronger alignments are deferred to target layout.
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

/// Returns the declared length of the fixed array referenced by `operation`.
/// Nested runtime indices still carry their own bounds checks.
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

/// Returns the target-independent alignment bounds for a `StorageAlignment`
/// operation: always `>= 1`, bounded above by the declared alignment cap when
/// target-independent, and tighter for fresh inline allocations.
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

/// Target-independent `(minimum, maximum)` alignment bounds (`minimum >= 1`;
/// `maximum` is `Some(cap)` when independent of target type sizes).
pub fn storage_alignment_bounds(
    types: &[StructuralTypeDeclaration],
    machine: &terminal_psi::TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> (u64, Option<u64>) {
    let type_index = std::cell::OnceCell::new();
    let get_index = || {
        type_index.get_or_init(|| {
            crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types)
        })
    };
    if let Some(bounds) = fresh_inline_alignment_with_index(&get_index, machine, place, path) {
        return (*bounds.start(), Some(*bounds.end()));
    }
    (
        1,
        storage_alignment_cap_with_index(&get_index, machine, place, path),
    )
}

fn storage_alignment_cap_with_index<'a>(
    get_index: &impl Fn() -> &'a crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'a>,
    machine: &terminal_psi::TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<u64> {
    let root = machine.structural_place_type(place)?;
    let mut geometry = crate::ReferenceStorageGeometry::new(get_index(), |id| {
        Err(crate::StorageGeometryError::UnresolvedExtent(id))
    });
    geometry.location_alignment_limit(root, path)
}

fn storage_alignment_proposition(
    subject: ScalarTerm,
    minimum: u64,
    maximum: Option<u64>,
) -> Option<Proposition> {
    let value_type = subject.scalar_type();
    if !terminal_psi::StorageLocationQuery::Alignment.admits_result(value_type) {
        return None;
    }
    let integer = value_type.as_integer()?;
    let lower_term = ScalarTerm::Integer {
        scalar_type: integer,
        value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(minimum)),
    };
    let Some(cap) = maximum.filter(|cap| *cap >= minimum) else {
        return Some(Proposition::LessOrEqual(lower_term, subject));
    };
    let lower = Proposition::LessOrEqual(lower_term, subject.clone());
    let upper = Proposition::LessOrEqual(
        subject,
        ScalarTerm::Integer {
            scalar_type: integer,
            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(cap)),
        },
    );
    Some(Proposition::Conjunction(vec![lower, upper]))
}

/// Lower bound (`>= 1` or stronger for a fresh allocation) on alignment.
fn storage_alignment_lower_bound(subject: ScalarTerm, minimum: Option<u64>) -> Option<Proposition> {
    storage_alignment_proposition(subject, minimum.unwrap_or(1), None)
}

/// Returns the intrinsic lower bound for a structural read (currently alignment `>= 1`).
pub fn structural_observation_bound(
    path: &[ScalarReadProjection],
    subject: &ScalarTerm,
) -> Option<Proposition> {
    match path.last()? {
        ScalarReadProjection::Alignment => storage_alignment_lower_bound(subject.clone(), None),
        _ => None,
    }
}

/// Target-independent upper bound (`subject <= cap`) for `align_of(view)`,
/// matching the runtime cap enforced by both engines.
pub fn structural_observation_upper_bound(
    types: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
    subject: &ScalarTerm,
) -> Option<Proposition> {
    let (ScalarReadProjection::Alignment, prefix) = path.split_last()? else {
        return None;
    };
    let value_type = subject.scalar_type();
    if !terminal_psi::StorageLocationQuery::Alignment.admits_result(value_type) {
        return None;
    }
    let integer = value_type.as_integer()?;
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    if prefix.is_empty() {
        let mut geometry = crate::ReferenceStorageGeometry::new(&type_index, |id| {
            Err(crate::StorageGeometryError::UnresolvedExtent(id))
        });
        let cap = geometry.location_alignment_limit(root, &[])?;
        return Some(Proposition::LessOrEqual(
            subject.clone(),
            ScalarTerm::Integer {
                scalar_type: integer,
                value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(cap)),
            },
        ));
    }
    let mut current = root;
    let mut static_steps = Vec::with_capacity(prefix.len());
    for step in prefix {
        match step {
            ScalarReadProjection::Static(segment) => static_steps.push(*segment),
            ScalarReadProjection::Referent => static_steps.push(Static::Referent),
            ScalarReadProjection::Index(_) => {
                let canonical =
                    crate::canonical_structural_storage_path(&type_index, current, &static_steps)?;
                let parent = crate::runtime_structural_path_tip(&type_index, current, &canonical)?;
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
    let canonical = crate::canonical_structural_storage_path(&type_index, current, &static_steps)?;
    let mut geometry = crate::ReferenceStorageGeometry::new(&type_index, |id| {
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

/// Returns the exact alignment when a fresh inline allocation's lower and
/// upper bounds are equal.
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
        let mut modified = false;
        operation.kind.visit_storage_uses_with_arguments(
            |_| true,
            |used, access| {
                let touches_place = match used {
                    terminal_psi::StructuralStorageUse::Place(used_place) => used_place == place,
                    terminal_psi::StructuralStorageUse::Projection(projection) => {
                        projection.root == place
                    }
                    terminal_psi::StructuralStorageUse::Canonical { root, .. }
                    | terminal_psi::StructuralStorageUse::ObservedField { root, .. } => {
                        root == place
                    }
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
                    modified = true;
                }
            },
        );
        if modified {
            return false;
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
            found = Some(match literal {
                semantic_vocabulary::IntegerValue::Unsigned(n) => u64::try_from(n).ok()?,
                semantic_vocabulary::IntegerValue::Signed(n) => u64::try_from(n).ok()?,
            });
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
    let type_index = std::cell::OnceCell::new();
    fresh_inline_alignment_with_index(
        &|| {
            type_index.get_or_init(|| {
                crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types)
            })
        },
        machine,
        place,
        path,
    )
}

fn fresh_inline_alignment_with_index<'a>(
    get_index: &impl Fn() -> &'a crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'a>,
    machine: &terminal_psi::TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<std::ops::RangeInclusive<u64>> {
    let original_root = machine.structural_place_type(place)?;
    let (first_producer, first_root) = machine.producing_operation(place)?;
    if !matches!(
        first_producer.kind,
        OperationKind::MoveStructuralValue { .. }
            | OperationKind::EstablishElementView {
                region: terminal_psi::ElementViewRegion::WholeCollection,
                ..
            }
            | OperationKind::EstablishMutableElementView {
                region: terminal_psi::ElementViewRegion::WholeCollection,
                ..
            }
            | OperationKind::EstablishReference { storage: None, .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::EstablishStructuralLocal {}
            | OperationKind::EstablishZeroedStructural {}
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
    ) {
        return None;
    }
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
    // Each forwarding place has one producer and one source. Revisiting it
    // cycles, so a successful walk visits at most every declared place once.
    for step in 0..machine.structural_places.len() {
        let (producer, root) = if step == 0 {
            (first_producer, first_root)
        } else {
            machine.producing_operation(current_place)?
        };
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
                if !source.path.is_empty() {
                    let mut next_path = Vec::with_capacity(source.path.len() + current_path.len());
                    next_path.extend_from_slice(&source.path);
                    next_path.extend(current_path);
                    current_path = next_path;
                }
                current_place = source.place;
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
                if source.path.is_empty() {
                    current_path.remove(0);
                } else {
                    let mut next_path =
                        Vec::with_capacity(source.path.len() + current_path.len() - 1);
                    next_path.extend_from_slice(&source.path);
                    next_path.extend(current_path.into_iter().skip(1));
                    current_path = next_path;
                }
                current_place = source.place;
                continue;
            }
            OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::EstablishStructuralLocal {}
            | OperationKind::EstablishZeroedStructural {}
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. } => {
                let type_index = get_index();
                if !crate::projection_stays_in_inline_storage(type_index, root, &current_path) {
                    return None;
                }
                let mut geometry = crate::ReferenceStorageGeometry::new(type_index, |id| {
                    Err(crate::StorageGeometryError::UnresolvedExtent(id))
                });
                // Only a contiguous region inside a fresh aligned allocation
                // establishes a lower bound; the cap alone is not a floor.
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
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
) -> Option<ScalarType> {
    structural_read_type_with_extents(types, root, path, |_, _| ())
}

/// Resolves a structural read's scalar type and reports each indexed array's
/// declared length (`None` for views, whose length is dynamic).
pub fn structural_read_type_with_extents<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
    indexed: impl FnMut(usize, Option<terminal_psi::ArrayExtent>),
) -> Option<ScalarType> {
    structural_read_type_with_crossings(types, root, path, indexed, |_, _| ())
}

/// Like `structural_read_type_with_extents`, also reporting each `Referent`
/// crossing's position and borrow access.
pub fn structural_read_type_with_crossings<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
    indexed: impl FnMut(usize, Option<terminal_psi::ArrayExtent>),
    crossed: impl FnMut(usize, StructuralAccess),
) -> Option<ScalarType> {
    scalar_read_endpoint(types, root, path, indexed, crossed).map(|(scalar, _)| scalar)
}

/// Returns the primitive scalar storage type reached by a borrowed path
/// (`None` for computed observations like view length).
pub fn indexed_borrowed_scalar_declaration<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
) -> Option<StructuralTypeId> {
    scalar_read_endpoint(types, root, path, |_, _| (), |_, _| ())?.1
}

/// Resolves a readable byte-sequence carrier reached by `path` from `root`.
/// Rejects `WriteOnlyBorrow` views (and any `WriteOnlyBorrow` crossing) and
/// non-byte-sequence endpoints.
pub fn structural_read_byte_sequence_carrier<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
) -> Option<ByteSequenceCarrier> {
    structural_read_byte_sequence_carrier_with_extents(types, root, path, |_, _| ())
}

/// Like `structural_read_byte_sequence_carrier`, also reporting each indexed
/// collection's declared extent along `path`.
pub fn structural_read_byte_sequence_carrier_with_extents<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
    indexed: impl FnMut(usize, Option<terminal_psi::ArrayExtent>),
) -> Option<ByteSequenceCarrier> {
    let target = walk_read_target(types.clone(), root, path, indexed, |_, _| ())?;
    let carrier = match target {
        Target::Bytes(carrier) => carrier,
        Target::Declaration(id) => match types.unique(id)?.shape {
            StructuralTypeShape::ByteSequence(carrier) => carrier,
            _ => return None,
        },
        Target::Scalar(_) => return None,
    };
    if matches!(
        carrier,
        ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::WriteOnlyBorrow)
        } | ByteSequenceCarrier::BoundedView {
            access: Some(StructuralAccess::WriteOnlyBorrow),
            ..
        }
    ) {
        return None;
    }
    Some(carrier)
}

fn scalar_read_endpoint<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
    indexed: impl FnMut(usize, Option<terminal_psi::ArrayExtent>),
    crossed: impl FnMut(usize, StructuralAccess),
) -> Option<(ScalarType, Option<StructuralTypeId>)> {
    match walk_read_target(types.clone(), root, path, indexed, crossed)? {
        Target::Scalar(scalar) => Some((scalar, None)),
        Target::Declaration(root) => match types.unique(root)?.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => Some((scalar, Some(root))),
            _ => None,
        },
        Target::Bytes(_) => None,
    }
}

fn walk_read_target<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[ScalarReadProjection],
    mut indexed: impl FnMut(usize, Option<terminal_psi::ArrayExtent>),
    mut crossed: impl FnMut(usize, StructuralAccess),
) -> Option<Target> {
    let declaration = |identity| types.unique(identity);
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
                return Some(Target::Scalar(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).ok()?,
                )));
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
                        // Dynamic index bounds (`0 <= index < length`) are checked
                        // as contract proof checks, not structural type errors.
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
                    ByteSequenceCarrier::BorrowedView { .. }
                    | ByteSequenceCarrier::BoundedView { .. }
                    | ByteSequenceCarrier::BoundedOwned { .. } => {}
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
    Some(target)
}
