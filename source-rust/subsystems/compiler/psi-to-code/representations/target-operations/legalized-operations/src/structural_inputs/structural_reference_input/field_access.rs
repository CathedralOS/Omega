// Resolves byte offsets and access envelopes for scalar, mixed-common, and sum-case field reads and stores.

use super::*;

pub fn field_store_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<PrimitiveAccessGeometry> {
    primitive_access_geometry(
        root,
        path,
        scalar,
        declarations,
        |root, path, scalar, declarations| {
            inline_scalar_field_geometry(root, path, field, scalar, declarations)
        },
    )
}

pub fn store(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32, Vec<RuntimeElement>)> {
    let geometry = field_store_geometry(root, path, field, scalar, declarations)?;
    Some((geometry.byte_offset, geometry.byte_size, geometry.elements))
}

pub(super) fn inline_scalar_field_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32, Vec<RuntimeElement>)> {
    if let Some((StructuralPathSegment::Case(case), prefix)) = path.split_last() {
        let (carrier, carrier_offset, elements) = runtime_projection(root, prefix, declarations)?;
        let (offset, bytes) = case_field_read(carrier, &[], *case, field, scalar, declarations)?;
        return Some((carrier_offset.checked_add(offset)?, bytes, elements));
    }
    if let Some((carrier, carrier_offset, elements)) = runtime_projection(root, path, declarations)
        && let Some((offset, bytes)) =
            mixed_common_field_geometry(carrier, field, scalar, declarations)
    {
        return Some((carrier_offset.checked_add(offset)?, bytes, elements));
    }
    scalar_field_geometry(root, path, field, scalar, declarations, false)
}

pub fn element_leaf_geometry(
    element: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32)> {
    let (offset, bytes, elements) = element_leaf_projection(element, path, scalar, declarations)?;
    elements.is_empty().then_some((offset, bytes))
}

pub fn element_leaf_projection(
    element: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32, Vec<RuntimeElement>)> {
    if terminal_semantics::element_view_leaf_scalar(declarations, element, path) != Some(scalar) {
        return None;
    }
    if let Some((StructuralPathSegment::Field(identity), prefix)) = path.split_last() {
        let (parent, _, _) = runtime_projection(element, prefix, declarations)?;
        let StructuralTypeShape::Record { fields, .. } =
            &find_structural_type(declarations, parent)?.shape
        else {
            return None;
        };
        let field = terminal_psi::field_by_identity(fields, *identity)?;
        if field.field_type.scalar_type() == Some(scalar) {
            return scalar_field_geometry(element, prefix, field.id, scalar, declarations, false);
        }
    }
    primitive_geometry(element, path, scalar, declarations)
}

pub(super) fn scalar_field_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
    observes_byte_length: bool,
) -> Option<(u32, u32, Vec<RuntimeElement>)> {
    let (carrier, carrier_offset, elements) = runtime_projection(root, path, declarations)?;
    let carrier_shape = &find_structural_type(declarations, carrier)?.shape;
    if matches!(
        carrier_shape,
        StructuralTypeShape::Mixed { .. } | StructuralTypeShape::TargetSum { .. }
    ) {
        if observes_byte_length {
            return None;
        }
        let (offset, bytes) = mixed_common_field_geometry(carrier, field, scalar, declarations)?;
        let offset = carrier_offset.checked_add(offset)?;
        return scalar_access_within_storage(root, offset, bytes, &elements, declarations)
            .then_some((offset, bytes, elements));
    }
    let StructuralTypeShape::Record { fields, .. } = carrier_shape else {
        return None;
    };
    let mut offset = 0;
    for candidate in fields.iter().filter(|field| {
        !field.relevance.is_erased()
            && !matches!(field.field_type, StructuralFieldType::Erased { .. })
    }) {
        if candidate.storage.is_some() && candidate.id != field {
            continue;
        }
        if candidate.id == field
            && let Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(fragments)) =
                candidate.storage.as_ref()
        {
            if observes_byte_length
                || matches!(
                    candidate.field_type,
                    StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
                )
                || candidate.field_type.scalar_type() != Some(scalar)
            {
                return None;
            }
            let (start, bytes) = fragments.byte_envelope()?;
            let offset = carrier_offset.checked_add(u32::try_from(start).ok()?)?;
            let bytes = u32::try_from(bytes).ok()?;
            return scalar_access_within_storage(root, offset, bytes, &elements, declarations)
                .then_some((offset, bytes, elements));
        }
        let placement = declarations
            .field_placement(candidate, carrier, offset)
            .ok()?;
        let layout = placement.shape;
        offset = placement.byte_offset;
        if candidate.id == field {
            let mut length_word = 0;
            let matches_type = match &candidate.field_type {
                StructuralFieldType::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { .. },
                )
                | StructuralFieldType::PredicateByteSequence {
                    carrier: terminal_psi::ByteSequenceCarrier::BoundedOwned { .. },
                    ..
                } => {
                    observes_byte_length
                        && matches!(scalar, ScalarType::Integer(integer)
                        if Ok(integer) == semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned, 64))
                }
                StructuralFieldType::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                    },
                )
                | StructuralFieldType::PredicateByteSequence {
                    carrier:
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                        },
                    ..
                } => {
                    length_word = 8;
                    observes_byte_length
                        && matches!(scalar, ScalarType::Integer(integer)
                        if Ok(integer) == semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned, 64))
                }
                StructuralFieldType::Structural(child) => {
                    match find_structural_type(declarations, *child).map(|decl| &decl.shape) {
                        Some(view @ StructuralTypeShape::ElementView { .. }) => {
                            length_word =
                                calling_conventions::terminal_layout::element_view_length_offset(
                                    view,
                                )?;
                            observes_byte_length
                                && matches!(scalar, ScalarType::Integer(integer)
                                if Ok(integer) == semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned, 64))
                        }
                        Some(StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                            },
                        )) => {
                            length_word = 8;
                            observes_byte_length
                                && matches!(scalar, ScalarType::Integer(integer)
                                if Ok(integer) == semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned, 64))
                        }
                        _ => false,
                    }
                }
                StructuralFieldType::Scalar(actual) | StructuralFieldType::Atomic(actual) => {
                    !observes_byte_length && *actual == scalar
                }
                StructuralFieldType::IeeeFloat(format) => {
                    !observes_byte_length && ScalarType::IeeeFloat(*format) == scalar
                }
                StructuralFieldType::BoundedInteger(bounds)
                | StructuralFieldType::AtomicBoundedInteger(bounds) => {
                    !observes_byte_length && ScalarType::Integer(bounds.integer_type()) == scalar
                }
                StructuralFieldType::RefinedScalar(refinement) => {
                    !observes_byte_length && refinement.carrier() == scalar
                }
                StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Erased { .. } => false,
            };
            if !matches_type {
                return None;
            }
            let offset = carrier_offset
                .checked_add(offset)?
                .checked_add(length_word)?;
            let bytes = if let Some(stored) = candidate
                .storage
                .as_ref()
                .and_then(|storage| storage.stored_scalar())
            {
                u32::from(runtime_abi::ScalarStorageCodec::from_scalar(stored)?.byte_size())
            } else {
                scalar_shape(scalar)
                    .map(|shape| shape.byte_size)
                    .or_else(|| {
                        target_vocabulary::arithmetic::wide_fixed_integer(scalar)
                            .map(|int| u32::from(int.bits().div_ceil(8)))
                    })?
            };
            if !scalar_access_within_storage(root, offset, bytes, &elements, declarations) {
                return None;
            }
            return Some((offset, bytes, elements));
        }
        offset = offset.checked_add(layout.byte_size)?;
    }
    None
}

// Borrowed slice/view roots store a descriptor rather than the inline elements,
// so their `shape(root)` byte size bounds the descriptor and cannot check an
// offset inside the pointed-to backing storage.
pub(super) fn scalar_access_within_storage(
    root: StructuralTypeId,
    offset: u32,
    bytes: u32,
    elements: &[RuntimeElement],
    declarations: &NativeGeometry<'_>,
) -> bool {
    let descriptor_frame = matches!(
        find_structural_type(declarations, root).map(|declaration| &declaration.shape),
        Some(
            StructuralTypeShape::ElementView {
                access: Some(_),
                ..
            } | StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
            )
        )
    );
    descriptor_frame
        || shape(root, declarations).is_some_and(|storage| {
            runtime_span_within_storage(
                u64::from(offset),
                u64::from(bytes),
                elements,
                u64::from(storage.byte_size),
            )
        })
}

pub fn field_read(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32)> {
    if !path.iter().all(|segment| {
        matches!(
            segment,
            StructuralPathSegment::Field(_)
                | StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::Case(_)
        )
    }) {
        return None;
    }
    let root_shape = &find_structural_type(declarations, structural_type)?.shape;
    let root = match root_shape {
        StructuralTypeShape::ElementView {
            access: Some(_), ..
        } => None,
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => Some(shape(structural_type, declarations)?),
    };
    if let Some(read) = mixed_common_field_read(structural_type, path, field, scalar, declarations)
    {
        return (root.is_none()
            || u64::from(read.0).checked_add(u64::from(read.1))?
                <= u64::from(root.unwrap().byte_size))
        .then_some(read);
    }
    let (offset, bytes, elements) =
        scalar_field_geometry(structural_type, path, field, scalar, declarations, false)?;
    elements.is_empty().then_some((offset, bytes))
}

fn mixed_common_field_read(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32)> {
    let (carrier, carrier_offset) = project(structural_type, path, declarations)?;
    let (offset, bytes) = mixed_common_field_geometry(carrier, field, scalar, declarations)?;
    Some((carrier_offset.checked_add(offset)?, bytes))
}

fn mixed_common_field_geometry(
    carrier: StructuralTypeId,
    field: StructuralFieldId,
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32)> {
    let (StructuralTypeShape::Mixed { fields, .. } | StructuralTypeShape::TargetSum { fields, .. }) =
        &find_structural_type(declarations, carrier)?.shape
    else {
        return None;
    };
    let (position, declaration) = fields
        .iter()
        .filter(|candidate| !candidate.relevance.is_erased())
        .enumerate()
        .find(|(_, candidate)| candidate.id == field)?;
    if declaration.field_type.scalar_type() != Some(scalar) {
        return None;
    }
    let placed = case_layout(carrier, declarations)?
        .common_fields
        .get(position)
        .copied()?;
    let bytes = scalar_shape(scalar)
        .map(|shape| shape.byte_size)
        .or_else(|| {
            target_vocabulary::arithmetic::wide_fixed_integer(scalar)
                .map(|int| u32::from(int.bits().div_ceil(8)))
        })?;
    (placed.shape.byte_size == bytes).then_some((placed.byte_offset, bytes))
}

pub fn case_field_read(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    case: semantic_vocabulary::StructuralCaseId,
    field: StructuralFieldId,
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32)> {
    if path.iter().any(|segment| {
        matches!(
            segment,
            StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::Referent
                | StructuralPathSegment::FixedRange { .. }
        )
    }) {
        return None;
    }
    let root = shape(structural_type, declarations)?;
    let (sum, sum_offset) = project(structural_type, path, declarations)?;
    let cases = find_structural_type(declarations, sum)?.shape.sum_cases()?;
    let case_position = structural_case_position(cases, case)?;
    let (field_position, declaration) = cases[case_position]
        .fields
        .iter()
        .filter(|candidate| !candidate.relevance.is_erased())
        .enumerate()
        .find(|(_, candidate)| candidate.id == field)?;
    if declaration.field_type.scalar_type() != Some(scalar) {
        return None;
    }
    let placed = case_layout(sum, declarations)?
        .cases
        .get(case_position)?
        .fields
        .get(field_position)
        .copied()?;
    let bytes = scalar_shape(scalar)
        .map(|shape| shape.byte_size)
        .or_else(|| {
            target_vocabulary::arithmetic::wide_fixed_integer(scalar)
                .map(|int| u32::from(int.bits().div_ceil(8)))
        })?;
    let offset = sum_offset.checked_add(placed.byte_offset)?;
    (placed.shape.byte_size == bytes
        && u64::from(offset).checked_add(u64::from(bytes))? <= u64::from(root.byte_size))
    .then_some((offset, bytes))
}
