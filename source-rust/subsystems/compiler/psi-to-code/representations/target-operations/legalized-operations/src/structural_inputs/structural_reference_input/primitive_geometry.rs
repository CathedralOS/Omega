// Resolves native byte offsets, sizes, and runtime index strides for primitive scalar and atomic-cell accesses.

use super::*;

pub struct PrimitiveAccessGeometry {
    pub byte_offset: u32, // Byte offset within the final storage region (after dereferencing `pointer_slots`).
    pub byte_size: u32,
    pub elements: Vec<RuntimeElement>,
    pub pointer_slots: Vec<PointerSlot>,
    pub uses_borrowed_backing: bool, // True when the path crosses a borrowed view or reference descriptor.
}

pub fn atomic_cell_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<PrimitiveAccessGeometry> {
    terminal_semantics::atomic_cell_type(declarations.iter(), root, path)
        .filter(|cell| cell.scalar_type() == scalar)?;
    let regions = storage_projection_regions(root, path, declarations)?;
    if !regions.readable {
        return None;
    }
    let suffix = &path[regions.segment_start..];
    let (byte_offset, byte_size, leaf_elements) =
        if let Some((StructuralPathSegment::Field(_), prefix)) = suffix.split_last() {
            let field = terminal_semantics::runtime_structural_field(
                declarations.iter(),
                regions.root,
                suffix,
            )?;
            store(regions.root, prefix, field.id, scalar, declarations)?
        } else {
            let (selected, offset, elements) =
                runtime_projection(regions.root, suffix, declarations)?;
            if !matches!(
                find_structural_type(declarations, selected)?.shape,
                StructuralTypeShape::AtomicCell(cell) if cell.scalar_type() == scalar
            ) {
                return None;
            }
            (offset, shape(selected, declarations)?.byte_size, elements)
        };
    let mut elements = regions.elements;
    elements.extend(leaf_elements);
    Some(PrimitiveAccessGeometry {
        byte_offset,
        byte_size,
        elements,
        pointer_slots: regions.pointer_slots,
        uses_borrowed_backing: regions.uses_borrowed_backing,
    })
}

pub fn primitive_store(
    destination: &operation_operands::structural_stores::StructuralScalarStoreDestination,
    path: &[StructuralPathSegment],
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<PrimitiveAccessGeometry> {
    let owns_claims = matches!(
        destination,
        operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedResult {
            result,
            ..
        } if !result.qualification_establishments.is_empty() || !result.claims.is_empty()
    );
    if !terminal_semantics::primitive_store_preserves_custody(
        destination.multiplicity(),
        owns_claims,
        path,
    ) {
        return None;
    }
    match destination {
        operation_operands::structural_stores::StructuralScalarStoreDestination::Parameter(
            parameter,
        ) => {
            if !matches!(
                parameter.access,
                terminal_psi::StructuralAccess::Owned
                    | terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            ) {
                return None;
            }
        }
        operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedResult {
            ..
        } => {}
        operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedBlockParameter {
            parameter,
            ..
        } => {
            if parameter.access != terminal_psi::StructuralAccess::Owned {
                return None;
            }
        }
    }
    primitive_access_geometry(
        destination.structural_type(),
        path,
        scalar,
        declarations,
        primitive_geometry,
    )
}

pub(super) fn primitive_access_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
    endpoint: impl Fn(
        StructuralTypeId,
        &[StructuralPathSegment],
        ScalarType,
        &NativeGeometry<'_>,
    ) -> Option<(u32, u32, Vec<RuntimeElement>)>,
) -> Option<PrimitiveAccessGeometry> {
    let regions = storage_projection_regions(root, path, declarations)?;
    let (byte_offset, byte_size, leaf_elements) = endpoint(
        regions.root,
        &path[regions.segment_start..],
        scalar,
        declarations,
    )?;
    let mut elements = regions.elements;
    elements.extend(leaf_elements);
    Some(PrimitiveAccessGeometry {
        byte_offset,
        byte_size,
        elements,
        pointer_slots: regions.pointer_slots,
        uses_borrowed_backing: regions.uses_borrowed_backing,
    })
}

pub fn primitive_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32, Vec<RuntimeElement>)> {
    find_structural_type(declarations, root)?;
    if let Some((selector, prefix)) = path.split_last()
        && matches!(
            selector,
            StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. }
        )
        && let Some((selected, owner_offset, mut elements)) =
            runtime_projection(root, prefix, declarations)
        && let StructuralTypeShape::ByteSequence(carrier) =
            find_structural_type(declarations, selected)?.shape
    {
        if terminal_semantics::primitive_projection_type(declarations.iter(), root, path)
            != Some(scalar)
        {
            return None;
        }
        // `BoundedOwned` leads with an 8-byte length word before its bytes;
        // `BoundedView` and `BorrowedView` point directly at byte 0.
        let (payload_offset, extent) = match carrier {
            terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity } => (8u32, Some(capacity)),
            terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. } => {
                (0u32, Some(capacity))
            }
            terminal_psi::ByteSequenceCarrier::BorrowedView { .. } => (0u32, None),
        };
        let payload_offset = owner_offset.checked_add(payload_offset)?;
        return match selector {
            StructuralPathSegment::FixedIndex(index) => {
                if extent.is_some_and(|extent| *index >= extent) {
                    return None;
                }
                Some((
                    payload_offset.checked_add(u32::try_from(*index).ok()?)?,
                    1,
                    elements,
                ))
            }
            StructuralPathSegment::RuntimeIndex { index, obligation } => {
                elements.push(RuntimeElement {
                    index: *index,
                    obligation: *obligation,
                    stride: 1,
                    extent,
                });
                Some((payload_offset, 1, elements))
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::Case(_)
            | StructuralPathSegment::Field(_)
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. }
            | StructuralPathSegment::Referent => None,
        };
    }
    if let Some((StructuralPathSegment::Field(identity), carrier_path)) = path.split_last() {
        let (carrier, _, _) = runtime_projection(root, carrier_path, declarations)?;
        if let Some(fields) = find_structural_type(declarations, carrier)?
            .shape
            .direct_fields()
        {
            let field = terminal_psi::live_field_by_identity(fields, *identity)?;
            if field.field_type.scalar_type() == Some(scalar) {
                return scalar_field_geometry(
                    root,
                    carrier_path,
                    field.id,
                    scalar,
                    declarations,
                    false,
                );
            }
        }
    }
    let (leaf, offset, elements) = runtime_projection(root, path, declarations)?;
    let declaration = find_structural_type(declarations, leaf)?;
    if declaration.shape != StructuralTypeShape::PrimitiveScalar(scalar) {
        return None;
    }
    let bytes = scalar_shape(scalar)
        .map(|shape| shape.byte_size)
        .or_else(|| {
            target_vocabulary::arithmetic::wide_fixed_integer(scalar)
                .map(|int| u32::from(int.bits().div_ceil(8)))
        })?;
    scalar_access_within_storage(root, offset, bytes, &elements, declarations)
        .then_some((offset, bytes, elements))
}

pub fn primitive_read_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<PrimitiveAccessGeometry> {
    if terminal_semantics::primitive_read_projection_type(declarations.iter(), root, path)
        != Some(scalar)
    {
        return None;
    }
    primitive_access_geometry(
        root,
        path,
        scalar,
        declarations,
        contiguous_primitive_read_geometry,
    )
}

fn contiguous_primitive_read_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32, Vec<RuntimeElement>)> {
    if let Some(geometry) = primitive_geometry(root, path, scalar, declarations) {
        return Some(geometry);
    }
    let (StructuralPathSegment::Field(_), carrier) = path.split_last()? else {
        return None;
    };
    let field = terminal_semantics::runtime_structural_field(declarations.iter(), root, path)?;
    if field.field_type.scalar_type() != Some(scalar) {
        return None;
    }
    inline_scalar_field_geometry(root, carrier, field.id, scalar, declarations)
}

pub fn shape(root: StructuralTypeId, declarations: &NativeGeometry<'_>) -> Option<ValueShape> {
    declarations.shape(root).ok()
}

pub fn parameter_shape<'declaration>(
    parameter: impl Into<operation_operands::calls::StructuralCallFormal<'declaration>>,
    declarations: &NativeGeometry<'_>,
) -> Option<ValueShape> {
    let parameter = parameter.into();
    calling_conventions::terminal_layout::structural_parameter_shape(
        parameter.structural_type,
        parameter.access,
        parameter.multiplicity,
        declarations,
    )
}

pub fn internal_borrow_shape(
    structural_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<ValueShape> {
    calling_conventions::terminal_layout::internal_borrow_shape(structural_type, declarations)
}

pub fn owned_storage_shape(
    structural_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<ValueShape> {
    // Owned sequences use inline aggregate storage. A borrowing opaque
    // owner uses this path when its checked preparation supplies a layout.
    find_structural_type(declarations, structural_type).filter(|declaration| {
        declaration.shape.is_composite_shape()
            || declaration.shape.is_bounded_owned_byte_sequence()
            || matches!(
                declaration.shape,
                StructuralTypeShape::ElementView { access: None, .. }
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::AtomicCell(_)
            )
    })?;
    stored_value_shape(structural_type, declarations)
}

pub fn stored_value_shape(
    structural_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<ValueShape> {
    shape(structural_type, declarations)
}

pub fn primitive_array_shape(
    root: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<ValueShape> {
    let mut current = root;
    let mut array = false;
    for _ in 0..declarations.len() {
        match find_structural_type(declarations, current)?.shape {
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(_),
            } => {
                array = true;
                current = element;
            }
            StructuralTypeShape::PrimitiveScalar(scalar) if array => {
                if matches!(scalar, ScalarType::Integer(integer)
                    if integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed)
                {
                    return None;
                }
                // Scalar operation eligibility is narrower than storage layout.
                scalar_shape(scalar)?;
                return shape(root, declarations);
            }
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
            | StructuralTypeShape::TypeParameter => return None,
        }
    }
    None
}
