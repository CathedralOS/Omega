// Computes native byte offsets, descriptor slots, and capacity checks for byte-sequence views and fields.

use super::*;

pub fn borrowed_byte_view_presentation(
    source: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    view_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, Option<u64>, Option<u32>)> {
    if !find_structural_type(declarations, view_type).is_some_and(|declaration| {
        matches!(
            declaration.shape,
            StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
            )
        )
    }) {
        return None;
    }
    if let Some((offset, length)) = fixed_byte_array_view(source, argument, view_type, declarations)
    {
        return Some((offset, Some(length), Some(1)));
    }
    bounded_byte_view(source, argument, view_type, declarations)
        .filter(|geometry| geometry.elements.is_empty())
        .map(|geometry| (geometry.offset, None, None))
}

pub fn fixed_byte_array_view(
    source: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    view_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u64)> {
    let mut destination = source.clone();
    destination.structural_type = view_type;
    destination.access = argument.access;
    destination.multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted;
    let window = terminal_semantics::fixed_byte_array_window(
        declarations.indexed(),
        source,
        argument,
        &destination,
    )?;
    let (backing, offset) = project(source.structural_type, window.backing_path, declarations)?;
    if terminal_semantics::borrowed_referent_presentation(
        declarations.indexed(),
        backing,
        view_type,
    ) == Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
    {
        return None;
    }
    let root = shape(source.structural_type, declarations)?;
    // A root `BoundedView` stores an 8-byte pointer rather than the inline
    // backing array, so bounds-check the pointer word rather than `backing_length`.
    let stored_extent = if argument.path.is_empty()
        && matches!(
            terminal_psi::find_structural_type(declarations, source.structural_type)?.shape,
            terminal_psi::StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BoundedView { .. }
            )
        ) {
        8
    } else {
        window.backing_length
    };
    if u64::from(offset).checked_add(stored_extent)? > u64::from(root.byte_size) {
        return None;
    }
    let offset = u64::from(offset).checked_add(window.offset)?;
    Some((u32::try_from(offset).ok()?, window.length))
}

pub fn fixed_element_array_view(
    source: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    view_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u64, u32)> {
    let geometry = collection_view_geometry(source, argument, view_type, declarations)?;
    let terminal_semantics::CollectionExtent::Fixed(length) = geometry.extent else {
        return None;
    };
    (geometry.storage == terminal_semantics::CollectionStorage::Inline
        && geometry.elements.is_empty())
    .then_some((geometry.offset, length, geometry.stride))
}

pub struct BoundedByteViewGeometry {
    pub offset: u32, // Byte offset of the `BoundedOwned` header (8-byte length + payload) from the root.
    pub capacity: u64,
    pub elements: Vec<RuntimeElement>,
}

pub fn bounded_byte_view(
    source: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    view_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<BoundedByteViewGeometry> {
    if source.place != argument.place
        || source.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
        || source.access == terminal_psi::StructuralAccess::WriteOnlyBorrow
        || !source.projected_qualifications.is_empty()
    {
        return None;
    }
    if argument.access != terminal_psi::StructuralAccess::SharedBorrow {
        return bounded_byte_field_borrow(source, argument, view_type, declarations, false).map(
            |(offset, capacity)| BoundedByteViewGeometry {
                offset,
                capacity,
                elements: Vec::new(),
            },
        );
    }
    let expected = terminal_psi::StructuralParameterDeclaration {
        place: argument.place,
        position: 0,
        structural_type: view_type,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        access: terminal_psi::StructuralAccess::SharedBorrow,
        qualifications: terminal_psi::ThinList::new(),
        projected_qualifications: terminal_psi::ThinList::new(),
        additional_input_qualifications: terminal_psi::ThinList::new(),
    };
    let capacity = terminal_semantics::shared_boundary_buffer_capacity(
        declarations.indexed(),
        source.structural_type,
        argument,
        &expected,
    )?;
    if !storage_projection_regions(source.structural_type, &argument.path, declarations)?
        .pointer_slots
        .is_empty()
    {
        return None;
    }
    let (selected, offset, elements) =
        collection_projection(source.structural_type, &argument.path, declarations)?;
    if *selected
        != StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedOwned {
            capacity,
        })
        || !runtime_span_within_storage(
            u64::from(offset),
            8u64.checked_add(capacity)?,
            &elements,
            u64::from(shape(source.structural_type, declarations)?.byte_size),
        )
    {
        return None;
    }
    Some(BoundedByteViewGeometry {
        offset,
        capacity,
        elements,
    })
}

pub fn bounded_byte_field_owner(
    source: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    view_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u64)> {
    bounded_byte_field_borrow(source, argument, view_type, declarations, true)
}

fn bounded_byte_field_borrow(
    source: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    view_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
    owned: bool,
) -> Option<(u32, u64)> {
    use terminal_psi::{StructuralAccess, StructuralMultiplicity};
    let Some((StructuralPathSegment::Field(_), _)) = argument.path.split_last() else {
        return None;
    };
    let shared_owned_storage = !owned
        && source.access == StructuralAccess::Owned
        && argument.access == StructuralAccess::SharedBorrow;
    let view_declaration = find_structural_type(declarations, view_type)?;
    if source.place != argument.place
        || !(shared_owned_storage
            || matches!(
                (source.access, argument.access),
                (
                    StructuralAccess::MutableBorrow,
                    StructuralAccess::SharedBorrow
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow,
                ) | (
                    StructuralAccess::SharedBorrow,
                    StructuralAccess::SharedBorrow
                ) | (
                    StructuralAccess::WriteOnlyBorrow,
                    StructuralAccess::WriteOnlyBorrow
                )
            ))
        || source.multiplicity != StructuralMultiplicity::Unrestricted
        || (owned || argument.access != StructuralAccess::SharedBorrow)
            && !source.qualifications.is_empty()
        || !source.projected_qualifications.is_empty()
        || !if owned {
            view_declaration.shape.is_bounded_owned_byte_sequence()
        } else {
            view_declaration.shape.is_borrowed_byte_carrier()
        }
    {
        return None;
    }
    if !owned && argument.access == StructuralAccess::WriteOnlyBorrow {
        return None;
    }
    let (selected, field_offset, elements) =
        collection_projection(source.structural_type, &argument.path, declarations)?;
    let StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedOwned {
        capacity,
    }) = *selected
    else {
        return None;
    };
    if !elements.is_empty()
        || !storage_projection_regions(source.structural_type, &argument.path, declarations)?
            .pointer_slots
            .is_empty()
        || (owned && view_declaration.shape != *selected)
    {
        return None;
    }
    (u64::from(field_offset)
        .checked_add(8)?
        .checked_add(capacity)?
        <= u64::from(shape(source.structural_type, declarations)?.byte_size))
    .then_some((field_offset, capacity))
}

pub struct ProjectedByteField {
    pub length_offset: u32, // Offset of the 8-byte length word (+0 for `BoundedOwned`, +8 for borrowed `(ptr, len)` views).
    pub descriptor_offset: Option<u32>, // `Some(offset)` when a 16-byte `(ptr, len)` descriptor is stored at `offset`.
    pub capacity: Option<u64>,          // `Some(cap)` only for `BoundedOwned` fields.
    pub elements: Vec<RuntimeElement>,
    pub pointer_slots: Vec<PointerSlot>,
}

pub fn projected_byte_field(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    declarations: &NativeGeometry<'_>,
) -> Option<ProjectedByteField> {
    let selected =
        terminal_semantics::projected_field_declaration(declarations.indexed(), root, path, field)?;
    let (capacity, length_word, descriptor) = match selected.field_type.byte_sequence_carrier() {
        Some(terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity }) => {
            (Some(capacity), 0, false)
        }
        Some(terminal_psi::ByteSequenceCarrier::BorrowedView { .. }) => (None, 8, true),
        _ => match selected
            .field_type
            .as_structural()
            .and_then(|identity| find_structural_type(declarations, identity))
            .map(|declaration| &declaration.shape)
        {
            Some(view @ StructuralTypeShape::ElementView { access: None, .. }) => (
                None,
                calling_conventions::terminal_layout::element_view_length_offset(view)?,
                false,
            ),
            Some(
                StructuralTypeShape::ElementView {
                    access: Some(_), ..
                }
                | StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
                ),
            ) => (None, 8, true),
            _ => return None,
        },
    };
    let mut field_path = Vec::with_capacity(path.len() + 1);
    field_path.extend_from_slice(path);
    field_path.push(StructuralPathSegment::Field(selected.identity));
    let regions = storage_projection_regions(root, &field_path, declarations)?;
    let (_, offset, leaf_elements) = project_storage(
        regions.root,
        field_path[regions.segment_start..]
            .iter()
            .map(Projection::from),
        declarations,
    )?;
    let mut elements = regions.elements;
    elements.extend(leaf_elements);
    Some(ProjectedByteField {
        length_offset: offset.checked_add(length_word)?,
        descriptor_offset: descriptor.then_some(offset),
        capacity,
        elements,
        pointer_slots: regions.pointer_slots,
    })
}

pub fn projected_view_slot(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
    declarations: &NativeGeometry<'_>,
) -> Option<ProjectedByteField> {
    let Some(field) = field else {
        let declaration = find_structural_type(declarations, root)?;
        return (path.is_empty()
            && matches!(
                declaration.shape,
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                )
            ))
        .then_some(ProjectedByteField {
            length_offset: 8,
            descriptor_offset: Some(0),
            capacity: None,
            elements: Vec::new(),
            pointer_slots: Vec::new(),
        });
    };
    let geometry = projected_byte_field(root, path, field, declarations)?;
    geometry.descriptor_offset?;
    Some(geometry)
}

pub fn byte_field_length(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u32)> {
    if !terminal_psi::is_static_structural_scalar_store_path(path) {
        return None;
    }
    scalar_field_geometry(structural_type, path, field, scalar, declarations, true)
        .map(|(offset, bytes, _)| (offset, bytes))
}

pub fn byte_field_storage(
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, u64)> {
    let scalar = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .ok()?,
    );
    let (offset, _) = byte_field_length(structural_type, path, field, scalar, declarations)?;
    let (carrier, _) = project(structural_type, path, declarations)?;
    let StructuralTypeShape::Record { fields, .. } =
        &find_structural_type(declarations, carrier)?.shape
    else {
        return None;
    };
    let mut matching = fields.iter().filter(|candidate| candidate.id == field);
    let selected = matching.next()?;
    if matching.next().is_some() {
        return None;
    }
    let Some(terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity }) =
        selected.field_type.byte_sequence_carrier()
    else {
        return None;
    };
    (u64::from(offset).checked_add(8)?.checked_add(capacity)?
        <= u64::from(shape(structural_type, declarations)?.byte_size))
    .then_some((offset, capacity))
}

pub fn typed_collection_layout_matches(
    collection: &StructuralTypeShape,
    target: StructuralTypeId,
    access: terminal_psi::StructuralAccess,
    declarations: &NativeGeometry<'_>,
) -> bool {
    let StructuralTypeShape::FixedArray {
        element: source, ..
    } = collection
    else {
        return true;
    };
    if *source == target {
        return true;
    }
    let Some(relation) = terminal_semantics::element_representation_relation(
        declarations.indexed(),
        *source,
        target,
        access,
    ) else {
        return false;
    };
    [
        (*source, &relation.source_layout),
        (target, &relation.target_layout),
    ]
    .into_iter()
    .all(|(element, layout)| {
        shape(element, declarations).is_some_and(|shape| {
            u64::from(shape.byte_size) == layout.size
                && u64::from(shape.alignment) == layout.alignment
        }) && layout.leaves.iter().all(|leaf| {
            element_leaf_geometry(element, &leaf.path, leaf.scalar_type, declarations)
                .is_some_and(|(offset, _)| u64::from(offset) == leaf.offset)
        })
    })
}
