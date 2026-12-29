// Splits structural paths at reference and borrowed-view crossings into ordered pointer-dereference slots and final region offsets.

use super::*;

pub use target_vocabulary::PointerSlot;

pub struct ReferenceSourceGeometry<Endpoint = StructuralTypeId> {
    pub region_root: StructuralTypeId, // Type of the storage region after the last pointer dereference.
    /// End of the selected element relative to the last backing pointer
    /// after runtime scaling. Fixed indices still contribute their stride.
    pub region_element_end: Option<u32>,
    pub uses_borrowed_backing: bool,
    pub readable: bool, // False if any crossed `Reference` only grants `WriteOnlyBorrow`.
    pub selected: Endpoint,
    pub byte_offset: u32, // Byte offset within `region_root`.
    pub pointer_slots: Vec<PointerSlot>,
    pub elements: Vec<RuntimeElement>,
}

pub fn element_view_length_geometry(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry> {
    let mut geometry = descriptor_source_geometry_at(root, formal, path, declarations)?;
    let selected_shape = &find_structural_type(declarations, geometry.selected)?.shape;
    if !geometry.readable || !matches!(selected_shape, StructuralTypeShape::ElementView { .. }) {
        return None;
    }
    geometry.byte_offset = geometry.byte_offset.checked_add(
        calling_conventions::terminal_layout::element_view_length_at(
            selected_shape,
            formal
                .filter(|_| path.is_empty())
                .map(|formal| formal.access),
        )?,
    )?;
    Some(geometry)
}

pub fn descriptor_source_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry> {
    reference_geometry(root, path, declarations, |root, path| {
        descriptor_projection(root, path, declarations)
    })
}

/// A direct slice parameter holds the pointer/count descriptor. Once its
/// pointer is crossed, the usual field and nested pointer layouts apply.
pub fn reference_formation_geometry_at<'types>(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'types>,
) -> Option<ReferenceSourceGeometry<std::borrow::Cow<'types, StructuralFieldType>>> {
    projection_at(
        root,
        formal,
        path,
        declarations,
        |identity| {
            Some(std::borrow::Cow::Owned(StructuralFieldType::Structural(
                identity,
            )))
        },
        |root, path| reference_formation_geometry(root, path, declarations),
    )
}

pub fn descriptor_source_geometry_at(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry> {
    projection_at(root, formal, path, declarations, Some, |root, path| {
        descriptor_source_geometry(root, path, declarations)
    })
}

pub(super) fn projection_at<Endpoint>(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
    direct: impl FnOnce(StructuralTypeId) -> Option<Endpoint>,
    project: impl FnOnce(
        StructuralTypeId,
        &[StructuralPathSegment],
    ) -> Option<ReferenceSourceGeometry<Endpoint>>,
) -> Option<ReferenceSourceGeometry<Endpoint>> {
    let Some(element) = borrowed_slice_element(root, formal, declarations) else {
        return project(root, path);
    };
    if path.is_empty() {
        return Some(ReferenceSourceGeometry {
            region_root: root,
            region_element_end: None,
            uses_borrowed_backing: false,
            readable: true,
            selected: direct(root)?,
            byte_offset: 0,
            pointer_slots: Vec::new(),
            elements: Vec::new(),
        });
    }
    let element_shape = shape(element, declarations)?;
    let first = calling_conventions::terminal_layout::borrowed_element_index(element_shape, path)?;
    let mut geometry = project(element, first.remaining)?;
    let count = usize::from(first.selector.is_some());
    for slot in &mut geometry.pointer_slots {
        slot.indices.start += count;
        slot.indices.end += count;
    }
    if let Some(slot) = geometry.pointer_slots.first_mut() {
        slot.byte_offset = slot.byte_offset.checked_add(first.fixed_offset)?;
        slot.indices.start = 0;
    } else {
        geometry.byte_offset = geometry.byte_offset.checked_add(first.fixed_offset)?;
        geometry.region_element_end =
            Some(first.fixed_offset.checked_add(element_shape.byte_size)?);
    }
    if let Some((index, obligation, stride)) = first.selector {
        let mut elements = Vec::with_capacity(geometry.elements.len() + 1);
        elements.push(RuntimeElement {
            index,
            obligation,
            stride,
            extent: None,
        });
        elements.extend(geometry.elements);
        geometry.elements = elements;
    }
    let mut pointer_slots = Vec::with_capacity(geometry.pointer_slots.len() + 1);
    pointer_slots.push(PointerSlot {
        byte_offset: 0,
        indices: 0..0,
        scalar_descriptor: false,
    });
    pointer_slots.extend(geometry.pointer_slots);
    geometry.pointer_slots = pointer_slots;
    geometry.uses_borrowed_backing = true;
    Some(geometry)
}

pub(super) fn borrowed_slice_element(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    declarations: &NativeGeometry<'_>,
) -> Option<StructuralTypeId> {
    let formal = formal.filter(|formal| formal.structural_type == root)?;
    let shape = &find_structural_type(declarations, root)?.shape;
    calling_conventions::terminal_layout::borrowed_slice_element(shape, formal.access)
}

pub fn reference_formation_geometry<'types>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'types>,
) -> Option<ReferenceSourceGeometry<std::borrow::Cow<'types, StructuralFieldType>>> {
    reference_geometry(root, path, declarations, |root, path| {
        if let Some((StructuralPathSegment::FixedRange { .. }, prefix)) = path.split_last() {
            let (storage, _, elements) = runtime_storage_projection(root, prefix, declarations)?;
            let region = declarations.storage_region(root, path)?;
            region.array?;
            Some((storage, u32::try_from(region.byte_offset).ok()?, elements))
        } else {
            runtime_storage_projection(root, path, declarations)
        }
    })
}

fn descriptor_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, u32, Vec<RuntimeElement>)> {
    use terminal_psi::ByteSequenceCarrier;

    runtime_projection_with_leaf_type(root, path, declarations, |field_type| {
        let Some(carrier) = field_type.byte_sequence_carrier() else {
            return field_type.canonical_leaf_type();
        };
        let field =
            terminal_semantics::runtime_structural_field(declarations.indexed(), root, path)?;
        if field.inline_carrier.is_some() {
            let carrier = terminal_semantics::StructuralDeclarations::inline_carrier(
                &declarations.indexed(),
                field,
            )?;
            return Some(StructuralFieldType::Structural(carrier.id));
        }
        // Only an inline field without a declared carrier uses the older
        // shape-based lookup. An authored carrier must resolve exactly.
        Some(StructuralFieldType::ByteSequence(match carrier {
            ByteSequenceCarrier::BorrowedView { .. } => {
                ByteSequenceCarrier::BorrowedView { access: None }
            }
            ByteSequenceCarrier::BoundedView { capacity, .. } => ByteSequenceCarrier::BoundedView {
                access: None,
                capacity,
            },
            owned => owned,
        }))
    })
}

pub fn reference_source_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry> {
    reference_source_geometry_with_leaf_type(root, path, declarations, |field| {
        if field.atomic_cell_type().is_some() {
            Some(field.clone())
        } else {
            field.canonical_leaf_type()
        }
    })
}

pub fn storage_address_geometry_at(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry<()>> {
    projection_at(
        root,
        formal,
        path,
        declarations,
        |_| Some(()),
        |root, path| storage_address_geometry(root, path, declarations),
    )
}

pub fn storage_address_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry<()>> {
    reference_geometry(root, path, declarations, |root, path| {
        let (_, offset, elements) = runtime_storage_projection(root, path, declarations)?;
        Some(((), offset, elements))
    })
}

pub fn reference_source_geometry_at(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry> {
    projection_at(root, formal, path, declarations, Some, |root, path| {
        reference_source_geometry(root, path, declarations)
    })
}

pub fn leaf_copy_geometry(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    expected: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry> {
    if formal.is_some_and(|formal| {
        formal.structural_type != root
            || formal.access == terminal_psi::StructuralAccess::WriteOnlyBorrow
    }) {
        return None;
    }
    let expected = find_structural_type(declarations, expected)?;
    projection_at(root, formal, path, declarations, Some, |root, path| {
        reference_source_geometry_with_leaf_type(root, path, declarations, |field| {
            field.leaf_copy_type(Some(expected))
        })
    })
}

fn reference_source_geometry_with_leaf_type(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
    leaf_type: impl Fn(&StructuralFieldType) -> Option<StructuralFieldType> + Copy,
) -> Option<ReferenceSourceGeometry> {
    reference_geometry(root, path, declarations, |root, path| {
        runtime_projection_with_leaf_type(root, path, declarations, leaf_type)
    })
}

pub(super) fn reference_geometry<Endpoint>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
    endpoint: impl Fn(
        StructuralTypeId,
        &[StructuralPathSegment],
    ) -> Option<(Endpoint, u32, Vec<RuntimeElement>)>,
) -> Option<ReferenceSourceGeometry<Endpoint>> {
    let regions = storage_projection_regions(root, path, declarations)?;
    let tail = &path[regions.segment_start..];
    let (selected, byte_offset, leaf_elements) = endpoint(regions.root, tail)?;
    let region_element_end = if let Some(
        StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. },
    ) = tail.first()
        && let StructuralTypeShape::ElementView {
            element,
            access: Some(_),
        } = &find_structural_type(declarations, regions.root)?.shape
    {
        let element_shape = shape(*element, declarations)?;
        let first =
            calling_conventions::terminal_layout::borrowed_element_index(element_shape, tail)?;
        Some(first.fixed_offset.checked_add(element_shape.byte_size)?)
    } else {
        None
    };
    let mut elements = regions.elements;
    elements.extend(leaf_elements);
    Some(ReferenceSourceGeometry {
        region_root: regions.root,
        region_element_end,
        uses_borrowed_backing: regions.uses_borrowed_backing,
        readable: regions.readable,
        selected,
        byte_offset,
        pointer_slots: regions.pointer_slots,
        elements,
    })
}

pub(super) struct StorageProjectionRegions {
    pub(super) root: StructuralTypeId, // Region type after the last pointer/view crossing.
    pub(super) segment_start: usize,   // First path segment index inside `root`.
    pub(super) elements: Vec<RuntimeElement>,
    pub(super) pointer_slots: Vec<PointerSlot>,
    pub(super) readable: bool,
    pub(super) uses_borrowed_backing: bool,
}

// Walks `path` and records a `PointerSlot` at every `Referent` or borrowed
// slice/byte-view index crossing, leaving `segment_start..` for the caller's
// endpoint projection inside the final storage region.
pub(super) fn storage_projection_regions(
    mut root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<StorageProjectionRegions> {
    let mut segment_start = 0;
    let mut elements = Vec::new();
    let mut pointer_slots = Vec::new();
    let mut readable = true;
    let mut uses_borrowed_backing = find_structural_type(declarations, root)?
        .shape
        .is_borrowed_byte_carrier();
    for (position, segment) in path.iter().enumerate() {
        if !matches!(
            segment,
            StructuralPathSegment::Referent
                | StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::RuntimeIndex { .. }
        ) {
            continue;
        }
        let selected = descriptor_projection(root, &path[segment_start..position], declarations);
        let Some((carrier, byte_offset, region_elements)) = selected else {
            if *segment == StructuralPathSegment::Referent {
                return None;
            }
            continue;
        };
        let carrier_shape = &find_structural_type(declarations, carrier)?.shape;
        uses_borrowed_backing |= carrier_shape.is_borrowed_byte_carrier();
        let (next_root, next_start, scalar_descriptor, descriptor_size) =
            match (segment, carrier_shape) {
                (
                    StructuralPathSegment::Referent,
                    StructuralTypeShape::Reference { referent, access },
                ) => {
                    readable &= matches!(
                        access,
                        terminal_psi::StructuralAccess::SharedBorrow
                            | terminal_psi::StructuralAccess::MutableBorrow
                    );
                    let scalar_descriptor = scalar_storage_type(*referent, declarations).is_some();
                    (
                        *referent,
                        position + 1,
                        scalar_descriptor,
                        Some(
                            if scalar_descriptor
                                || declarations.storage_inputs().is_package_witness(*referent)
                            {
                                runtime_abi::ScalarReferenceLayout::NATIVE.byte_size
                            } else {
                                8
                            },
                        ),
                    )
                }
                (
                    StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. },
                    StructuralTypeShape::ElementView {
                        access: Some(_), ..
                    },
                ) => (carrier, position, false, Some(16)),
                (
                    StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. },
                    borrowed,
                ) if borrowed.is_borrowed_byte_carrier() => (carrier, position, false, None),
                (StructuralPathSegment::Referent, _) => return None,
                (
                    StructuralPathSegment::AllElements
                    | StructuralPathSegment::Case(..)
                    | StructuralPathSegment::Field(..)
                    | StructuralPathSegment::FixedIndex(..)
                    | StructuralPathSegment::FixedRange { .. }
                    | StructuralPathSegment::RuntimeIndex { .. }
                    | StructuralPathSegment::RepresentationView { .. },
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(..)
                    | StructuralTypeShape::ByteSequence(..)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(..)
                    | StructuralTypeShape::TypeParameter,
                ) => continue,
            };
        let carrier_layout = shape(carrier, declarations)?;
        let descriptor_size = descriptor_size.unwrap_or(carrier_layout.byte_size);
        if carrier_layout != ValueShape::integer(descriptor_size, 8)
            || !scalar_access_within_storage(
                root,
                byte_offset,
                descriptor_size,
                &region_elements,
                declarations,
            )
        {
            return None;
        }
        let first_index = elements.len();
        elements.extend(region_elements);
        pointer_slots.push(PointerSlot {
            byte_offset,
            indices: first_index..elements.len(),
            scalar_descriptor,
        });
        root = next_root;
        segment_start = next_start;
    }
    Some(StorageProjectionRegions {
        root,
        segment_start,
        elements,
        uses_borrowed_backing: uses_borrowed_backing || !pointer_slots.is_empty(),
        pointer_slots,
        readable,
    })
}
