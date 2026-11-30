use crate::native_geometry::NativeGeometry;
use calling_conventions::{IndirectPointerLocation, ValueLocation, ValuePlacement, ValueShape};
use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    StructuralFieldType, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
    structural_case_position,
};

fn find_structural_type<'a>(
    declarations: &NativeGeometry<'a>,
    root: StructuralTypeId,
) -> Option<&'a StructuralTypeDeclaration> {
    declarations.declaration(root).ok()
}

pub fn scalar_storage_type(
    root: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<ScalarType> {
    declarations.scalar_storage_type(root)
}

pub fn scalar_reference_export_width(
    selected: StructuralTypeId,
    access: terminal_psi::StructuralAccess,
    declarations: &NativeGeometry<'_>,
) -> Option<u32> {
    let scalar = scalar_storage_type(selected, declarations)?;
    terminal_semantics::reference_storage_export_byte_width(scalar, access).map(u32::from)
}

pub fn stack_pointer_offset(placement: &ValuePlacement) -> Option<u32> {
    match placement.locations.as_slice() {
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                byte_size: 8,
                alignment: 8,
            },
        ] => Some(*stack_byte_offset),
        [
            ValueLocation::Indirect {
                pointer:
                    IndirectPointerLocation::Stack {
                        stack_byte_offset,
                        alignment: 8,
                    },
                copy_stack_byte_offset: None,
                byte_size,
                alignment,
            },
        ] if *byte_size == placement.shape.byte_size && *alignment == placement.shape.alignment => {
            Some(*stack_byte_offset)
        }
        _ => None,
    }
}

pub fn align(value: u32, alignment: u16) -> Option<u32> {
    let alignment = u32::from(alignment);
    Some(value.checked_add(alignment.checked_sub(1)?)? / alignment * alignment)
}

pub fn scalar_shape(scalar: impl Into<ScalarType>) -> Option<ValueShape> {
    calling_conventions::terminal_layout::register_storage_shape(scalar)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RuntimeElement {
    pub index: semantic_vocabulary::ValueId,
    pub obligation: semantic_vocabulary::ObligationId,
    pub stride: u32,
    pub extent: Option<u64>,
}

pub fn runtime_indices_match(
    indices: &[crate::LegalizedRuntimeIndexOperand],
    elements: &[RuntimeElement],
) -> bool {
    indices.len() == elements.len()
        && indices.iter().zip(elements).all(|(index, element)| {
            index.operand.value == element.index
                && index.obligation == element.obligation
                && index.stride == element.stride
                && index.extent == element.extent
        })
}

enum RuntimeReach {
    Empty,
    Last(u64),
}

fn runtime_reach(elements: &[RuntimeElement]) -> Option<RuntimeReach> {
    if elements.iter().any(|element| element.extent == Some(0)) {
        return Some(RuntimeReach::Empty);
    }
    elements
        .iter()
        .try_fold(0u64, |reach, element| {
            reach.checked_add(
                u64::from(element.stride).checked_mul(element.extent?.checked_sub(1)?)?,
            )
        })
        .map(RuntimeReach::Last)
}

fn runtime_span_within_storage(
    offset: u64,
    bytes: u64,
    elements: &[RuntimeElement],
    storage_bytes: u64,
) -> bool {
    match runtime_reach(elements) {
        Some(RuntimeReach::Empty) => true,
        Some(RuntimeReach::Last(reach)) => offset
            .checked_add(reach)
            .and_then(|end| end.checked_add(bytes))
            .is_some_and(|end| end <= storage_bytes),
        None => false,
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct PointerSlot {
    pub byte_offset: u32,
    pub indices: std::ops::Range<usize>,
    pub scalar_descriptor: bool,
}

pub struct ReferenceSourceGeometry<Endpoint = StructuralTypeId> {
    pub region_root: StructuralTypeId,
    pub uses_borrowed_backing: bool,
    pub readable: bool,
    pub selected: Endpoint,
    pub byte_offset: u32,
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
    if !geometry.readable
        || !matches!(
            find_structural_type(declarations, geometry.selected)?.shape,
            StructuralTypeShape::ElementView { .. }
        )
    {
        return None;
    }
    geometry.byte_offset = geometry.byte_offset.checked_add(
        calling_conventions::terminal_layout::element_view_length_at(
            &find_structural_type(declarations, geometry.selected)?.shape,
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

fn projection_at<Endpoint>(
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
            uses_borrowed_backing: false,
            readable: true,
            selected: direct(root)?,
            byte_offset: 0,
            pointer_slots: Vec::new(),
            elements: Vec::new(),
        });
    }
    let first = calling_conventions::terminal_layout::borrowed_element_index(
        shape(element, declarations)?,
        path,
    )?;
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
    }
    if let Some((index, obligation, stride)) = first.selector {
        geometry.elements.insert(
            0,
            RuntimeElement {
                index,
                obligation,
                stride,
                extent: None,
            },
        );
    }
    geometry.pointer_slots.insert(
        0,
        PointerSlot {
            byte_offset: 0,
            indices: 0..0,
            scalar_descriptor: false,
        },
    );
    geometry.uses_borrowed_backing = true;
    Some(geometry)
}

fn borrowed_slice_element(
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
        let field = terminal_semantics::runtime_structural_field(declarations.iter(), root, path)?;
        if field.inline_carrier.is_some() {
            let carrier =
                terminal_semantics::inline_carrier_declaration(declarations.iter(), field)?;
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
    reference_source_geometry_with_leaf_type(
        root,
        path,
        declarations,
        StructuralFieldType::canonical_leaf_type,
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
    let expected = declarations.iter().find(|row| row.id == expected)?;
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

fn reference_geometry<Endpoint>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
    endpoint: impl Fn(
        StructuralTypeId,
        &[StructuralPathSegment],
    ) -> Option<(Endpoint, u32, Vec<RuntimeElement>)>,
) -> Option<ReferenceSourceGeometry<Endpoint>> {
    let regions = storage_projection_regions(root, path, declarations)?;
    let (selected, byte_offset, leaf_elements) =
        endpoint(regions.root, &path[regions.segment_start..])?;
    let mut elements = regions.elements;
    elements.extend(leaf_elements);
    Some(ReferenceSourceGeometry {
        region_root: regions.root,
        uses_borrowed_backing: regions.uses_borrowed_backing,
        readable: regions.readable,
        selected,
        byte_offset,
        pointer_slots: regions.pointer_slots,
        elements,
    })
}

struct StorageProjectionRegions {
    root: StructuralTypeId,
    segment_start: usize,
    elements: Vec<RuntimeElement>,
    pointer_slots: Vec<PointerSlot>,
    readable: bool,
    uses_borrowed_backing: bool,
}

fn storage_projection_regions(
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
                        if scalar_descriptor
                            || declarations.storage_inputs().is_package_witness(*referent)
                        {
                            runtime_abi::ScalarReferenceLayout::NATIVE.byte_size
                        } else {
                            8
                        },
                    )
                }
                (
                    StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. },
                    StructuralTypeShape::ElementView {
                        access: Some(_), ..
                    },
                ) => (carrier, position, false, 16),
                (
                    StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. },
                    borrowed,
                ) if borrowed.is_borrowed_byte_carrier() => (
                    carrier,
                    position,
                    false,
                    shape(carrier, declarations)?.byte_size,
                ),
                (StructuralPathSegment::Referent, _) => return None,
                _ => continue,
            };
        if shape(carrier, declarations)? != ValueShape::integer(descriptor_size, 8)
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

pub struct PrimitiveAccessGeometry {
    pub byte_offset: u32,
    pub byte_size: u32,
    pub elements: Vec<RuntimeElement>,
    pub pointer_slots: Vec<PointerSlot>,
    pub uses_borrowed_backing: bool,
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
    if !regions.readable || !regions.elements.is_empty() {
        return None;
    }
    let suffix = &path[regions.segment_start..];
    let (byte_offset, byte_size, elements) =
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
            if !matches!(find_structural_type(declarations, selected)?.shape,
            StructuralTypeShape::AtomicCell(cell) if cell.scalar_type() == scalar)
            {
                return None;
            }
            (offset, shape(selected, declarations)?.byte_size, elements)
        };
    if !elements.is_empty() {
        return None;
    }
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
    let owns_claims = matches!(destination,
        operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedResult { result, .. }
            if !result.qualification_establishments.is_empty() || !result.claims.is_empty());
    if !terminal_semantics::primitive_store_preserves_custody(
        destination.multiplicity(),
        owns_claims,
        path,
    ) {
        return None;
    }
    match destination {
        operation_operands::structural_stores::StructuralScalarStoreDestination::Parameter(parameter) => {
            if !matches!(
                parameter.access,
                terminal_psi::StructuralAccess::Owned
                    | terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            ) {
                return None;
            }
        }
        operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedResult { .. } => {}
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

fn primitive_access_geometry(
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
    let mut roots = declarations
        .iter()
        .filter(|declaration| declaration.id == root);
    roots.next()?;
    if roots.next().is_some() {
        return None;
    }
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
            _ => None,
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
    let mut matches = declarations
        .iter()
        .filter(|declaration| declaration.id == leaf);
    let declaration = matches.next()?;
    if matches.next().is_some() || declaration.shape != StructuralTypeShape::PrimitiveScalar(scalar)
    {
        return None;
    }
    let bytes = scalar_shape(scalar)?.byte_size;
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
            _ => return None,
        }
    }
    None
}

pub fn borrowed_byte_view_presentation(
    source: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    view_type: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<(u32, Option<u64>, Option<u32>)> {
    if !declarations.iter().any(|declaration| {
        declaration.id == view_type
            && matches!(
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
        declarations.iter(),
        source,
        argument,
        &destination,
    )?;
    let (backing, offset) = project(source.structural_type, window.backing_path, declarations)?;
    if terminal_semantics::borrowed_referent_presentation(declarations.iter(), backing, view_type)
        == Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
    {
        return None;
    }
    let root = shape(source.structural_type, declarations)?;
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

pub mod collection_views;
pub use collection_views::{
    collection_view_geometry, collection_view_region_geometry, projected_collection,
    whole_representation_length_scale,
};

pub struct BoundedByteViewGeometry {
    pub offset: u32,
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
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        additional_input_qualifications: Vec::new(),
    };
    let capacity = terminal_semantics::shared_boundary_buffer_capacity(
        declarations.iter(),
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
        || !declarations.iter().any(|declaration| {
            declaration.id == view_type
                && if owned {
                    declaration.shape.is_bounded_owned_byte_sequence()
                } else {
                    declaration.shape.is_borrowed_byte_carrier()
                }
        })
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
        || (owned && find_structural_type(declarations, view_type)?.shape != *selected)
    {
        return None;
    }
    (u64::from(field_offset)
        .checked_add(8)?
        .checked_add(capacity)?
        <= u64::from(shape(source.structural_type, declarations)?.byte_size))
    .then_some((field_offset, capacity))
}

pub fn projected_scalar_codec_at(
    root: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<runtime_abi::ScalarStorageCodec> {
    if let Some(element) = borrowed_slice_element(root, formal, declarations) {
        let selected = calling_conventions::terminal_layout::borrowed_element_index(
            shape(element, declarations)?,
            path,
        )?;
        return projected_scalar_codec(element, selected.remaining, declarations);
    }
    projected_scalar_codec(root, path, declarations)
}

pub fn projected_scalar_codec(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<runtime_abi::ScalarStorageCodec> {
    let (root, path) = referent_projection(root, path, declarations)?;
    if let Some((StructuralPathSegment::Field(_), prefix)) = path.split_last() {
        let field = terminal_semantics::runtime_structural_field(declarations.iter(), root, path)?;
        return scalar_field_codec(root, prefix, field.id, declarations);
    }
    let (storage, _, _) = runtime_storage_projection(root, path, declarations)?;
    let scalar = match &*storage {
        StructuralFieldType::Scalar(scalar) => *scalar,
        StructuralFieldType::Structural(selected) => scalar_storage_type(*selected, declarations)?,
        field => scalar_storage_type(
            field
                .canonical_leaf_type()?
                .leaf_declaration(declarations.iter())?
                .id,
            declarations,
        )?,
    };
    runtime_abi::ScalarStorageCodec::from_scalar(scalar)
}

pub fn projected_scalar_fragments<'declarations>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &'declarations NativeGeometry<'_>,
) -> Option<&'declarations semantic_vocabulary::AuthoredBitFragments> {
    let (root, path) = referent_projection(root, path, declarations)?;
    let (StructuralPathSegment::Field(_), prefix) = path.split_last()? else {
        return None;
    };
    let field = terminal_semantics::runtime_structural_field(declarations.iter(), root, path)?;
    scalar_field_fragments(root, prefix, field.id, declarations)
}

fn referent_projection<'path>(
    root: StructuralTypeId,
    path: &'path [StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, &'path [StructuralPathSegment])> {
    let regions = storage_projection_regions(root, path, declarations)?;
    Some((regions.root, &path[regions.segment_start..]))
}

pub fn scalar_field_codec(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    declarations: &NativeGeometry<'_>,
) -> Option<runtime_abi::ScalarStorageCodec> {
    let field = scalar_field_declaration(root, path, field, declarations)?;
    if matches!(
        field.storage.as_ref(),
        Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(_))
    ) {
        return None;
    }
    runtime_abi::ScalarStorageCodec::from_scalar(
        field
            .storage
            .as_ref()
            .and_then(|storage| storage.stored_scalar())
            .or_else(|| field.field_type.scalar_type())?,
    )
}

pub fn scalar_field_fragments<'declarations>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    declarations: &'declarations NativeGeometry<'_>,
) -> Option<&'declarations semantic_vocabulary::AuthoredBitFragments> {
    let field = scalar_field_declaration(root, path, field, declarations)?;
    if matches!(
        field.field_type,
        StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
    ) {
        return None;
    }
    let semantic_vocabulary::AuthoredFieldStorage::Fragmented(fragments) =
        field.storage.as_ref()?
    else {
        return None;
    };
    Some(fragments)
}

fn scalar_field_declaration<'declarations>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    declarations: &'declarations NativeGeometry<'_>,
) -> Option<&'declarations terminal_psi::StructuralFieldDeclaration> {
    let (root, path) = referent_projection(root, path, declarations)?;
    terminal_semantics::projected_field_declaration(declarations.iter(), root, path, field)
}

pub fn field_shape(
    field: &StructuralFieldType,
    declarations: &NativeGeometry<'_>,
    owner: StructuralTypeId,
) -> Option<ValueShape> {
    declarations.field_shape(field, owner).ok()
}

pub fn field_storage_shape(
    field: &terminal_psi::StructuralFieldDeclaration,
    declarations: &NativeGeometry<'_>,
    owner: StructuralTypeId,
) -> Option<ValueShape> {
    declarations.field_storage_shape(field, owner).ok()
}

pub fn case_projection(
    root: StructuralTypeId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceSourceGeometry> {
    let endpoint = terminal_semantics::canonical_case_leaf_type(declarations.iter(), root, path)?;
    let storage_path =
        terminal_semantics::canonical_structural_storage_path(declarations.iter(), root, path)?;
    let geometry = leaf_copy_geometry(root, None, &storage_path, endpoint, declarations)?;
    (geometry.selected == endpoint
        && geometry.readable
        && geometry.elements.is_empty()
        && geometry
            .pointer_slots
            .iter()
            .all(|slot| !slot.scalar_descriptor))
    .then_some(geometry)
}

pub fn case_layout(
    root: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<calling_conventions::ConventionalSumLayout> {
    declarations.sum_layout(root).ok()
}

pub struct ReferenceProjection {
    pub selected: StructuralTypeId,
    pub pointer_slots: Vec<PointerSlot>,
    pub elements: Vec<RuntimeElement>,
    pub referent_offset: u32,
    pub scalar_descriptor: bool,
}

pub fn reference_projection(
    mut root: StructuralTypeId,
    mut path: &[StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
    expected: Option<StructuralTypeId>,
    declarations: &NativeGeometry<'_>,
) -> Option<ReferenceProjection> {
    use terminal_psi::StructuralAccess;
    if access == StructuralAccess::Owned {
        return None;
    }
    let initial_root = root;
    let initial_path = path;
    while let Some(crossing) = path
        .iter()
        .position(|segment| *segment == StructuralPathSegment::Referent)
    {
        let (carrier, _, _) = runtime_projection(root, &path[..crossing], declarations)?;
        let StructuralTypeShape::Reference {
            referent,
            access: granted,
        } = find_structural_type(declarations, carrier)?.shape
        else {
            return None;
        };
        if !(granted == access
            || granted == StructuralAccess::MutableBorrow
                && matches!(
                    access,
                    StructuralAccess::SharedBorrow | StructuralAccess::WriteOnlyBorrow
                ))
        {
            return None;
        }
        if granted == StructuralAccess::WriteOnlyBorrow
            && path[crossing + 1..].contains(&StructuralPathSegment::Referent)
        {
            return None;
        }
        root = referent;
        path = &path[crossing + 1..];
    }
    let expected = expected.and_then(|identity| find_structural_type(declarations, identity));
    let geometry = reference_geometry(initial_root, initial_path, declarations, |root, path| {
        // The address of a whole opaque referent crosses the ABI without
        // assigning any size or field offsets to its hidden representation.
        if path.is_empty()
            && expected.is_some_and(|expected| expected.id == root)
            && matches!(
                find_structural_type(declarations, root)?.shape,
                StructuralTypeShape::Opaque
            )
        {
            return Some((root, 0, Vec::new()));
        }
        runtime_projection_with_leaf_type(
            root,
            path,
            declarations,
            borrowed_leaf_type(access, expected),
        )
    })?;
    let scalar_descriptor = geometry.pointer_slots.last()?.scalar_descriptor;
    Some(ReferenceProjection {
        selected: geometry.selected,
        pointer_slots: geometry.pointer_slots,
        elements: geometry.elements,
        referent_offset: geometry.byte_offset,
        scalar_descriptor,
    })
}

pub fn project(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, u32)> {
    project_with_leaf_type(
        root,
        path,
        declarations,
        StructuralFieldType::canonical_leaf_type,
    )
}

fn borrowed_leaf_type(
    access: terminal_psi::StructuralAccess,
    expected: Option<&StructuralTypeDeclaration>,
) -> impl Fn(&StructuralFieldType) -> Option<StructuralFieldType> + Copy + '_ {
    move |field| {
        if let Some(expected) = expected
            && let Some(
                carrier @ (terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(granted),
                }
                | terminal_psi::ByteSequenceCarrier::BoundedView {
                    access: Some(granted),
                    ..
                }),
            ) = field.byte_sequence_carrier()
        {
            return terminal_semantics::descriptor_reborrow_shapes_match(
                &StructuralTypeShape::ByteSequence(carrier),
                granted,
                None,
                &expected.shape,
                access,
            )
            .then_some(StructuralFieldType::Structural(expected.id));
        }
        terminal_semantics::borrowed_field_presentation(field, access, expected)
    }
}

pub fn leaf_copy_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    expected: StructuralTypeId,
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, u32)> {
    let expected = declarations.iter().find(|row| row.id == expected)?;
    project_with_leaf_type(root, path, declarations, |field| {
        field.leaf_copy_type(Some(expected))
    })
}

fn project_with_leaf_type(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
    leaf_type: impl Fn(&StructuralFieldType) -> Option<StructuralFieldType> + Copy,
) -> Option<(StructuralTypeId, u32)> {
    project_inner(
        root,
        path.iter().map(Projection::from),
        declarations,
        leaf_type,
    )
    .and_then(|(selected, offset, elements)| elements.is_empty().then_some((selected, offset)))
}

enum Projection {
    Case(semantic_vocabulary::StructuralCaseId),
    FieldName(terminal_psi::TerminalIdentityIndex),
    FixedIndex(u64),
    RuntimeIndex(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ObligationId,
    ),
    Unsupported,
}

impl From<&StructuralPathSegment> for Projection {
    fn from(segment: &StructuralPathSegment) -> Self {
        match segment {
            StructuralPathSegment::Field(name) => Self::FieldName(*name),
            StructuralPathSegment::Case(case) => Self::Case(*case),
            StructuralPathSegment::FixedIndex(position) => Self::FixedIndex(*position),
            StructuralPathSegment::RuntimeIndex { index, obligation } => {
                Self::RuntimeIndex(*index, *obligation)
            }
            _ => Self::Unsupported,
        }
    }
}

pub fn collection_projection<'types>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'types>,
) -> Option<(
    std::borrow::Cow<'types, StructuralTypeShape>,
    u32,
    Vec<RuntimeElement>,
)> {
    let (storage, offset, elements) =
        project_storage(root, path.iter().map(Projection::from), declarations)?;
    Some((collection_shape(&storage, declarations)?, offset, elements))
}

fn collection_shape<'types>(
    storage: &StructuralFieldType,
    declarations: &NativeGeometry<'types>,
) -> Option<std::borrow::Cow<'types, StructuralTypeShape>> {
    match storage {
        StructuralFieldType::Structural(identity) => Some(std::borrow::Cow::Borrowed(
            &find_structural_type(declarations, *identity)?.shape,
        )),
        field => Some(std::borrow::Cow::Owned(StructuralTypeShape::ByteSequence(
            field.byte_sequence_carrier()?,
        ))),
    }
}

pub fn runtime_projection_elements(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<Vec<RuntimeElement>> {
    let regions = storage_projection_regions(root, path, declarations)?;
    let (_, _, leaf_elements) =
        runtime_storage_projection(regions.root, &path[regions.segment_start..], declarations)?;
    let mut elements = regions.elements;
    elements.extend(leaf_elements);
    Some(elements)
}

fn project_inner(
    root: StructuralTypeId,
    path: impl Iterator<Item = Projection>,
    declarations: &NativeGeometry<'_>,
    leaf_type: impl Fn(&StructuralFieldType) -> Option<StructuralFieldType> + Copy,
) -> Option<(StructuralTypeId, u32, Vec<RuntimeElement>)> {
    let (storage, offset, elements) = project_storage(root, path, declarations)?;
    let identity = match &*storage {
        StructuralFieldType::Structural(identity) => *identity,
        field => match leaf_type(field)? {
            StructuralFieldType::Structural(identity) => identity,
            field => field.leaf_declaration(declarations.iter())?.id,
        },
    };
    Some((identity, offset, elements))
}

fn project_storage<'types>(
    root: StructuralTypeId,
    path: impl Iterator<Item = Projection>,
    declarations: &NativeGeometry<'types>,
) -> Option<(
    std::borrow::Cow<'types, StructuralFieldType>,
    u32,
    Vec<RuntimeElement>,
)> {
    use std::borrow::Cow;
    let mut storage: Cow<'_, StructuralFieldType> =
        Cow::Owned(StructuralFieldType::Structural(root));
    let mut offset = 0_u32;
    let mut elements = Vec::new();
    let mut repeated_stride = None;
    shape(root, declarations)?;
    let mut path = path;
    while let Some(segment) = path.next() {
        let carrier = storage.as_structural()?;
        let declaration = find_structural_type(declarations, carrier)?;
        match (segment, &declaration.shape) {
            (
                Projection::Case(case),
                StructuralTypeShape::Sum { cases } | StructuralTypeShape::Mixed { cases, .. },
            ) => {
                let case_position = structural_case_position(cases, case)?;
                let Projection::FieldName(identity) = path.next()? else {
                    return None;
                };
                let (field_position, field) =
                    terminal_psi::live_field_entry(&cases[case_position].fields, identity)?;
                let layout = case_layout(carrier, declarations)?;
                offset = offset.checked_add(
                    layout
                        .cases
                        .get(case_position)?
                        .fields
                        .get(field_position)?
                        .byte_offset,
                )?;
                storage = Cow::Borrowed(&field.field_type);
                repeated_stride = field
                    .storage
                    .as_ref()
                    .and_then(semantic_vocabulary::AuthoredFieldStorage::element_stride);
            }
            (selection @ (Projection::FixedIndex(_) | Projection::RuntimeIndex(..)), array) => {
                let (element, extent) = match array {
                    StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    } => (*element, Some(*length)),
                    StructuralTypeShape::ElementView { element, access } => {
                        if access.is_none() {
                            let layout = declarations.owned_sequence(carrier).ok()?;
                            offset = offset.checked_add(layout.elements_offset)?;
                            (*element, Some(layout.capacity))
                        } else {
                            (*element, None)
                        }
                    }
                    _ => return None,
                };
                let element_shape = shape(element, declarations)?;
                let stride = match repeated_stride.take() {
                    Some(stride) => u32::try_from(stride).ok()?,
                    None => align(element_shape.byte_size, element_shape.alignment)?,
                };
                match selection {
                    Projection::FixedIndex(position) => {
                        if extent.is_some_and(|length| position >= length) {
                            return None;
                        }
                        offset = offset.checked_add(
                            u32::try_from(u64::from(stride).checked_mul(position)?).ok()?,
                        )?;
                    }
                    Projection::RuntimeIndex(index, obligation) => elements.push(RuntimeElement {
                        index,
                        obligation,
                        stride,
                        extent,
                    }),
                    _ => return None,
                }
                storage = Cow::Owned(StructuralFieldType::Structural(element));
            }
            (Projection::FieldName(name), StructuralTypeShape::Mixed { fields, .. }) => {
                let (position, field) = terminal_psi::live_field_entry(fields, name)?;
                let field_offset = case_layout(carrier, declarations)?
                    .common_fields
                    .get(position)?
                    .byte_offset;
                storage = Cow::Borrowed(&field.field_type);
                offset = offset.checked_add(field_offset)?;
                repeated_stride = field
                    .storage
                    .as_ref()
                    .and_then(semantic_vocabulary::AuthoredFieldStorage::element_stride);
            }
            (Projection::FieldName(name), StructuralTypeShape::Record { fields, .. }) => {
                let mut field_offset = 0;
                let mut found = None;
                for field in fields.iter().filter(|field| {
                    !field.relevance.is_erased()
                        && !matches!(field.field_type, StructuralFieldType::Erased { .. })
                }) {
                    if field.storage.is_some() && field.identity != name {
                        continue;
                    }
                    let placement = declarations
                        .field_placement(field, carrier, field_offset)
                        .ok()?;
                    let layout = placement.shape;
                    field_offset = placement.byte_offset;
                    if field.identity == name {
                        found = Some((
                            &field.field_type,
                            field_offset,
                            field.storage.as_ref().and_then(
                                semantic_vocabulary::AuthoredFieldStorage::element_stride,
                            ),
                        ));
                        break;
                    }
                    field_offset = field_offset.checked_add(layout.byte_size)?;
                }
                let (nested, field_offset, stride) = found?;
                storage = Cow::Borrowed(nested);
                offset = offset.checked_add(field_offset)?;
                repeated_stride = stride;
            }
            _ => return None,
        }
    }
    Some((storage, offset, elements))
}

pub fn runtime_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, u32, Vec<RuntimeElement>)> {
    runtime_projection_with_leaf_type(
        root,
        path,
        declarations,
        StructuralFieldType::canonical_leaf_type,
    )
}

pub fn runtime_borrowed_projection(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
    expected: Option<StructuralTypeId>,
    declarations: &NativeGeometry<'_>,
) -> Option<(StructuralTypeId, u32, Vec<RuntimeElement>)> {
    let expected = expected.and_then(|expected| find_structural_type(declarations, expected));
    let geometry = reference_geometry(root, path, declarations, |root, path| {
        runtime_projection_with_leaf_type(
            root,
            path,
            declarations,
            borrowed_leaf_type(access, expected),
        )
    })?;
    let selected = expected
        .filter(|expected| {
            terminal_semantics::borrowed_referent_presentation(
                declarations.iter(),
                geometry.selected,
                expected.id,
            ) == Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
        })
        .map_or(geometry.selected, |expected| expected.id);
    Some((selected, geometry.byte_offset, geometry.elements))
}

fn runtime_projection_with_leaf_type(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'_>,
    leaf_type: impl Fn(&StructuralFieldType) -> Option<StructuralFieldType>,
) -> Option<(StructuralTypeId, u32, Vec<RuntimeElement>)> {
    let (storage, offset, elements) = runtime_storage_projection(root, path, declarations)?;
    let selected = match &*storage {
        StructuralFieldType::Structural(identity) => *identity,
        field => match leaf_type(field)? {
            StructuralFieldType::Structural(identity) => identity,
            field => field.leaf_declaration(declarations.iter())?.id,
        },
    };
    Some((selected, offset, elements))
}

fn runtime_storage_projection<'types>(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    declarations: &NativeGeometry<'types>,
) -> Option<(
    std::borrow::Cow<'types, StructuralFieldType>,
    u32,
    Vec<RuntimeElement>,
)> {
    if let Some((selector, prefix)) = path.split_last()
        && matches!(
            selector,
            StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. }
        )
        && collection_projection(root, prefix, declarations)
            .is_some_and(|(shape, _, _)| matches!(*shape, StructuralTypeShape::ByteSequence(_)))
    {
        let scalar =
            terminal_semantics::primitive_projection_type(declarations.iter(), root, path)?;
        let (offset, _, elements) = primitive_geometry(root, path, scalar, declarations)?;
        return Some((
            std::borrow::Cow::Owned(StructuralFieldType::Scalar(scalar)),
            offset,
            elements,
        ));
    }
    project_storage(root, path.iter().map(Projection::from), declarations)
}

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

fn inline_scalar_field_geometry(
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

fn scalar_field_geometry(
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    scalar: ScalarType,
    declarations: &NativeGeometry<'_>,
    observes_byte_length: bool,
) -> Option<(u32, u32, Vec<RuntimeElement>)> {
    let (carrier, carrier_offset, elements) = runtime_projection(root, path, declarations)?;
    if matches!(
        find_structural_type(declarations, carrier)?.shape,
        StructuralTypeShape::Mixed { .. }
    ) {
        if observes_byte_length {
            return None;
        }
        let (offset, bytes) = mixed_common_field_geometry(carrier, field, scalar, declarations)?;
        let offset = carrier_offset.checked_add(offset)?;
        return scalar_access_within_storage(root, offset, bytes, &elements, declarations)
            .then_some((offset, bytes, elements));
    }
    let StructuralTypeShape::Record { fields, .. } =
        &find_structural_type(declarations, carrier)?.shape
    else {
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
            let matches_type = match candidate.field_type {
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
                StructuralFieldType::Structural(child)
                    if find_structural_type(declarations, child).is_some_and(|declaration| {
                        matches!(
                            declaration.shape,
                            StructuralTypeShape::ElementView { .. }
                                | StructuralTypeShape::ByteSequence(
                                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                                        access: Some(terminal_psi::StructuralAccess::SharedBorrow,),
                                    },
                                )
                        )
                    }) =>
                {
                    length_word = match &find_structural_type(declarations, child)?.shape {
                        view @ StructuralTypeShape::ElementView { .. } => {
                            calling_conventions::terminal_layout::element_view_length_offset(view)?
                        }
                        StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
                        ) => 8,
                        _ => return None,
                    };
                    observes_byte_length
                        && matches!(scalar, ScalarType::Integer(integer)
                        if Ok(integer) == semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned, 64))
                }
                StructuralFieldType::Scalar(actual) | StructuralFieldType::Atomic(actual) => {
                    !observes_byte_length && actual == scalar
                }
                StructuralFieldType::IeeeFloat(format) => {
                    !observes_byte_length && ScalarType::IeeeFloat(format) == scalar
                }
                StructuralFieldType::BoundedInteger(bounds)
                | StructuralFieldType::AtomicBoundedInteger(bounds) => {
                    !observes_byte_length && ScalarType::Integer(bounds.integer_type()) == scalar
                }
                StructuralFieldType::RefinedScalar(ref refinement) => {
                    !observes_byte_length && refinement.carrier() == scalar
                }
                _ => false,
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
                scalar_shape(scalar)?.byte_size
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

fn scalar_access_within_storage(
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
        _ => Some(shape(structural_type, declarations)?),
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
    let StructuralTypeShape::Mixed { fields, .. } =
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
    let bytes = scalar_shape(scalar)?.byte_size;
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
    let (StructuralTypeShape::Sum { cases } | StructuralTypeShape::Mixed { cases, .. }) =
        &find_structural_type(declarations, sum)?.shape
    else {
        return None;
    };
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
    let bytes = scalar_shape(scalar)?.byte_size;
    let offset = sum_offset.checked_add(placed.byte_offset)?;
    (placed.shape.byte_size == bytes
        && u64::from(offset).checked_add(u64::from(bytes))? <= u64::from(root.byte_size))
    .then_some((offset, bytes))
}

pub struct ProjectedByteField {
    pub length_offset: u32,
    pub descriptor_offset: Option<u32>,
    pub capacity: Option<u64>,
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
        terminal_semantics::projected_field_declaration(declarations.iter(), root, path, field)?;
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
    let mut field_path = path.to_vec();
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
        declarations.iter(),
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
