// Resolves and validates the backing source, byte offset, stride, extent, and
// representation layout when lowering an `EstablishElementView` operation.

use super::*;
use legalized_operations::structural_inputs::structural_reference_input::projected_collection;

pub(crate) fn source(
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    parameters: &[TargetStructuralParameter],
    backings: ElementViewBackings<'_>,
    source: &StructuralArgument,
    element: StructuralTypeId,
    region: terminal_psi::ElementViewRegion,
) -> Result<
    (
        StructuralTypeId,
        u32,
        Vec<target_operations::TargetStructuralRuntimeIndex>,
        target_operations::TargetViewExtent,
        u32,
        TargetStructuralArgumentSource,
    ),
    LoweringError,
> {
    let invalid = || {
        crate::target_lowering::scalar::descriptor_operands::refusal(
            function,
            &(
                source,
                element,
                region,
                function.structural_parameter(source.place),
                backings.homes.get(&source.place),
                backings.address_joins.contains(source.place),
            ),
        )
    };
    let (field_path, byte_window) = match source.path.last() {
        Some(StructuralPathSegment::FixedRange { start, end }) => {
            (&source.path[..source.path.len() - 1], Some((*start, *end)))
        }
        _ => (&source.path[..], None),
    };
    if !matches!(source.access, terminal_psi::reading_borrow_pair_pattern!()) {
        return Err(invalid());
    }
    let literal = if source.access == StructuralAccess::SharedBorrow
        && source.path.is_empty()
        && let Ok((identity, multiplicity, None)) =
            backings.view_declaration(function, source.place)
        && let Some(&(producer, _)) = backings.views.get(&source.place)
        && structural_types
            .get(identity)
            .is_some_and(|row| row.shape.is_shared_readable_byte_view())
    {
        Some((identity, multiplicity, producer))
    } else {
        None
    };
    let (root_structural_type, backing) =
        if let Some(semantic) = function.structural_parameter(source.place) {
            let parameter = parameters
                .iter()
                .find(|parameter| parameter.place == source.place)
                .ok_or_else(invalid)?;
            if parameter.structural_type != semantic.structural_type {
                return Err(invalid());
            }
            (
                semantic.structural_type,
                TargetStructuralArgumentSource::from(parameter.placement.clone()),
            )
        } else if let Some((identity, _, psi_operation)) = literal {
            (
                identity,
                TargetStructuralArgumentSource::EstablishedByteView { psi_operation },
            )
        } else if let Some(backing) = live_aggregate_backing(
            structural_types,
            backings.homes,
            source.place,
            field_path,
            source.access,
        ) {
            backing
        } else if let Some(backing) =
            activation_claim_backing(structural_types, backings.homes, source.place)
        {
            backing
        } else {
            backings
                .descriptor(function, structural_types, source)
                .or_else(|| backings.address(function, structural_types, source))
                .or_else(|| backings.live_view(function, structural_types, source))
                .ok_or_else(invalid)?
        };
    let (declared_root, multiplicity, access) = backings
        .homes
        .get(&source.place)
        .map(|home| (home.structural_type(), home.multiplicity(), home.access()))
        .or_else(|| {
            literal.map(|(identity, multiplicity, _)| {
                (identity, multiplicity, StructuralAccess::SharedBorrow)
            })
        })
        .or_else(|| {
            function.arrival_parameter(source.place).map(|parameter| {
                (
                    parameter.structural_type,
                    parameter.multiplicity,
                    parameter.access,
                )
            })
        })
        .or_else(|| {
            backings.view_declaration(function, source.place).ok().map(
                |(structural_type, multiplicity, _)| {
                    (structural_type, multiplicity, StructuralAccess::Owned)
                },
            )
        })
        .ok_or_else(invalid)?;
    if declared_root != root_structural_type
        || !terminal_semantics::descriptor_source_projection_accessible(
            structural_types.declarations(),
            root_structural_type,
            multiplicity,
            access,
            field_path,
            source.access,
        )
    {
        return Err(invalid());
    }
    let collection = projected_collection(
        root_structural_type,
        function.arrival_parameter(source.place),
        field_path,
        structural_types.projections(),
    )
    .ok_or_else(invalid)?;
    let indices = crate::target_lowering::control_flow::scalar_sources::runtime_indices(
        collection.elements,
        function,
        &backings.selectors,
        structural_types,
    )?;
    let collection_shape = collection.shape;
    let source_byte_offset = collection.offset;
    let geometry = terminal_semantics::element_view_shape_region_geometry(
        structural_types.declarations(),
        &collection_shape,
        element,
        region,
        source.access,
    )
    .ok_or_else(invalid)?;
    if region == terminal_psi::ElementViewRegion::WholeCollection
        && let StructuralTypeShape::FixedArray {
            element: original, ..
        } = &*collection_shape
        && *original != element
    {
        let relation = terminal_semantics::element_representation_relation(
            structural_types.declarations(),
            *original,
            element,
            source.access,
        )
        .ok_or_else(invalid)?;
        for (identity, layout) in [
            (*original, &relation.source_layout),
            (element, &relation.target_layout),
        ] {
            let shape = crate::target_lowering::structural_layout::structural_shape(
                identity,
                structural_types,
            )?;
            if u64::from(shape.byte_size) != layout.size
                || u64::from(shape.alignment) != layout.alignment
                || layout.leaves.iter().any(|leaf| {
                    scalar_leaf_offset(structural_types, identity, &leaf.path, leaf.scalar_type)
                        .map(u64::from)
                        != Some(leaf.offset)
                })
            {
                return Err(invalid());
            }
        }
    }
    let mut representation_source_stride = None;
    let (extent_kind, storage, representation) = match geometry {
        terminal_semantics::ElementViewRegionGeometry::WholeCollection(collection_backing) => {
            if let Some(owned) = collection.owned_sequence {
                (
                    terminal_semantics::CollectionExtent::LiveLength {
                        capacity: owned.capacity,
                    },
                    terminal_semantics::CollectionStorage::Inline,
                    None,
                )
            } else {
                (collection_backing.extent, collection_backing.storage, None)
            }
        }
        terminal_semantics::ElementViewRegionGeometry::WholeRepresentation {
            backing,
            source: source_layout,
            target: target_layout,
        } => {
            let original = match &*collection_shape {
                StructuralTypeShape::FixedArray { element, .. }
                | StructuralTypeShape::ElementView { element, .. } => *element,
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
                | StructuralTypeShape::TypeParameter => return Err(invalid()),
            };
            if collection.owned_sequence.is_some()
                || byte_window.is_some()
                || source.access != StructuralAccess::SharedBorrow
                || target_layout.size == 0
                || source_layout.size == 0
                || source_layout.size % target_layout.size != 0
                || source_layout.alignment < target_layout.alignment
                || matches!(
                    backing.extent,
                    terminal_semantics::CollectionExtent::LiveLength { .. }
                )
            {
                return Err(invalid());
            }
            let source_shape = crate::target_lowering::structural_layout::structural_shape(
                original,
                structural_types,
            )?;
            if u64::from(source_shape.byte_size) != source_layout.size
                || u64::from(source_shape.alignment) != source_layout.alignment
                || source_layout.leaves.iter().any(|leaf| {
                    scalar_leaf_offset(structural_types, original, &leaf.path, leaf.scalar_type)
                        .map(u64::from)
                        != Some(leaf.offset)
                })
                || matches!(backing.extent,
            terminal_semantics::CollectionExtent::Fixed(count)
                if count.checked_mul(source_layout.size / target_layout.size).is_none())
            {
                return Err(invalid());
            }
            representation_source_stride = Some(source_layout.size);
            (backing.extent, backing.storage, Some(target_layout))
        }
        terminal_semantics::ElementViewRegionGeometry::RepresentationBytes {
            byte_extent,
            element: layout,
        } => {
            if byte_window.is_some() {
                return Err(invalid());
            }
            let storage = if matches!(&*collection_shape, StructuralTypeShape::ByteSequence(_)) {
                terminal_semantics::CollectionStorage::Borrowed
            } else {
                terminal_semantics::CollectionStorage::Inline
            };
            (
                terminal_semantics::CollectionExtent::Fixed(byte_extent),
                storage,
                Some(layout),
            )
        }
    };
    let element_shape =
        crate::target_lowering::structural_layout::structural_shape(element, structural_types)?;
    let element_stride = crate::target_lowering::structural_layout::checked_align_up_u32(
        element_shape.byte_size,
        u32::from(element_shape.alignment),
    )
    .ok_or_else(invalid)?;
    let live_length_header = collection
        .owned_sequence
        .map_or(8, |owned| owned.elements_offset);
    if element_stride == 0
        || collection
            .owned_sequence
            .is_some_and(|owned| owned.stride != element_stride)
        || match storage {
            terminal_semantics::CollectionStorage::Inline => {
                (if let Some(source_stride) = representation_source_stride {
                    match extent_kind {
                        terminal_semantics::CollectionExtent::Fixed(length) => {
                            source_stride.checked_mul(length)
                        }
                        terminal_semantics::CollectionExtent::Parameter { .. }
                        | terminal_semantics::CollectionExtent::Application(_)
                        | terminal_semantics::CollectionExtent::LiveLength { .. }
                        | terminal_semantics::CollectionExtent::StoredLength => None,
                    }
                } else if representation.is_some() {
                    match extent_kind {
                        terminal_semantics::CollectionExtent::Fixed(length) => Some(length),
                        terminal_semantics::CollectionExtent::Parameter { .. }
                        | terminal_semantics::CollectionExtent::Application(_)
                        | terminal_semantics::CollectionExtent::LiveLength { .. }
                        | terminal_semantics::CollectionExtent::StoredLength => None,
                    }
                } else {
                    match extent_kind {
                        terminal_semantics::CollectionExtent::Fixed(length) => {
                            u64::from(element_stride).checked_mul(length)
                        }
                        terminal_semantics::CollectionExtent::LiveLength { capacity } => {
                            u64::from(element_stride)
                                .checked_mul(capacity)
                                .and_then(|span| span.checked_add(u64::from(live_length_header)))
                        }
                        terminal_semantics::CollectionExtent::StoredLength
                        | terminal_semantics::CollectionExtent::Parameter { .. }
                        | terminal_semantics::CollectionExtent::Application(_) => None,
                    }
                }) != Some(u64::from(collection.byte_size))
            }
            terminal_semantics::CollectionStorage::Borrowed => {
                let carrier_size = match extent_kind {
                    terminal_semantics::CollectionExtent::StoredLength => 16,
                    terminal_semantics::CollectionExtent::Fixed(_) => 8,
                    terminal_semantics::CollectionExtent::Parameter { .. }
                    | terminal_semantics::CollectionExtent::Application(_)
                    | terminal_semantics::CollectionExtent::LiveLength { .. } => {
                        return Err(invalid());
                    }
                };
                collection.byte_size != carrier_size || byte_window.is_some()
            }
        }
    {
        return Err(invalid());
    }
    if let Some(layout) = representation
        && (layout.size != u64::from(element_stride)
            || layout.alignment != u64::from(element_shape.alignment)
            || layout.leaves.iter().any(|leaf| {
                scalar_leaf_offset(structural_types, element, &leaf.path, leaf.scalar_type)
                    .map(u64::from)
                    != Some(leaf.offset)
            }))
    {
        return Err(invalid());
    }
    let (window_offset, extent) = match (byte_window, extent_kind) {
        (Some((start, end)), terminal_semantics::CollectionExtent::Fixed(length))
            if start <= end && end <= length =>
        {
            (
                u32::try_from(
                    start
                        .checked_mul(u64::from(element_stride))
                        .ok_or_else(invalid)?,
                )
                .map_err(|_| invalid())?,
                target_operations::TargetViewExtent::Fixed(end - start),
            )
        }
        (Some(_), _) => return Err(invalid()),
        (None, terminal_semantics::CollectionExtent::Fixed(length)) => {
            (0, target_operations::TargetViewExtent::Fixed(length))
        }
        (None, terminal_semantics::CollectionExtent::LiveLength { .. }) => (
            live_length_header,
            target_operations::TargetViewExtent::LiveLength,
        ),
        (
            None,
            terminal_semantics::CollectionExtent::Parameter { .. }
            | terminal_semantics::CollectionExtent::Application(_),
        ) => {
            return Err(invalid());
        }
        (None, terminal_semantics::CollectionExtent::StoredLength) => {
            (0, target_operations::TargetViewExtent::StoredLength)
        }
    };
    let source_byte_offset = source_byte_offset
        .checked_add(window_offset)
        .ok_or_else(invalid)?;
    Ok((
        root_structural_type,
        source_byte_offset,
        indices,
        extent,
        element_stride,
        backing,
    ))
}
