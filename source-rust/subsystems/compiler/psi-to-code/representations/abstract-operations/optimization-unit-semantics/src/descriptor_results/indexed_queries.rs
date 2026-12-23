// Indexed counterparts of `terminal_semantics` helpers that otherwise scan the
// full `StructuralTypeDeclaration` slice or rebuild `StructuralTypeIndex` on
// every operation during `UnitFlowAdapter` construction.

use semantic_vocabulary::{BlockId, PlaceId, StructuralFieldId, StructuralTypeId};
use terminal_psi::{ByteSequenceCarrier, StructuralPathSegment, StructuralTypeShape};
use terminal_semantics::descriptor_lifetimes::{
    DescriptorFlowStep, DescriptorLocation, DescriptorPathSegment, StructuralTypeIndex,
};
use terminal_semantics::descriptor_results::{
    DescriptorContentsQuery, DescriptorContentsStep, DescriptorContentsTransfer,
    DescriptorSlotKind, UnknownContentsKind,
};
use terminal_semantics::{projected_field_declaration, runtime_structural_path_tip};

fn indexed_carrier_length(
    type_index: &StructuralTypeIndex<'_>,
    structural_type: StructuralTypeId,
) -> Option<u64> {
    let shape = &type_index.find(structural_type)?.shape;
    match shape {
        StructuralTypeShape::FixedArray { length, .. } => length.literal(),
        StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BoundedView { capacity, .. }
            | ByteSequenceCarrier::BoundedOwned { capacity },
        ) => Some(*capacity),
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. }) => None,
        StructuralTypeShape::Reference { referent, .. } => {
            indexed_carrier_length(type_index, *referent)
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => None,
    }
}

/// Exact indexed mirror of `terminal_semantics::descriptor_lifetimes::fixed_runtime_index_alternatives`.
/// Reuses one `StructuralTypeIndex` and one scratch path buffer instead of
/// scanning the full type catalog per element.
pub(super) fn fixed_runtime_index_alternatives_indexed(
    type_index: &StructuralTypeIndex<'_>,
    root: PlaceId,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<DescriptorLocation>> {
    let index_at = path
        .iter()
        .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))?;
    let suffix = &path[index_at + 1..];
    if suffix
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
    {
        return None;
    }
    let prefix = &path[..index_at];
    let prefix_location = type_index.descriptor_location(root, root_type, prefix, None)?;
    let prefix_type = type_index.descriptor_location_type(root_type, &prefix_location.path)?;
    let length = indexed_carrier_length(type_index, prefix_type)?;
    if length == 0 || length > 4096 {
        return None;
    }
    let crosses_reference = matches!(
        type_index.find(prefix_type)?.shape,
        StructuralTypeShape::Reference { .. }
    );
    let mut candidate =
        Vec::with_capacity(prefix.len() + usize::from(crosses_reference) + 1 + suffix.len());
    let mut alternatives = Vec::with_capacity(length as usize);
    for element_index in 0..length {
        candidate.clear();
        candidate.extend_from_slice(prefix);
        if crosses_reference {
            candidate.push(StructuralPathSegment::Referent);
        }
        candidate.push(StructuralPathSegment::FixedIndex(element_index));
        candidate.extend_from_slice(suffix);
        alternatives.push(type_index.descriptor_location(root, root_type, &candidate, None)?);
    }
    Some(alternatives)
}

fn step_may_match_address(step: &DescriptorContentsStep, segment: DescriptorPathSegment) -> bool {
    match step {
        DescriptorContentsStep::Address(left) => *left == segment,
        DescriptorContentsStep::Element { .. } => {
            matches!(segment, DescriptorPathSegment::FixedIndex(_))
        }
    }
}

fn transfer_selects_inline_slot(
    destination: &DescriptorContentsQuery,
    location: &DescriptorLocation,
) -> bool {
    if destination.root != location.root || destination.steps.len() != location.path.len() {
        return false;
    }
    let mut saw_selector = false;
    for (step, segment) in destination.steps.iter().zip(&location.path) {
        if !step_may_match_address(step, *segment) {
            return false;
        }
        if let DescriptorContentsStep::Element { selector, .. } = step {
            if selector.is_none() {
                return false;
            }
            saw_selector = true;
        }
    }
    saw_selector
}

/// Exact indexed mirror of `DescriptorSlotKind::overwritten_slots`.
/// Reuses `type_index` for field projection, inventory lookup, and resident
/// descriptor path resolution.
pub(super) fn overwritten_slots_indexed(
    slot_kind: DescriptorSlotKind,
    type_index: &StructuralTypeIndex<'_>,
    root: PlaceId,
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
    transfers: &[DescriptorContentsTransfer],
) -> Option<Vec<DescriptorLocation>> {
    let mut destination = path.to_vec();
    if let Some(field) = field {
        let declaration = projected_field_declaration(type_index, structural_type, path, field)?;
        destination.push(StructuralPathSegment::Field(declaration.identity));
    } else {
        runtime_structural_path_tip(type_index, structural_type, path)?;
    }
    let inventory = slot_kind.inventory_indexed(type_index, root, structural_type)?;
    if inventory
        .unknown_contents
        .iter()
        .any(|packet| packet.kind != UnknownContentsKind::Value)
    {
        return None;
    }
    let mut overwritten = Vec::new();
    for slot in inventory.slots.into_iter().chain(
        inventory
            .unknown_contents
            .into_iter()
            .map(|contents| contents.location),
    ) {
        let carrier = slot
            .path
            .strip_suffix(&[DescriptorPathSegment::UnknownContents])
            .unwrap_or(&slot.path);
        let resident = type_index.descriptor_path(structural_type, carrier)?;
        let mut overlaps = true;
        for (position, selected) in destination.iter().enumerate() {
            if matches!(selected, StructuralPathSegment::RepresentationView { .. }) {
                break;
            }
            if !resident.get(position).is_some_and(|stored| {
                stored == selected
                    || matches!(
                        (selected, stored),
                        (
                            StructuralPathSegment::RuntimeIndex { .. },
                            StructuralPathSegment::FixedIndex(_)
                        )
                    )
            }) {
                overlaps = false;
                break;
            }
        }
        if overlaps
            && !transfers
                .iter()
                .any(|transfer| transfer_selects_inline_slot(&transfer.destination, &slot))
        {
            overwritten.push(slot);
        }
    }
    Some(overwritten)
}

fn descriptor_address_tip_indexed(
    type_index: &StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Option<StructuralTypeId> {
    let mut tip = root_type;
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for segment in path {
        match segment {
            DescriptorPathSegment::Referent => {
                if case_fields.is_some() {
                    return None;
                }
                match type_index.find(tip)?.shape {
                    StructuralTypeShape::Reference { referent, .. } => tip = referent,
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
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
            DescriptorPathSegment::Case(case_id) => {
                if case_fields.is_some() {
                    return None;
                }
                let declaration = type_index.find(tip)?;
                let cases = declaration.shape.sum_cases()?;
                let selected = cases.iter().find(|case| case.id == *case_id)?;
                case_fields = Some(selected.fields.as_slice());
            }
            DescriptorPathSegment::Field(field_id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &type_index.find(tip)?.shape {
                        StructuralTypeShape::Record { fields, .. }
                        | StructuralTypeShape::Mixed { fields, .. }
                        | StructuralTypeShape::TargetSum { fields, .. } => fields.as_slice(),
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => return None,
                    },
                };
                let field = fields.iter().find(|field| field.id == *field_id)?;
                tip = field.field_type.as_structural()?;
            }
            DescriptorPathSegment::FixedIndex(_) => {
                if case_fields.is_some() {
                    return None;
                }
                match type_index.find(tip)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => tip = element,
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => return None,
                }
            }
            DescriptorPathSegment::RepresentationView {
                structural_type, ..
            } => {
                if case_fields.is_some() {
                    return None;
                }
                tip = *structural_type;
            }
            DescriptorPathSegment::FixedRange { .. }
            | DescriptorPathSegment::RuntimeIndex { .. }
            | DescriptorPathSegment::Extent
            | DescriptorPathSegment::AnyElement
            | DescriptorPathSegment::UnknownContents => return None,
        }
    }
    case_fields.is_none().then_some(tip)
}

fn selected_query_type_indexed(
    query: &DescriptorContentsQuery,
    type_index: &StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
) -> Option<StructuralTypeId> {
    let mut tip = root_type;
    let mut path = Vec::new();
    for step in &query.steps {
        match step {
            DescriptorContentsStep::Address(segment) => path.push(*segment),
            DescriptorContentsStep::Element { element, .. } => {
                tip = descriptor_address_tip_indexed(type_index, tip, &path)?;
                let declaration = type_index.find(tip)?;
                match declaration.shape {
                    StructuralTypeShape::FixedArray {
                        element: actual, ..
                    }
                    | StructuralTypeShape::ElementView {
                        element: actual, ..
                    } if actual == *element => {}
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => return None,
                }
                tip = *element;
                path.clear();
            }
        }
    }
    if path.last() == Some(&DescriptorPathSegment::UnknownContents) {
        path.pop();
        let carrier = descriptor_address_tip_indexed(type_index, tip, &path)?;
        return type_index
            .find(carrier)?
            .shape
            .carries_hidden_contents()
            .then_some(carrier);
    }
    descriptor_address_tip_indexed(type_index, tip, &path)
}

/// Exact indexed mirror of `DescriptorFlowStep::record_selected_copy`,
/// reusing the caller's `StructuralTypeIndex` instead of rebuilding it on
/// every `StructuralLeafCopy`.
pub(super) fn record_selected_copy_indexed(
    step: &mut DescriptorFlowStep,
    type_index: &StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    position: (BlockId, u32),
    (source, source_type): (Option<DescriptorContentsQuery>, StructuralTypeId),
    (destination, ty): (PlaceId, StructuralTypeId),
    mut insert_query: impl FnMut(
        (BlockId, u32),
        DescriptorLocation,
        DescriptorLocation,
        DescriptorContentsQuery,
    ),
) {
    let known = source.and_then(|query| {
        if selected_query_type_indexed(&query, type_index, source_type)? != ty {
            return None;
        }
        Some((
            query,
            slot_kind.owned_inventory_indexed(type_index, destination, ty)?,
        ))
    });
    let Some((source, inventory)) = known else {
        step.may_escape = true;
        return;
    };
    let from = source.observation();
    for slot in inventory.slots.into_iter().chain(
        inventory
            .unknown_contents
            .into_iter()
            .map(|contents| contents.location),
    ) {
        step.may_escape = true;
        let mut query = source.clone();
        query.steps.extend(
            slot.path
                .iter()
                .copied()
                .map(DescriptorContentsStep::Address),
        );
        step.derivations.push((from.clone(), slot.clone()));
        insert_query(position, from.clone(), slot, query);
    }
}
