#![deny(clippy::wildcard_enum_match_arm)]
// Validates and stages completed borrowed structural buffers (in-place scalar
// updates or whole-subtree sum-case replacements) and commits them to execution state.

use super::{StructuralLoanBinding, TerminalBoundaryStructuralBuffer};
use crate::boundary::effects::scalar_loans::satisfies_source_restriction;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralByteSequenceRuntimeField, StructuralFieldNamespace, StructuralRuntimePlace,
    TerminalScalarValue, TerminalStructuralValue,
};
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::ByteSequenceView;
use crate::storage::byte_sequences::binding::{ByteOwnerHome, ByteSequenceBinding};
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::element_views::ElementView;
use crate::storage::record::storage::ConstructorStorage;
use crate::storage::structural_storage::HostStructuralPayload;
use crate::storage::structural_storage::contents::{
    self, StorageLeaf, StorageLeafKind, TerminalBoundaryStorageValue, TerminalStorageContents,
};
use semantic_vocabulary::{CanonicalStructuralPathSegment, StructuralFieldId, StructuralTypeId};
use std::iter::once;
use std::sync::Arc;
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralFieldType, StructuralMultiplicity,
    StructuralTypeShape,
};

/// Advances a strictly-ascending slice cursor to `target_path`, taking O(1)
/// endpoint fast paths when lockstep or out-of-range and galloping over interior
/// gaps via `partition_point`.
fn advance_sorted_by_path<'entry, Entry, PathOf>(
    remaining: &mut &'entry [Entry],
    target_path: &[CanonicalStructuralPathSegment],
    entry_path: PathOf,
) -> Option<&'entry Entry>
where
    PathOf: Fn(&Entry) -> &[CanonicalStructuralPathSegment],
{
    let (first, tail) = remaining.split_first()?;
    match entry_path(first).cmp(target_path) {
        std::cmp::Ordering::Equal => {
            *remaining = tail;
            return Some(first);
        }
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = remaining.len() - 1;
    if last_index == 0 {
        *remaining = &[];
        return None;
    }
    match entry_path(&remaining[last_index]).cmp(target_path) {
        std::cmp::Ordering::Less => {
            *remaining = &[];
            return None;
        }
        std::cmp::Ordering::Equal => {
            let hit = &remaining[last_index];
            *remaining = &[];
            return Some(hit);
        }
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        *remaining = &remaining[1..];
        return None;
    }
    let skip_count =
        1 + remaining[1..last_index].partition_point(|entry| entry_path(entry) < target_path);
    *remaining = &remaining[skip_count..];
    if let Some((first, tail)) = remaining.split_first()
        && entry_path(first) == target_path
    {
        *remaining = tail;
        Some(first)
    } else {
        None
    }
}

fn partition_point_sorted<T>(entries: &[T], mut predicate: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = entries.first() else {
        return 0;
    };
    if !predicate(first) {
        return 0;
    }
    let last_index = entries.len() - 1;
    if predicate(&entries[last_index]) {
        return entries.len();
    }
    if last_index <= 1 {
        return 1;
    }
    1 + entries[1..last_index].partition_point(predicate)
}

fn lookup_sorted_by_path<'entry, Entry, PathOf>(
    entries: &'entry [Entry],
    target_path: &[CanonicalStructuralPathSegment],
    entry_path: PathOf,
) -> Option<&'entry Entry>
where
    PathOf: Fn(&Entry) -> &[CanonicalStructuralPathSegment],
{
    entries
        .binary_search_by(|entry| entry_path(entry).cmp(target_path))
        .ok()
        .map(|index| &entries[index])
}

fn byte_field_namespace(path: &[CanonicalStructuralPathSegment]) -> StructuralFieldNamespace {
    if matches!(
        path.iter().rev().nth(1),
        Some(CanonicalStructuralPathSegment::Case(_))
    ) {
        StructuralFieldNamespace::CasePayload
    } else {
        StructuralFieldNamespace::Member
    }
}

fn byte_field_runtime_place(
    execution: &TerminalExecution,
    referent: &TerminalStructuralValue,
    parent: &StructuralRuntimePlace,
    field: StructuralFieldId,
    canonical_path: &[CanonicalStructuralPathSegment],
) -> Result<StructuralRuntimePlace, TerminalInterpretError> {
    let parent_canonical = canonical_path
        .split_last()
        .map(|(_, prefix)| prefix)
        .ok_or_else(malformed)?;
    let (container_path, payload_case) = match parent_canonical.split_last() {
        Some((CanonicalStructuralPathSegment::Case(case), prefix)) => (prefix, Some(*case)),
        _ => (parent_canonical, None),
    };
    let parent_type = if container_path.is_empty() {
        referent.structural_type
    } else {
        let storage_path = terminal_semantics::canonical_structural_storage_path(
            execution.structural_types(),
            referent.structural_type,
            container_path,
        )
        .ok_or_else(malformed)?;
        terminal_semantics::runtime_structural_path_tip(
            execution.structural_types(),
            referent.structural_type,
            &storage_path,
        )
        .ok_or_else(malformed)?
        .id
    };
    let parent_declaration = execution.structural_declaration(parent_type)?;
    let field_identity = if let Some(case) = payload_case {
        parent_declaration
            .shape
            .cases()
            .iter()
            .find(|entry| entry.id == case)
            .and_then(|entry| entry.fields.iter().find(|entry| entry.id == field))
            .map(|entry| entry.identity)
    } else {
        parent_declaration
            .shape
            .direct_fields()
            .and_then(|fields| fields.iter().find(|entry| entry.id == field))
            .map(|entry| entry.identity)
    }
    .ok_or_else(malformed)?;
    let mut path = Vec::with_capacity(parent.path.len() + 2);
    path.extend_from_slice(&parent.path);
    if let Some(case) = payload_case {
        path.push(terminal_psi::StructuralPathSegment::Case(case));
    }
    path.push(terminal_psi::StructuralPathSegment::Field(field_identity));
    Ok(StructuralRuntimePlace {
        opaque_identity: parent.opaque_identity,
        path,
    })
}

fn places_overlap(left: &StructuralRuntimePlace, right: &StructuralRuntimePlace) -> bool {
    left.opaque_identity == right.opaque_identity
        && (left.path.starts_with(&right.path) || right.path.starts_with(&left.path))
}

fn child_loan_overlaps(
    referent_root: &TerminalStructuralValue,
    loan_place: &StructuralRuntimePlace,
    target_place: &StructuralRuntimePlace,
) -> bool {
    if !places_overlap(loan_place, target_place) {
        return false;
    }
    !(loan_place.opaque_identity == referent_root.opaque_identity
        && loan_place.path.len() <= referent_root.path.len()
        && referent_root.path.starts_with(&loan_place.path))
}

fn element_view_pins(
    execution: &TerminalExecution,
    view: &ElementView,
    referent_root: &TerminalStructuralValue,
    target_place: &StructuralRuntimePlace,
) -> bool {
    if let Ok(Some(collection)) = view.whole_structural_backing(&execution.structural_types())
        && child_loan_overlaps(
            referent_root,
            &StructuralRuntimePlace::from(collection),
            target_place,
        )
    {
        return true;
    }
    if view.access() != StructuralAccess::SharedBorrow
        && let Some(home) = view.descriptor_home()
        && child_loan_overlaps(
            referent_root,
            &StructuralRuntimePlace::from(home),
            target_place,
        )
    {
        return true;
    }
    false
}

fn byte_binding_pins(
    execution: &TerminalExecution,
    binding: &ByteSequenceBinding,
    referent_root: &TerminalStructuralValue,
    target_place: &StructuralRuntimePlace,
    target_field: Option<&StructuralByteSequenceRuntimeField>,
) -> bool {
    match binding {
        ByteSequenceBinding::Immutable(_) => false,
        ByteSequenceBinding::Representation(view) => {
            element_view_pins(execution, view, referent_root, target_place)
        }
        ByteSequenceBinding::MutableField {
            field, referent, ..
        } => {
            target_field.is_some_and(|target| target == field)
                || child_loan_overlaps(
                    referent_root,
                    &StructuralRuntimePlace::from(referent),
                    target_place,
                )
        }
        ByteSequenceBinding::MutableOwner { home, referent, .. } => {
            child_loan_overlaps(
                referent_root,
                &StructuralRuntimePlace::from(referent),
                target_place,
            ) || matches!(
                home,
                ByteOwnerHome::Storage(place)
                    if child_loan_overlaps(referent_root, place, target_place)
            )
        }
        ByteSequenceBinding::MutableArray { referent, .. } => child_loan_overlaps(
            referent_root,
            &StructuralRuntimePlace::from(referent),
            target_place,
        ),
    }
}

fn storage_has_active_loan(
    execution: &TerminalExecution,
    referent_root: &TerminalStructuralValue,
    target_place: &StructuralRuntimePlace,
    target_field: Option<&StructuralByteSequenceRuntimeField>,
) -> bool {
    if execution
        .byte_sequence_values
        .values()
        .chain(
            execution
                .call_stack
                .values()
                .flat_map(|frame| frame.byte_sequence_values.values()),
        )
        .chain(execution.structural_byte_descriptors.values())
        .chain(
            execution
                .structural_byte_sequence_fields
                .iter()
                .filter(|(cell, _)| target_field != Some(*cell))
                .map(|(_, binding)| binding),
        )
        .chain(execution.activation_storage.claim_descriptors.values())
        .any(|binding| {
            byte_binding_pins(
                execution,
                binding,
                referent_root,
                target_place,
                target_field,
            )
        })
    {
        return true;
    }
    if execution.reference_referents.values().any(|referent| {
        child_loan_overlaps(
            referent_root,
            &StructuralRuntimePlace::from(&referent.view),
            target_place,
        ) || referent.byte_owner.as_ref().is_some_and(|binding| {
            byte_binding_pins(
                execution,
                binding,
                referent_root,
                target_place,
                target_field,
            )
        }) || referent
            .collection_loan
            .as_ref()
            .is_some_and(|view| element_view_pins(execution, view, referent_root, target_place))
            || referent.primitive_loan.as_ref().is_some_and(|loan| {
                child_loan_overlaps(
                    referent_root,
                    &StructuralRuntimePlace::from(&loan.referent),
                    target_place,
                )
            })
    }) {
        return true;
    }
    if execution
        .element_view_values
        .values()
        .chain(
            execution
                .call_stack
                .values()
                .flat_map(|frame| frame.element_view_values.values()),
        )
        .chain(execution.structural_element_view_fields.values())
        .any(|view| element_view_pins(execution, view, referent_root, target_place))
    {
        return true;
    }
    if execution
        .primitive_loan_values
        .values()
        .chain(
            execution
                .call_stack
                .values()
                .flat_map(|frame| frame.primitive_loan_values.values()),
        )
        .any(|loan| {
            child_loan_overlaps(
                referent_root,
                &StructuralRuntimePlace::from(&loan.referent),
                target_place,
            )
        })
    {
        return true;
    }
    if crate::storage::structural_storage::cells(&execution.component_byte_arrays, target_place)
        .next()
        .is_some()
        || crate::storage::structural_storage::cells(
            &execution.component_lent_host_atoms,
            target_place,
        )
        .next()
        .is_some()
    {
        return true;
    }
    false
}

fn storage_has_active_claim(
    execution: &TerminalExecution,
    target_place: &StructuralRuntimePlace,
) -> bool {
    for (live_claims, structural_values, linear_homes) in once((
        &execution.live_claims,
        &execution.structural_values,
        &execution.linear_homes,
    ))
    .chain(execution.call_stack.values().map(|frame| {
        (
            &frame.live_claims,
            &frame.structural_values,
            &frame.linear_homes,
        )
    })) {
        if linear_homes
            .values()
            .any(|home| places_overlap(&StructuralRuntimePlace::from(home), target_place))
        {
            return true;
        }
        for claim in live_claims.values() {
            let Some(place) = claim.place else {
                continue;
            };
            let Some(owner) = structural_values
                .get(&place)
                .or_else(|| linear_homes.get(&place))
            else {
                continue;
            };
            let mut full_path = Vec::with_capacity(owner.path.len() + claim.path.len());
            full_path.extend_from_slice(&owner.path);
            full_path.extend_from_slice(&claim.path);
            let claim_place = StructuralRuntimePlace {
                opaque_identity: owner.opaque_identity,
                path: full_path,
            };
            if places_overlap(&claim_place, target_place) {
                return true;
            }
        }
    }
    false
}

fn validate_removable_byte_field(
    execution: &TerminalExecution,
    referent: &TerminalStructuralValue,
    parent: &StructuralRuntimePlace,
    field: StructuralFieldId,
    declaration: &StructuralFieldType,
    path: &[CanonicalStructuralPathSegment],
) -> Result<(), TerminalInterpretError> {
    let removable_carrier = declaration.byte_sequence_carrier().is_some_and(|carrier| {
        matches!(carrier, ByteSequenceCarrier::BoundedOwned { .. })
            || carrier.is_shared_readable_view()
    });
    if !removable_carrier {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "case replacement cannot remove a borrowed mutable byte field",
        ));
    }
    let cell = StructuralByteSequenceRuntimeField {
        parent: parent.clone(),
        namespace: byte_field_namespace(path),
        field,
    };
    let field_place = byte_field_runtime_place(execution, referent, parent, field, path)?;
    if storage_has_active_claim(execution, &field_place)
        || storage_has_active_loan(execution, referent, &field_place, Some(&cell))
    {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "case replacement cannot remove a claimed or loaned byte field",
        ));
    }
    Ok(())
}

fn validate_removable_opaque(
    execution: &TerminalExecution,
    referent: &TerminalStructuralValue,
    destination: &StructuralRuntimePlace,
    declaration_id: StructuralTypeId,
) -> Result<(), TerminalInterpretError> {
    let declaration = execution.structural_declaration(declaration_id)?;
    if declaration.multiplicity == StructuralMultiplicity::Linear
        || declaration.owns_linear_claim
        || declaration.nominal_cleanup.is_some()
    {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "case replacement cannot drop linear or cleanup-bearing opaque child storage",
        ));
    }
    if crate::storage::structural_storage::cells(
        &execution.activation_storage.claim_descriptors,
        destination,
    )
    .next()
    .is_some()
        || crate::storage::structural_storage::cells(&execution.structural_host_atoms, destination)
            .any(|(_, atom)| matches!(atom, HostStructuralPayload::Activation(_)))
    {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "case replacement cannot drop active linear opaque child storage",
        ));
    }
    if storage_has_active_claim(execution, destination)
        || storage_has_active_loan(execution, referent, destination, None)
    {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "case replacement cannot remove claimed or loaned opaque child storage",
        ));
    }
    Ok(())
}

fn stage_new_byte_field(
    execution: &TerminalExecution,
    staged: &mut ConstructorStorage,
    parent: &StructuralRuntimePlace,
    field: StructuralFieldId,
    declaration: &StructuralFieldType,
    path: &[CanonicalStructuralPathSegment],
    value: &TerminalBoundaryStorageValue,
) -> Result<(), TerminalInterpretError> {
    let TerminalStorageContents::Bytes(bytes) = &value.contents else {
        return Err(TerminalInterpretError::StructuralArgumentPreparation {
            stage: "validate replacement byte field contents",
            detail: "byte field replacement requires byte sequence contents".into(),
        });
    };
    let Some(carrier) = declaration.byte_sequence_carrier() else {
        return Err(malformed());
    };
    match carrier {
        ByteSequenceCarrier::BoundedOwned { capacity } => {
            if u64::try_from(bytes.len()).map_or(true, |length| length > capacity) {
                return Err(TerminalInterpretError::StructuralArgumentPreparation {
                    stage: "validate replacement byte field capacity",
                    detail: "byte field contents exceed bounded capacity".into(),
                });
            }
        }
        ByteSequenceCarrier::BorrowedView { access }
        | ByteSequenceCarrier::BoundedView { access, .. } => {
            if access != Some(StructuralAccess::SharedBorrow) {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "case replacement cannot synthesize a mutable byte view from raw bytes",
                ));
            }
        }
    }
    if !declaration.byte_predicates().holds_for(bytes) {
        return Err(TerminalInterpretError::StructuralArgumentPreparation {
            stage: "validate replacement byte field predicates",
            detail: "byte field contents do not satisfy declaration predicates".into(),
        });
    }
    let storage = ByteSequenceStorage::copy(bytes, execution.account.as_ref())?;
    staged.stage_byte_field(
        StructuralByteSequenceRuntimeField {
            parent: parent.clone(),
            namespace: byte_field_namespace(path),
            field,
        },
        ByteSequenceBinding::Immutable(ByteSequenceView::new(storage)),
    )
}

fn stage_new_opaque(
    execution: &TerminalExecution,
    staged: &mut ConstructorStorage,
    destination: &StructuralRuntimePlace,
    declaration_id: StructuralTypeId,
    value: &TerminalBoundaryStorageValue,
) -> Result<(), TerminalInterpretError> {
    let declaration = execution.structural_declaration(declaration_id)?;
    if declaration.owns_linear_claim || declaration.nominal_cleanup.is_some() {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "case replacement cannot establish linear or cleanup-bearing opaque child storage",
        ));
    }
    match &declaration.shape {
        StructuralTypeShape::Opaque => {
            if declaration.quotient_carrier.is_none()
                || declaration.multiplicity == StructuralMultiplicity::Linear
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "case replacement cannot establish unauthorized opaque child storage",
                ));
            }
            match &value.contents {
                TerminalStorageContents::Scalar {
                    value: TerminalScalarValue::HostAddress { address, .. },
                    ..
                } if *address != 0 => staged.stage_opaque_host_atom(destination.clone(), *address),
                TerminalStorageContents::Scalar {
                    value:
                        TerminalScalarValue::HostAddress { .. }
                        | TerminalScalarValue::UnsizedBoolean(_)
                        | TerminalScalarValue::BooleanBits(_, _)
                        | TerminalScalarValue::Integer { .. }
                        | TerminalScalarValue::WideInteger { .. }
                        | TerminalScalarValue::IeeeFloat(_)
                        | TerminalScalarValue::Callable { .. }
                        | TerminalScalarValue::UndeterminedNaN(_),
                    ..
                }
                | TerminalStorageContents::Case(_)
                | TerminalStorageContents::Bytes(_)
                | TerminalStorageContents::Elements { .. } => {
                    Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "case replacement cannot forge opaque child storage without an authorized host carrier",
                    ))
                }
            }
        }
        StructuralTypeShape::ByteSequence(carrier) => {
            if declaration.quotient_carrier.is_some() {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "case replacement cannot establish quotient byte descriptor storage",
                ));
            }
            let TerminalStorageContents::Bytes(bytes) = &value.contents else {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "case replacement byte descriptor requires byte contents",
                ));
            };
            match carrier {
                ByteSequenceCarrier::BoundedOwned { capacity } => {
                    if u64::try_from(bytes.len()).map_or(true, |length| length > *capacity) {
                        return Err(TerminalInterpretError::StructuralArgumentPreparation {
                            stage: "validate replacement byte descriptor capacity",
                            detail: "byte descriptor contents exceed bounded capacity".into(),
                        });
                    }
                }
                ByteSequenceCarrier::BorrowedView { access }
                | ByteSequenceCarrier::BoundedView { access, .. } => {
                    if *access != Some(StructuralAccess::SharedBorrow) {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "case replacement cannot synthesize mutable byte descriptor storage",
                        ));
                    }
                }
            }
            let storage = ByteSequenceStorage::copy(bytes, execution.account.as_ref())?;
            let home = TerminalStructuralValue {
                opaque_identity: destination.opaque_identity,
                structural_type: declaration.id,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                path: destination.path.clone(),
            };
            staged.stage_byte_descriptor(
                destination.clone(),
                ByteSequenceBinding::Immutable(
                    ByteSequenceView::new(storage).with_descriptor_home(home),
                ),
            )
        }
        StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {
            Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "case replacement cannot establish new opaque child storage",
            ))
        }
    }
}

fn visible_completion_leaves(leaves: &[StorageLeaf]) -> impl Iterator<Item = &StorageLeaf> {
    leaves.iter().filter(|leaf| {
        matches!(
            leaf.kind,
            StorageLeafKind::Scalar { .. } | StorageLeafKind::Case { .. }
        )
    })
}

// Count every returned value before staging, even after the first case change.
#[cfg(test)]
fn completion_changes_case(
    leaves: &[StorageLeaf],
    mut original: &[TerminalBoundaryStorageValue],
    value_count: usize,
) -> Result<bool, TerminalInterpretError> {
    let mut visible_count = 0;
    let mut changed = false;
    for leaf in visible_completion_leaves(leaves) {
        visible_count += 1;
        if !changed && let StorageLeafKind::Case { case, .. } = leaf.kind {
            changed =
                !advance_sorted_by_path(&mut original, &leaf.path, |value| value.path.as_slice())
                    .is_some_and(|value| value.contents == TerminalStorageContents::Case(case));
        }
    }
    if visible_count != value_count {
        return Err(malformed());
    }
    Ok(changed)
}

fn detect_completion_case_change(
    leaves: &[StorageLeaf],
    mut original: &[TerminalBoundaryStorageValue],
    buffer_values: &[TerminalBoundaryStorageValue],
) -> Result<bool, TerminalInterpretError> {
    let mut matched_values = 0usize;
    let mut changed = false;
    let mut has_extra_leaf_values = false;
    for leaf in leaves {
        match &leaf.kind {
            StorageLeafKind::Scalar { .. } => {
                if lookup_sorted_by_path(buffer_values, &leaf.path, |value| value.path.as_slice())
                    .is_none()
                {
                    return Err(malformed());
                }
                matched_values += 1;
            }
            StorageLeafKind::Case { case, .. } => {
                if lookup_sorted_by_path(buffer_values, &leaf.path, |value| value.path.as_slice())
                    .is_none()
                {
                    return Err(malformed());
                }
                matched_values += 1;
                if !changed {
                    changed = !advance_sorted_by_path(&mut original, &leaf.path, |value| {
                        value.path.as_slice()
                    })
                    .is_some_and(|value| value.contents == TerminalStorageContents::Case(*case));
                }
            }
            StorageLeafKind::ByteField { .. } | StorageLeafKind::Opaque { .. } => {
                if lookup_sorted_by_path(buffer_values, &leaf.path, |value| value.path.as_slice())
                    .is_some()
                {
                    matched_values += 1;
                    has_extra_leaf_values = true;
                }
            }
            StorageLeafKind::ByteArray { .. } | StorageLeafKind::EmptyScalarArray { .. } => {}
        }
    }
    if matched_values != buffer_values.len() {
        return Err(malformed());
    }
    if !changed && has_extra_leaf_values {
        return Err(malformed());
    }
    Ok(changed)
}

pub(crate) fn stage(
    execution: &TerminalExecution,
    buffer: &TerminalBoundaryStructuralBuffer,
    binding: &mut StructuralLoanBinding,
) -> Result<(), TerminalInterpretError> {
    if !Arc::ptr_eq(&buffer.identity, &binding.identity)
        || buffer.argument_index != binding.argument_index
        || buffer.access != binding.access
        || buffer.structural_type != binding.referent.structural_type
        || (binding.access == StructuralAccess::SharedBorrow
            && !(Arc::ptr_eq(&buffer.values, &binding.original)
                || *buffer.values == *binding.original))
        || buffer
            .values
            .windows(2)
            .any(|pair| pair[0].path >= pair[1].path)
    {
        return Err(malformed());
    }
    if binding.access == StructuralAccess::MutableBorrow {
        execution.validate_storage_loan_restoration(
            &StructuralRuntimePlace::from(&binding.referent),
            &binding.normal_qualifications,
        )?;
    }
    let mut remaining_buffer_values = buffer.values.as_ref();
    for scalar in &binding.scalars {
        if binding.access == StructuralAccess::MutableBorrow {
            execution.validate_scalar_loan_restoration(
                &scalar.storage,
                &scalar.restoration_owner,
                &binding.normal_qualifications,
            )?;
        }
        let current = execution.read_primitive_storage(
            binding.source,
            scalar.storage.clone(),
            scalar.scalar,
            scalar.scalar,
            scalar.shared,
        )?;
        let expected = if binding.direct_original {
            let value =
                advance_sorted_by_path(&mut remaining_buffer_values, &scalar.path, |value| {
                    value.path.as_slice()
                })
                .ok_or(malformed())?;
            let TerminalStorageContents::Scalar { value, .. } = &value.contents else {
                return Err(malformed());
            };
            value
        } else {
            &scalar.original
        };
        if (binding.direct_original && buffer.original_storage.is_none()) || current != *expected {
            return Err(malformed());
        }
    }
    for leaf in &binding.leaves {
        if let StorageLeafKind::Case {
            destination,
            structural_type,
            case,
        } = &leaf.kind
        {
            let original = execution.require_case(destination)?;
            if original.structural_type != *structural_type || original.case != *case {
                return Err(malformed());
            }
        }
    }
    // The complete equality check above verifies a shared view's immutable
    // snapshot. Its element backing is outside the writable field tree.
    if binding.access == StructuralAccess::SharedBorrow
        && matches!(binding.original.as_ref(), [value] if value.path.is_empty()
            && matches!(value.contents, TerminalStorageContents::Elements { .. }))
    {
        binding.completed_leaves =
            Some(contents::describe(execution, &binding.referent, binding.access, None)?.leaves);
        return Ok(());
    }
    if binding.is_mutable_element_view {
        let [outer] = buffer.values.as_ref() else {
            return Err(malformed());
        };
        let TerminalStorageContents::Elements { length, values } = &outer.contents else {
            return Err(malformed());
        };
        if !outer.path.is_empty()
            || *length != binding.element_bindings.len()
            || values.windows(2).any(|pair| pair[0].path >= pair[1].path)
        {
            return Err(malformed());
        }
        let mut cursor = 0usize;
        for (element_index, child_binding) in binding.element_bindings.iter_mut().enumerate() {
            let expected_index = u64::try_from(element_index).map_err(|_| malformed())?;
            let mut child_values = Vec::new();
            while let Some(entry) = values.get(cursor) {
                let Some((CanonicalStructuralPathSegment::FixedIndex(actual_index), rest)) =
                    entry.path.split_first()
                else {
                    return Err(malformed());
                };
                if *actual_index < expected_index {
                    return Err(malformed());
                }
                if *actual_index > expected_index {
                    break;
                }
                child_values.push(TerminalBoundaryStorageValue {
                    path: rest.to_vec(),
                    contents: entry.contents.clone(),
                });
                cursor += 1;
            }
            let child_buffer = TerminalBoundaryStructuralBuffer {
                original_storage: None,
                identity: Arc::clone(&child_binding.identity),
                argument_index: child_binding.argument_index,
                access: child_binding.access,
                structural_type: child_binding.referent.structural_type,
                values: Arc::from(child_values),
                references: Vec::new(),
            };
            stage(execution, &child_buffer, child_binding)?;
        }
        if cursor != values.len() {
            return Err(malformed());
        }
        return Ok(());
    }
    let leaves = contents::describe(
        execution,
        &binding.referent,
        binding.access,
        Some(buffer.values.as_ref()),
    )?
    .leaves;
    let changed_case =
        detect_completion_case_change(&leaves, &binding.original, buffer.values.as_ref())?;
    if changed_case && !binding.normal_qualifications.is_empty() {
        let changed = leaves
            .iter()
            .filter_map(|leaf| match &leaf.kind {
                StorageLeafKind::Case {
                    destination, case, ..
                } => Some((destination, *case)),
                StorageLeafKind::Scalar { .. }
                | StorageLeafKind::Opaque { .. }
                | StorageLeafKind::ByteField { .. }
                | StorageLeafKind::ByteArray { .. }
                | StorageLeafKind::EmptyScalarArray { .. } => None,
            })
            .collect::<Vec<_>>();
        execution.validate_normal_case_preservation(
            &binding.referent,
            &binding.normal_qualifications,
            &changed,
        )?;
    }
    let mut staged = ConstructorStorage::new(execution.account.as_ref());
    let mut remaining_scalars = binding.scalars.as_slice();
    for leaf in visible_completion_leaves(&leaves) {
        let value = lookup_sorted_by_path(buffer.values.as_ref(), &leaf.path, |value| {
            value.path.as_slice()
        })
        .ok_or(malformed())?;
        leaf.validate_value(value).map_err(|reason| {
            TerminalInterpretError::StructuralArgumentPreparation {
                stage: "validate completed storage contents",
                detail: reason.into(),
            }
        })?;
        match (&leaf.kind, &value.contents) {
            (
                StorageLeafKind::Scalar { destination, .. },
                TerminalStorageContents::Scalar { value, .. },
            ) => {
                let original =
                    advance_sorted_by_path(&mut remaining_scalars, &leaf.path, |original| {
                        original.path.as_slice()
                    });
                if let Some(original) = original
                    && original.restriction.as_ref().is_some_and(|field| {
                        !satisfies_source_restriction(value, field, original.storage.encoding)
                    })
                {
                    return Err(malformed());
                }
                if changed_case {
                    staged.stage_scalar_endpoint(destination, value.clone())?;
                } else {
                    let original = original.ok_or(malformed())?;
                    binding
                        .stores
                        .push((original.storage.clone(), original.scalar, value.clone()));
                }
            }
            (
                StorageLeafKind::Case {
                    destination,
                    structural_type,
                    case,
                },
                TerminalStorageContents::Case(actual),
            ) if *actual == *case => {
                if changed_case {
                    staged.stage_case(destination.clone(), *structural_type, *case)?;
                }
            }
            _ => return Err(malformed()),
        }
    }
    // When a sum discriminator changed, we replace the whole subtree via
    // `ConstructorStorage`: validating removal of unloaned/unclaimed old
    // `ByteField` and non-linear `Opaque` leaves, linearly transferring
    // unconsumed `Opaque` leaves across cases, and validating new `ByteField`
    // and authorized host-backed `Opaque` leaves before atomic retirement.
    if changed_case {
        let old_opaques: Vec<(&StorageLeaf, &StructuralRuntimePlace, StructuralTypeId)> = binding
            .leaves
            .iter()
            .filter_map(|old| match &old.kind {
                StorageLeafKind::Opaque {
                    destination,
                    declaration,
                } => Some((old, destination, *declaration)),
                StorageLeafKind::Scalar { .. }
                | StorageLeafKind::Case { .. }
                | StorageLeafKind::ByteField { .. }
                | StorageLeafKind::ByteArray { .. }
                | StorageLeafKind::EmptyScalarArray { .. } => None,
            })
            .collect();
        let mut old_opaque_consumed = vec![false; old_opaques.len()];
        let mut remaining_new_leaves = leaves.as_slice();
        for old in &binding.leaves {
            if let StorageLeafKind::ByteField {
                parent,
                field,
                declaration,
            } = &old.kind
            {
                let retained_unchanged = advance_sorted_by_path(
                    &mut remaining_new_leaves,
                    &old.path,
                    |leaf| leaf.path.as_slice(),
                )
                .is_some_and(|leaf| {
                    matches!(
                        &leaf.kind,
                        StorageLeafKind::ByteField { declaration: current, .. } if current == declaration
                    )
                }) && lookup_sorted_by_path(buffer.values.as_ref(), &old.path, |value| {
                    value.path.as_slice()
                })
                .is_none();
                if !retained_unchanged {
                    validate_removable_byte_field(
                        execution,
                        &binding.referent,
                        parent,
                        *field,
                        declaration,
                        &old.path,
                    )?;
                }
            }
        }
        let mut handled_new_opaque = vec![false; leaves.len()];
        for (leaf_index, leaf) in leaves.iter().enumerate() {
            let StorageLeafKind::Opaque {
                destination,
                declaration,
            } = &leaf.kind
            else {
                continue;
            };
            if lookup_sorted_by_path(buffer.values.as_ref(), &leaf.path, |value| {
                value.path.as_slice()
            })
            .is_some()
            {
                continue;
            }
            if let Some(old_index) = old_opaques.iter().enumerate().find_map(
                |(old_index, (old_leaf, _, old_declaration))| {
                    (!old_opaque_consumed[old_index]
                        && old_leaf.path == leaf.path
                        && *old_declaration == *declaration)
                        .then_some(old_index)
                },
            ) {
                old_opaque_consumed[old_index] = true;
                handled_new_opaque[leaf_index] = true;
                staged.retain_replacement_subtree(execution, destination)?;
            }
        }
        let mut remaining_old_leaves = binding.leaves.as_slice();
        let mut byte_array_value_cursor = 0usize;
        for (leaf_index, leaf) in leaves.iter().enumerate() {
            match &leaf.kind {
                StorageLeafKind::Opaque {
                    destination,
                    declaration,
                } => {
                    if handled_new_opaque[leaf_index] {
                        continue;
                    }
                    if let Some(value) =
                        lookup_sorted_by_path(buffer.values.as_ref(), &leaf.path, |value| {
                            value.path.as_slice()
                        })
                    {
                        stage_new_opaque(execution, &mut staged, destination, *declaration, value)?;
                    } else {
                        let mut candidates = old_opaques.iter().enumerate().filter_map(
                            |(old_index, (_, old_destination, old_declaration))| {
                                (!old_opaque_consumed[old_index]
                                    && *old_declaration == *declaration)
                                    .then_some((old_index, *old_destination))
                            },
                        );
                        let Some((old_index, old_destination)) = candidates.next() else {
                            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                                "case replacement cannot establish new opaque child storage",
                            ));
                        };
                        if candidates.next().is_some() {
                            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                                "case replacement cannot transfer ambiguous opaque child storage",
                            ));
                        }
                        if storage_has_active_loan(
                            execution,
                            &binding.referent,
                            old_destination,
                            None,
                        ) {
                            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                                "case replacement cannot transfer loaned opaque child storage",
                            ));
                        }
                        old_opaque_consumed[old_index] = true;
                        staged.stage_subtree(execution, old_destination, destination, true)?;
                    }
                }
                StorageLeafKind::ByteField {
                    parent,
                    field,
                    declaration,
                } => {
                    let matched_old =
                        advance_sorted_by_path(&mut remaining_old_leaves, &leaf.path, |old| {
                            old.path.as_slice()
                        })
                        .is_some_and(|old| {
                            matches!(
                                &old.kind,
                                StorageLeafKind::ByteField { declaration: original, .. }
                                    if original == declaration
                            )
                        });
                    if let Some(value) =
                        lookup_sorted_by_path(buffer.values.as_ref(), &leaf.path, |value| {
                            value.path.as_slice()
                        })
                    {
                        stage_new_byte_field(
                            execution,
                            &mut staged,
                            parent,
                            *field,
                            declaration,
                            &leaf.path,
                            value,
                        )?;
                    } else if matched_old {
                        staged.retain_byte_field(
                            execution,
                            parent,
                            *field,
                            byte_field_namespace(&leaf.path),
                        )?;
                    } else {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "case replacement requires byte contents for new byte fields",
                        ));
                    }
                }
                StorageLeafKind::EmptyScalarArray {
                    destination,
                    structural_type,
                } => {
                    staged.stage_array(execution, *structural_type, &[], destination)?;
                }
                StorageLeafKind::ByteArray {
                    destination,
                    structural_type,
                    length,
                    compact: _,
                } => {
                    let prefix_length = leaf.path.len();
                    let relative_start = partition_point_sorted(
                        &buffer.values[byte_array_value_cursor..],
                        |value| value.path.as_slice() <= leaf.path.as_slice(),
                    );
                    let start_index = byte_array_value_cursor + relative_start;
                    let byte_count = usize::try_from(*length).map_err(|_| malformed())?;
                    byte_array_value_cursor = start_index
                        .saturating_add(byte_count)
                        .min(buffer.values.len());
                    let values = (0..*length).map(|element_index| {
                        let offset = usize::try_from(element_index).map_err(|_| malformed())?;
                        let value_index = start_index.checked_add(offset).ok_or(malformed())?;
                        let value = buffer.values.get(value_index).ok_or(malformed())?;
                        if value.path.len() != prefix_length + 1
                            || value.path[..prefix_length] != leaf.path[..]
                            || value.path[prefix_length]
                                != CanonicalStructuralPathSegment::FixedIndex(element_index)
                        {
                            return Err(malformed());
                        }
                        let TerminalStorageContents::Scalar {
                            value:
                                crate::boundary::values::TerminalScalarValue::Integer {
                                    value: semantic_vocabulary::IntegerValue::Unsigned(byte),
                                    ..
                                },
                            ..
                        } = &value.contents
                        else {
                            return Err(malformed());
                        };
                        u8::try_from(*byte).map_err(|_| malformed())
                    });
                    let bytes = ByteSequenceStorage::from_values(
                        byte_count,
                        values,
                        execution.account.as_ref(),
                    )?;
                    staged.stage_byte_array(destination.clone(), *structural_type, bytes)?;
                }
                StorageLeafKind::Scalar { .. } | StorageLeafKind::Case { .. } => {}
            }
        }
        for (old_index, (_, old_destination, old_declaration)) in old_opaques.iter().enumerate() {
            if !old_opaque_consumed[old_index] {
                validate_removable_opaque(
                    execution,
                    &binding.referent,
                    old_destination,
                    *old_declaration,
                )?;
            }
        }
        binding.replacement = Some(
            staged
                .prepare_replacement(execution, StructuralRuntimePlace::from(&binding.referent))?,
        );
    }
    binding.completed_leaves = Some(leaves);
    Ok(())
}

pub(crate) fn commit(
    execution: &mut TerminalExecution,
    binding: StructuralLoanBinding,
) -> Result<(), TerminalInterpretError> {
    if binding.access == StructuralAccess::SharedBorrow {
        return Ok(());
    }
    if binding.is_mutable_element_view {
        for child_binding in binding.element_bindings {
            commit(execution, child_binding)?;
        }
        return Ok(());
    }
    if let Some(replacement) = binding.replacement {
        replacement.publish(execution)?;
    } else {
        for (storage, scalar, value) in binding.stores {
            if binding.direct_original {
                execution.record_original_scalar_write(&storage)?;
            } else {
                execution.store_primitive_storage(binding.source, storage, scalar, value)?;
            }
        }
    }
    if let Some(references) = binding.reference_replacement {
        references.publish(execution)?;
    }
    Ok(())
}

#[test]
fn completion_leaves_keep_value_order_and_count_after_a_case_change() {
    use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
    use CanonicalStructuralPathSegment::FixedIndex;
    use semantic_vocabulary::{ScalarType, StructuralCaseId, StructuralTypeId};

    let home = || StructuralRuntimePlace {
        opaque_identity: 7,
        path: Vec::new(),
    };
    let structural_type_id = StructuralTypeId::new(1).unwrap();
    let case = StructuralCaseId::new(1).unwrap();
    let leaves = [
        StorageLeaf {
            path: vec![FixedIndex(0)],
            kind: StorageLeafKind::Case {
                destination: home(),
                structural_type: structural_type_id,
                case,
            },
        },
        StorageLeaf {
            path: vec![FixedIndex(1)],
            kind: StorageLeafKind::Opaque {
                destination: home(),
                declaration: structural_type_id,
            },
        },
        StorageLeaf {
            path: vec![FixedIndex(2)],
            kind: StorageLeafKind::Scalar {
                destination: PrimitiveStorageEndpoint::Scalar(home()),
                scalar: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                restriction: None,
                stored_scalar: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            },
        },
    ];
    let mut original = [TerminalBoundaryStorageValue {
        path: vec![FixedIndex(0)],
        contents: TerminalStorageContents::Case(case),
    }];
    assert!(
        visible_completion_leaves(&leaves)
            .map(|leaf| leaf.path[0])
            .eq([FixedIndex(0), FixedIndex(2)])
    );
    assert_eq!(completion_changes_case(&leaves, &original, 2), Ok(false));
    assert_eq!(completion_changes_case(&leaves, &[], 2), Ok(true));
    original[0].contents = TerminalStorageContents::Case(StructuralCaseId::new(2).unwrap());
    assert_eq!(completion_changes_case(&leaves, &original, 2), Ok(true));
    for count in [1, 3] {
        assert!(matches!(
            completion_changes_case(&leaves, &original, count),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }
    assert_eq!(completion_changes_case(&leaves[1..2], &[], 0), Ok(false));
}

#[cfg(test)]
mod case_replacement_tests {
    use super::*;
    use crate::boundary::effects::boundary_predicates::tests::idle_boundary;
    use crate::boundary::structural_inputs::case_membership::StructuralCaseContents;
    use crate::engine::calls::frames::tests::empty_program;
    use crate::engine::execution::LiveClaim;
    use crate::storage::reference::ReferenceReferent;
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment as Path, ClaimId, ContentPlaceVersion, DomainSemanticId,
        IntegerSign, IntegerType, PlaceId, ScalarType, StructuralCaseId, StructuralDomainId,
        StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, ByteSequencePredicateSet, RuntimeDomainMembership,
        StructuralCaseDeclaration, StructuralDomainDeclaration, StructuralFieldDeclaration,
        StructuralParameterDeclaration, StructuralPathQualification, StructuralPathSegment,
        StructuralTypeDeclaration, TerminalIdentityIndex,
    };

    fn structural_decl(
        id: StructuralTypeId,
        multiplicity: StructuralMultiplicity,
        owns_linear_claim: bool,
        quotient_carrier: Option<StructuralTypeId>,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier,
            id,
            identity: TerminalIdentityIndex(u32::try_from(id.get()).unwrap()),
            owns_linear_claim,
            multiplicity,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
        }
    }

    fn field_decl(id: u32, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(u64::from(id)).unwrap(),
            identity: TerminalIdentityIndex(id * 10),
            relevance: BindingRelevance::Relevant,
            field_type,
            storage: None,
        }
    }

    fn case_decl(id: u32, fields: Vec<StructuralFieldDeclaration>) -> StructuralCaseDeclaration {
        StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: StructuralCaseId::new(u64::from(id)).unwrap(),
            identity: TerminalIdentityIndex(id * 100),
            fields,
        }
    }

    fn host_address_contents(address: u64) -> TerminalStorageContents {
        let integer_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        TerminalStorageContents::Scalar {
            value: TerminalScalarValue::HostAddress {
                scalar_type: integer_type,
                address,
            },
            stored_scalar: ScalarType::Integer(integer_type),
        }
    }

    fn make_binding_and_buffer(
        execution: &TerminalExecution,
        source: PlaceId,
        referent: &TerminalStructuralValue,
        normal_qualifications: Vec<
            crate::boundary::effects::normal_qualifications::CapturedNormalQualification,
        >,
    ) -> (StructuralLoanBinding, TerminalBoundaryStructuralBuffer) {
        let leaves = contents::describe(execution, referent, StructuralAccess::MutableBorrow, None)
            .unwrap()
            .leaves;
        let (original, scalars) = contents::capture(
            execution,
            source,
            referent,
            None,
            None,
            StructuralAccess::MutableBorrow,
            &leaves,
            &normal_qualifications,
            None,
        )
        .unwrap();
        let original: Arc<[TerminalBoundaryStorageValue]> = original.into();
        let identity = Arc::new(());
        let buffer = TerminalBoundaryStructuralBuffer {
            original_storage: None,
            identity: Arc::clone(&identity),
            argument_index: 0,
            access: StructuralAccess::MutableBorrow,
            structural_type: referent.structural_type,
            values: Arc::clone(&original),
            references: Vec::new(),
        };
        let binding = StructuralLoanBinding {
            direct_original: false,
            _view_lease: None,
            identity,
            argument_index: 0,
            source,
            source_path: Vec::new(),
            access: StructuralAccess::MutableBorrow,
            referent: referent.clone(),
            aggregate: None,
            normal_qualifications,
            original,
            leaves,
            completed_leaves: None,
            scalars,
            replacement: None,
            reference_replacement: None,
            stores: Vec::new(),
            is_mutable_element_view: false,
            element_bindings: Vec::new(),
        };
        (binding, buffer)
    }

    #[test]
    fn case_replacement_removes_unborrowed_byte_field_and_affine_opaque_and_establishes_valid_byte_field()
     {
        let sum_ty = StructuralTypeId::new(1).unwrap();
        let affine_opaque_ty = StructuralTypeId::new(2).unwrap();
        let case_a = StructuralCaseId::new(1).unwrap();
        let case_b = StructuralCaseId::new(2).unwrap();
        let old_bytes_field = StructuralFieldId::new(1).unwrap();
        let old_opaque_field = StructuralFieldId::new(2).unwrap();
        let new_bytes_field = StructuralFieldId::new(3).unwrap();
        let utf8_predicates = ByteSequencePredicateSet::from_bits(1).unwrap();
        assert!(utf8_predicates.holds_for(b"valid"));
        assert!(!utf8_predicates.holds_for(&[0xFF, 0xFE]));

        let mut program = empty_program();
        Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types
            .extend([
                structural_decl(
                    sum_ty,
                    StructuralMultiplicity::Affine,
                    false,
                    None,
                    StructuralTypeShape::Sum {
                        cases: vec![
                            case_decl(
                                1,
                                vec![
                                    field_decl(
                                        1,
                                        StructuralFieldType::ByteSequence(
                                            ByteSequenceCarrier::BoundedOwned { capacity: 8 },
                                        ),
                                    ),
                                    field_decl(
                                        2,
                                        StructuralFieldType::Structural(affine_opaque_ty),
                                    ),
                                ],
                            ),
                            case_decl(
                                2,
                                vec![field_decl(
                                    3,
                                    StructuralFieldType::PredicateByteSequence {
                                        carrier: ByteSequenceCarrier::BoundedOwned { capacity: 8 },
                                        predicates: utf8_predicates,
                                    },
                                )],
                            ),
                        ],
                    },
                ),
                structural_decl(
                    affine_opaque_ty,
                    StructuralMultiplicity::Affine,
                    false,
                    None,
                    StructuralTypeShape::Opaque,
                ),
            ]);
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let referent = TerminalStructuralValue::minted(11, sum_ty, Vec::new());
        let root_place = StructuralRuntimePlace::from(&referent);
        execution
            .structural_cases
            .insert(
                root_place.clone(),
                StructuralCaseContents {
                    structural_type: sum_ty,
                    case: case_a,
                },
            )
            .unwrap();
        let old_byte_cell = StructuralByteSequenceRuntimeField {
            parent: root_place.clone(),
            namespace: StructuralFieldNamespace::CasePayload,
            field: old_bytes_field,
        };
        execution
            .structural_byte_sequence_fields
            .insert(
                old_byte_cell.clone(),
                ByteSequenceBinding::Immutable(ByteSequenceView::new(
                    ByteSequenceStorage::copy(b"old", None).unwrap(),
                )),
            )
            .unwrap();
        let old_opaque_place = StructuralRuntimePlace {
            opaque_identity: 11,
            path: vec![
                StructuralPathSegment::Case(case_a),
                StructuralPathSegment::Field(TerminalIdentityIndex(20)),
            ],
        };
        execution
            .structural_host_atoms
            .insert(old_opaque_place.clone(), HostStructuralPayload::Opaque(55))
            .unwrap();

        let (mut binding, mut buffer) =
            make_binding_and_buffer(&execution, PlaceId::new(1).unwrap(), &referent, Vec::new());
        buffer
            .replace(vec![
                TerminalBoundaryStorageValue {
                    path: Vec::new(),
                    contents: TerminalStorageContents::Case(case_b),
                },
                TerminalBoundaryStorageValue {
                    path: vec![Path::Case(case_b), Path::Field(new_bytes_field)],
                    contents: TerminalStorageContents::Bytes(Arc::from(b"hello".as_slice())),
                },
            ])
            .unwrap();
        stage(&execution, &buffer, &mut binding).unwrap();
        commit(&mut execution, binding).unwrap();

        assert_eq!(execution.require_case(&root_place).unwrap().case, case_b);
        assert!(
            execution
                .structural_byte_sequence_fields
                .get(&old_byte_cell)
                .is_none()
        );
        assert!(
            execution
                .structural_host_atoms
                .get(&old_opaque_place)
                .is_none()
        );
        let new_byte_cell = StructuralByteSequenceRuntimeField {
            parent: root_place,
            namespace: StructuralFieldNamespace::CasePayload,
            field: new_bytes_field,
        };
        assert_eq!(
            execution
                .structural_byte_sequence_fields
                .get(&new_byte_cell)
                .unwrap()
                .immutable()
                .unwrap()
                .bytes(),
            b"hello"
        );
        let _ = old_opaque_field;
    }

    #[test]
    fn case_replacement_linearly_transfers_existing_opaque_child_across_cases() {
        let sum_ty = StructuralTypeId::new(1).unwrap();
        let linear_opaque_ty = StructuralTypeId::new(2).unwrap();
        let case_a = StructuralCaseId::new(1).unwrap();
        let case_b = StructuralCaseId::new(2).unwrap();

        let mut program = empty_program();
        Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types
            .extend([
                structural_decl(
                    sum_ty,
                    StructuralMultiplicity::Linear,
                    true,
                    None,
                    StructuralTypeShape::Sum {
                        cases: vec![
                            case_decl(
                                1,
                                vec![field_decl(
                                    1,
                                    StructuralFieldType::Structural(linear_opaque_ty),
                                )],
                            ),
                            case_decl(
                                2,
                                vec![field_decl(
                                    2,
                                    StructuralFieldType::Structural(linear_opaque_ty),
                                )],
                            ),
                        ],
                    },
                ),
                structural_decl(
                    linear_opaque_ty,
                    StructuralMultiplicity::Linear,
                    true,
                    None,
                    StructuralTypeShape::Opaque,
                ),
            ]);
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let referent = TerminalStructuralValue::minted(21, sum_ty, Vec::new());
        let root_place = StructuralRuntimePlace::from(&referent);
        execution
            .structural_cases
            .insert(
                root_place.clone(),
                StructuralCaseContents {
                    structural_type: sum_ty,
                    case: case_a,
                },
            )
            .unwrap();
        let old_place = StructuralRuntimePlace {
            opaque_identity: 21,
            path: vec![
                StructuralPathSegment::Case(case_a),
                StructuralPathSegment::Field(TerminalIdentityIndex(10)),
            ],
        };
        let new_place = StructuralRuntimePlace {
            opaque_identity: 21,
            path: vec![
                StructuralPathSegment::Case(case_b),
                StructuralPathSegment::Field(TerminalIdentityIndex(20)),
            ],
        };
        execution
            .structural_host_atoms
            .insert(old_place.clone(), HostStructuralPayload::Opaque(9001))
            .unwrap();

        let (mut binding, mut buffer) =
            make_binding_and_buffer(&execution, PlaceId::new(1).unwrap(), &referent, Vec::new());
        buffer
            .replace(vec![TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: TerminalStorageContents::Case(case_b),
            }])
            .unwrap();
        stage(&execution, &buffer, &mut binding).unwrap();
        commit(&mut execution, binding).unwrap();

        assert_eq!(execution.require_case(&root_place).unwrap().case, case_b);
        assert!(execution.structural_host_atoms.get(&old_place).is_none());
        assert!(matches!(
            execution.structural_host_atoms.get(&new_place),
            Some(HostStructuralPayload::Opaque(9001))
        ));
    }

    #[test]
    fn case_replacement_establishes_authorized_host_backed_opaque_child() {
        let sum_ty = StructuralTypeId::new(1).unwrap();
        let host_opaque_ty = StructuralTypeId::new(2).unwrap();
        let carrier_ty = StructuralTypeId::new(3).unwrap();
        let case_a = StructuralCaseId::new(1).unwrap();
        let case_b = StructuralCaseId::new(2).unwrap();

        let mut program = empty_program();
        Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types
            .extend([
                structural_decl(
                    sum_ty,
                    StructuralMultiplicity::Affine,
                    false,
                    None,
                    StructuralTypeShape::Sum {
                        cases: vec![
                            case_decl(1, Vec::new()),
                            case_decl(
                                2,
                                vec![field_decl(
                                    1,
                                    StructuralFieldType::Structural(host_opaque_ty),
                                )],
                            ),
                        ],
                    },
                ),
                structural_decl(
                    host_opaque_ty,
                    StructuralMultiplicity::Affine,
                    false,
                    Some(carrier_ty),
                    StructuralTypeShape::Opaque,
                ),
                structural_decl(
                    carrier_ty,
                    StructuralMultiplicity::Unrestricted,
                    false,
                    None,
                    StructuralTypeShape::Opaque,
                ),
            ]);
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let referent = TerminalStructuralValue::minted(31, sum_ty, Vec::new());
        let root_place = StructuralRuntimePlace::from(&referent);
        execution
            .structural_cases
            .insert(
                root_place.clone(),
                StructuralCaseContents {
                    structural_type: sum_ty,
                    case: case_a,
                },
            )
            .unwrap();

        let (mut binding, mut buffer) =
            make_binding_and_buffer(&execution, PlaceId::new(1).unwrap(), &referent, Vec::new());
        buffer
            .replace(vec![
                TerminalBoundaryStorageValue {
                    path: Vec::new(),
                    contents: TerminalStorageContents::Case(case_b),
                },
                TerminalBoundaryStorageValue {
                    path: vec![
                        Path::Case(case_b),
                        Path::Field(StructuralFieldId::new(1).unwrap()),
                    ],
                    contents: host_address_contents(0xBEEF_1234),
                },
            ])
            .unwrap();
        stage(&execution, &buffer, &mut binding).unwrap();
        commit(&mut execution, binding).unwrap();

        assert_eq!(execution.require_case(&root_place).unwrap().case, case_b);
        let new_place = StructuralRuntimePlace {
            opaque_identity: 31,
            path: vec![
                StructuralPathSegment::Case(case_b),
                StructuralPathSegment::Field(TerminalIdentityIndex(10)),
            ],
        };
        assert!(matches!(
            execution.structural_host_atoms.get(&new_place),
            Some(HostStructuralPayload::Opaque(0xBEEF_1234))
        ));
    }

    #[test]
    fn case_replacement_rejects_dropping_linear_claimed_or_loaned_children_without_mutation() {
        let sum_ty = StructuralTypeId::new(1).unwrap();
        let linear_opaque_ty = StructuralTypeId::new(2).unwrap();
        let affine_opaque_ty = StructuralTypeId::new(3).unwrap();
        let case_linear = StructuralCaseId::new(1).unwrap();
        let case_affine = StructuralCaseId::new(2).unwrap();
        let case_bytes = StructuralCaseId::new(3).unwrap();
        let case_empty = StructuralCaseId::new(4).unwrap();

        let build_execution = || {
            let mut program = empty_program();
            Arc::get_mut(&mut program)
                .unwrap()
                .fixture_module_mut()
                .types
                .structural_types
                .extend([
                    structural_decl(
                        sum_ty,
                        StructuralMultiplicity::Affine,
                        false,
                        None,
                        StructuralTypeShape::Sum {
                            cases: vec![
                                case_decl(
                                    1,
                                    vec![field_decl(
                                        1,
                                        StructuralFieldType::Structural(linear_opaque_ty),
                                    )],
                                ),
                                case_decl(
                                    2,
                                    vec![field_decl(
                                        2,
                                        StructuralFieldType::Structural(affine_opaque_ty),
                                    )],
                                ),
                                case_decl(
                                    3,
                                    vec![field_decl(
                                        3,
                                        StructuralFieldType::ByteSequence(
                                            ByteSequenceCarrier::BoundedOwned { capacity: 8 },
                                        ),
                                    )],
                                ),
                                case_decl(4, Vec::new()),
                            ],
                        },
                    ),
                    structural_decl(
                        linear_opaque_ty,
                        StructuralMultiplicity::Linear,
                        true,
                        None,
                        StructuralTypeShape::Opaque,
                    ),
                    structural_decl(
                        affine_opaque_ty,
                        StructuralMultiplicity::Affine,
                        false,
                        None,
                        StructuralTypeShape::Opaque,
                    ),
                ]);
            TerminalExecution::start_with_program(
                program,
                &[],
                crate::TerminalStructuralInputs::default(),
                None,
                None,
            )
            .unwrap()
        };

        // 1) Dropping a linear opaque child rejects and leaves storage unchanged.
        {
            let mut execution = build_execution();
            let referent = TerminalStructuralValue::minted(41, sum_ty, Vec::new());
            let root = StructuralRuntimePlace::from(&referent);
            execution
                .structural_cases
                .insert(
                    root.clone(),
                    StructuralCaseContents {
                        structural_type: sum_ty,
                        case: case_linear,
                    },
                )
                .unwrap();
            let child = StructuralRuntimePlace {
                opaque_identity: 41,
                path: vec![
                    StructuralPathSegment::Case(case_linear),
                    StructuralPathSegment::Field(TerminalIdentityIndex(10)),
                ],
            };
            execution
                .structural_host_atoms
                .insert(child.clone(), HostStructuralPayload::Opaque(77))
                .unwrap();
            let (mut binding, mut buffer) = make_binding_and_buffer(
                &execution,
                PlaceId::new(1).unwrap(),
                &referent,
                Vec::new(),
            );
            buffer
                .replace(vec![TerminalBoundaryStorageValue {
                    path: Vec::new(),
                    contents: TerminalStorageContents::Case(case_empty),
                }])
                .unwrap();
            assert!(stage(&execution, &buffer, &mut binding).is_err());
            assert_eq!(execution.require_case(&root).unwrap().case, case_linear);
            assert!(matches!(
                execution.structural_host_atoms.get(&child),
                Some(HostStructuralPayload::Opaque(77))
            ));
        }

        // 2) Dropping a claimed affine opaque child rejects.
        {
            let mut execution = build_execution();
            let owner_place = PlaceId::new(1).unwrap();
            let referent = TerminalStructuralValue::minted(42, sum_ty, Vec::new());
            let root = StructuralRuntimePlace::from(&referent);
            execution
                .structural_values
                .insert(owner_place, referent.clone())
                .unwrap();
            execution
                .structural_cases
                .insert(
                    root.clone(),
                    StructuralCaseContents {
                        structural_type: sum_ty,
                        case: case_affine,
                    },
                )
                .unwrap();
            execution.live_claims.insert(
                ClaimId::new(1).unwrap(),
                LiveClaim::at(
                    owner_place,
                    vec![
                        StructuralPathSegment::Case(case_affine),
                        StructuralPathSegment::Field(TerminalIdentityIndex(20)),
                    ],
                    StructuralMultiplicity::Linear,
                ),
            );
            let (mut binding, mut buffer) =
                make_binding_and_buffer(&execution, owner_place, &referent, Vec::new());
            buffer
                .replace(vec![TerminalBoundaryStorageValue {
                    path: Vec::new(),
                    contents: TerminalStorageContents::Case(case_empty),
                }])
                .unwrap();
            assert!(stage(&execution, &buffer, &mut binding).is_err());
            assert_eq!(execution.require_case(&root).unwrap().case, case_affine);
        }

        // 3) Dropping a loaned affine opaque child rejects.
        {
            let mut execution = build_execution();
            let referent = TerminalStructuralValue::minted(43, sum_ty, Vec::new());
            let root = StructuralRuntimePlace::from(&referent);
            execution
                .structural_cases
                .insert(
                    root.clone(),
                    StructuralCaseContents {
                        structural_type: sum_ty,
                        case: case_affine,
                    },
                )
                .unwrap();
            let loaned_child = TerminalStructuralValue {
                opaque_identity: 43,
                structural_type: affine_opaque_ty,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                path: vec![
                    StructuralPathSegment::Case(case_affine),
                    StructuralPathSegment::Field(TerminalIdentityIndex(20)),
                ],
            };
            execution
                .reference_referents
                .insert(
                    StructuralRuntimePlace {
                        opaque_identity: 99,
                        path: Vec::new(),
                    },
                    ReferenceReferent::from_view(loaned_child),
                )
                .unwrap();
            let (mut binding, mut buffer) = make_binding_and_buffer(
                &execution,
                PlaceId::new(1).unwrap(),
                &referent,
                Vec::new(),
            );
            buffer
                .replace(vec![TerminalBoundaryStorageValue {
                    path: Vec::new(),
                    contents: TerminalStorageContents::Case(case_empty),
                }])
                .unwrap();
            assert!(stage(&execution, &buffer, &mut binding).is_err());
            assert_eq!(execution.require_case(&root).unwrap().case, case_affine);
        }

        // 4) Dropping a loaned ByteField rejects and leaves original bytes intact.
        {
            let mut execution = build_execution();
            let referent = TerminalStructuralValue::minted(44, sum_ty, Vec::new());
            let root = StructuralRuntimePlace::from(&referent);
            execution
                .structural_cases
                .insert(
                    root.clone(),
                    StructuralCaseContents {
                        structural_type: sum_ty,
                        case: case_bytes,
                    },
                )
                .unwrap();
            let byte_cell = StructuralByteSequenceRuntimeField {
                parent: root.clone(),
                namespace: StructuralFieldNamespace::CasePayload,
                field: StructuralFieldId::new(3).unwrap(),
            };
            execution
                .structural_byte_sequence_fields
                .insert(
                    byte_cell.clone(),
                    ByteSequenceBinding::Immutable(ByteSequenceView::new(
                        ByteSequenceStorage::copy(b"pinned", None).unwrap(),
                    )),
                )
                .unwrap();
            execution
                .byte_sequence_values
                .insert(
                    PlaceId::new(2).unwrap(),
                    ByteSequenceBinding::MutableField {
                        field: byte_cell.clone(),
                        capacity: 8,
                        parent_type: sum_ty,
                        referent: TerminalStructuralValue {
                            opaque_identity: 44,
                            structural_type: sum_ty,
                            qualifications: Vec::new(),
                            projected_qualifications: Vec::new(),
                            path: vec![
                                StructuralPathSegment::Case(case_bytes),
                                StructuralPathSegment::Field(TerminalIdentityIndex(30)),
                            ],
                        },
                        descriptor_home: None,
                    },
                )
                .unwrap();
            let (mut binding, mut buffer) = make_binding_and_buffer(
                &execution,
                PlaceId::new(1).unwrap(),
                &referent,
                Vec::new(),
            );
            buffer
                .replace(vec![TerminalBoundaryStorageValue {
                    path: Vec::new(),
                    contents: TerminalStorageContents::Case(case_empty),
                }])
                .unwrap();
            assert!(stage(&execution, &buffer, &mut binding).is_err());
            assert_eq!(execution.require_case(&root).unwrap().case, case_bytes);
            assert_eq!(
                execution
                    .structural_byte_sequence_fields
                    .get(&byte_cell)
                    .unwrap()
                    .immutable()
                    .unwrap()
                    .bytes(),
                b"pinned"
            );
        }
    }

    #[test]
    fn case_replacement_rejects_duplicating_one_opaque_child_across_two_fields() {
        let sum_ty = StructuralTypeId::new(1).unwrap();
        let opaque_ty = StructuralTypeId::new(2).unwrap();
        let case_one = StructuralCaseId::new(1).unwrap();
        let case_two = StructuralCaseId::new(2).unwrap();

        let mut program = empty_program();
        Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types
            .extend([
                structural_decl(
                    sum_ty,
                    StructuralMultiplicity::Affine,
                    false,
                    None,
                    StructuralTypeShape::Sum {
                        cases: vec![
                            case_decl(
                                1,
                                vec![field_decl(1, StructuralFieldType::Structural(opaque_ty))],
                            ),
                            case_decl(
                                2,
                                vec![
                                    field_decl(2, StructuralFieldType::Structural(opaque_ty)),
                                    field_decl(3, StructuralFieldType::Structural(opaque_ty)),
                                ],
                            ),
                        ],
                    },
                ),
                structural_decl(
                    opaque_ty,
                    StructuralMultiplicity::Affine,
                    false,
                    None,
                    StructuralTypeShape::Opaque,
                ),
            ]);
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let referent = TerminalStructuralValue::minted(51, sum_ty, Vec::new());
        let root = StructuralRuntimePlace::from(&referent);
        execution
            .structural_cases
            .insert(
                root.clone(),
                StructuralCaseContents {
                    structural_type: sum_ty,
                    case: case_one,
                },
            )
            .unwrap();
        let old_place = StructuralRuntimePlace {
            opaque_identity: 51,
            path: vec![
                StructuralPathSegment::Case(case_one),
                StructuralPathSegment::Field(TerminalIdentityIndex(10)),
            ],
        };
        execution
            .structural_host_atoms
            .insert(old_place.clone(), HostStructuralPayload::Opaque(123))
            .unwrap();

        let (mut binding, mut buffer) =
            make_binding_and_buffer(&execution, PlaceId::new(1).unwrap(), &referent, Vec::new());
        buffer
            .replace(vec![TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: TerminalStorageContents::Case(case_two),
            }])
            .unwrap();
        assert!(stage(&execution, &buffer, &mut binding).is_err());
        assert_eq!(execution.require_case(&root).unwrap().case, case_one);
        assert!(matches!(
            execution.structural_host_atoms.get(&old_place),
            Some(HostStructuralPayload::Opaque(123))
        ));
    }

    #[test]
    fn case_replacement_rejects_forging_unauthorized_opaque_child_from_raw_bytes() {
        let sum_ty = StructuralTypeId::new(1).unwrap();
        let unauthorized_opaque_ty = StructuralTypeId::new(2).unwrap();
        let authorized_opaque_ty = StructuralTypeId::new(3).unwrap();
        let carrier_ty = StructuralTypeId::new(4).unwrap();
        let case_empty = StructuralCaseId::new(1).unwrap();
        let case_unauthorized = StructuralCaseId::new(2).unwrap();
        let case_authorized = StructuralCaseId::new(3).unwrap();

        let mut program = empty_program();
        Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types
            .extend([
                structural_decl(
                    sum_ty,
                    StructuralMultiplicity::Affine,
                    false,
                    None,
                    StructuralTypeShape::Sum {
                        cases: vec![
                            case_decl(1, Vec::new()),
                            case_decl(
                                2,
                                vec![field_decl(
                                    1,
                                    StructuralFieldType::Structural(unauthorized_opaque_ty),
                                )],
                            ),
                            case_decl(
                                3,
                                vec![field_decl(
                                    2,
                                    StructuralFieldType::Structural(authorized_opaque_ty),
                                )],
                            ),
                        ],
                    },
                ),
                structural_decl(
                    unauthorized_opaque_ty,
                    StructuralMultiplicity::Affine,
                    false,
                    None,
                    StructuralTypeShape::Opaque,
                ),
                structural_decl(
                    authorized_opaque_ty,
                    StructuralMultiplicity::Affine,
                    false,
                    Some(carrier_ty),
                    StructuralTypeShape::Opaque,
                ),
                structural_decl(
                    carrier_ty,
                    StructuralMultiplicity::Unrestricted,
                    false,
                    None,
                    StructuralTypeShape::Opaque,
                ),
            ]);
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let referent = TerminalStructuralValue::minted(61, sum_ty, Vec::new());
        let root = StructuralRuntimePlace::from(&referent);
        execution
            .structural_cases
            .insert(
                root.clone(),
                StructuralCaseContents {
                    structural_type: sum_ty,
                    case: case_empty,
                },
            )
            .unwrap();

        // Forging unauthorized opaque from raw bytes rejects.
        {
            let (mut binding, mut buffer) = make_binding_and_buffer(
                &execution,
                PlaceId::new(1).unwrap(),
                &referent,
                Vec::new(),
            );
            buffer
                .replace(vec![
                    TerminalBoundaryStorageValue {
                        path: Vec::new(),
                        contents: TerminalStorageContents::Case(case_unauthorized),
                    },
                    TerminalBoundaryStorageValue {
                        path: vec![
                            Path::Case(case_unauthorized),
                            Path::Field(StructuralFieldId::new(1).unwrap()),
                        ],
                        contents: TerminalStorageContents::Bytes(Arc::from(b"forged".as_slice())),
                    },
                ])
                .unwrap();
            assert!(stage(&execution, &buffer, &mut binding).is_err());
            assert_eq!(execution.require_case(&root).unwrap().case, case_empty);
        }

        // Forging unauthorized opaque from HostAddress without quotient_carrier rejects.
        {
            let (mut binding, mut buffer) = make_binding_and_buffer(
                &execution,
                PlaceId::new(1).unwrap(),
                &referent,
                Vec::new(),
            );
            buffer
                .replace(vec![
                    TerminalBoundaryStorageValue {
                        path: Vec::new(),
                        contents: TerminalStorageContents::Case(case_unauthorized),
                    },
                    TerminalBoundaryStorageValue {
                        path: vec![
                            Path::Case(case_unauthorized),
                            Path::Field(StructuralFieldId::new(1).unwrap()),
                        ],
                        contents: host_address_contents(0xDEAD_BEEF),
                    },
                ])
                .unwrap();
            assert!(stage(&execution, &buffer, &mut binding).is_err());
            assert_eq!(execution.require_case(&root).unwrap().case, case_empty);
        }

        // Forging even a quotient_carrier opaque from raw bytes (not HostAddress) rejects.
        {
            let (mut binding, mut buffer) = make_binding_and_buffer(
                &execution,
                PlaceId::new(1).unwrap(),
                &referent,
                Vec::new(),
            );
            buffer
                .replace(vec![
                    TerminalBoundaryStorageValue {
                        path: Vec::new(),
                        contents: TerminalStorageContents::Case(case_authorized),
                    },
                    TerminalBoundaryStorageValue {
                        path: vec![
                            Path::Case(case_authorized),
                            Path::Field(StructuralFieldId::new(2).unwrap()),
                        ],
                        contents: TerminalStorageContents::Bytes(Arc::from(b"raw".as_slice())),
                    },
                ])
                .unwrap();
            assert!(stage(&execution, &buffer, &mut binding).is_err());
            assert_eq!(execution.require_case(&root).unwrap().case, case_empty);
        }
    }

    #[test]
    fn case_replacement_rejects_new_byte_field_exceeding_capacity_or_failing_predicate() {
        let sum_ty = StructuralTypeId::new(1).unwrap();
        let case_empty = StructuralCaseId::new(1).unwrap();
        let case_bytes = StructuralCaseId::new(2).unwrap();
        let field_id = StructuralFieldId::new(1).unwrap();
        let utf8_predicates = ByteSequencePredicateSet::from_bits(1).unwrap();

        let mut program = empty_program();
        Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types
            .push(structural_decl(
                sum_ty,
                StructuralMultiplicity::Affine,
                false,
                None,
                StructuralTypeShape::Sum {
                    cases: vec![
                        case_decl(1, Vec::new()),
                        case_decl(
                            2,
                            vec![field_decl(
                                1,
                                StructuralFieldType::PredicateByteSequence {
                                    carrier: ByteSequenceCarrier::BoundedOwned { capacity: 4 },
                                    predicates: utf8_predicates,
                                },
                            )],
                        ),
                    ],
                },
            ));
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let referent = TerminalStructuralValue::minted(71, sum_ty, Vec::new());
        let root = StructuralRuntimePlace::from(&referent);
        execution
            .structural_cases
            .insert(
                root.clone(),
                StructuralCaseContents {
                    structural_type: sum_ty,
                    case: case_empty,
                },
            )
            .unwrap();

        // Exceeding BoundedOwned capacity (5 > 4) rejects without mutation.
        {
            let (mut binding, mut buffer) = make_binding_and_buffer(
                &execution,
                PlaceId::new(1).unwrap(),
                &referent,
                Vec::new(),
            );
            buffer
                .replace(vec![
                    TerminalBoundaryStorageValue {
                        path: Vec::new(),
                        contents: TerminalStorageContents::Case(case_bytes),
                    },
                    TerminalBoundaryStorageValue {
                        path: vec![Path::Case(case_bytes), Path::Field(field_id)],
                        contents: TerminalStorageContents::Bytes(Arc::from(b"12345".as_slice())),
                    },
                ])
                .unwrap();
            assert!(stage(&execution, &buffer, &mut binding).is_err());
            assert_eq!(execution.require_case(&root).unwrap().case, case_empty);
        }

        // Failing PredicateByteSequence predicate (invalid UTF-8) rejects without mutation.
        {
            let (mut binding, mut buffer) = make_binding_and_buffer(
                &execution,
                PlaceId::new(1).unwrap(),
                &referent,
                Vec::new(),
            );
            buffer
                .replace(vec![
                    TerminalBoundaryStorageValue {
                        path: Vec::new(),
                        contents: TerminalStorageContents::Case(case_bytes),
                    },
                    TerminalBoundaryStorageValue {
                        path: vec![Path::Case(case_bytes), Path::Field(field_id)],
                        contents: TerminalStorageContents::Bytes(Arc::from(
                            [0xFFu8, 0xFE].as_slice(),
                        )),
                    },
                ])
                .unwrap();
            assert!(stage(&execution, &buffer, &mut binding).is_err());
            assert_eq!(execution.require_case(&root).unwrap().case, case_empty);
        }
    }

    #[test]
    fn case_replacement_rejects_violating_normal_qualifications() {
        let sum_ty = StructuralTypeId::new(1).unwrap();
        let marker_ty = StructuralTypeId::new(2).unwrap();
        let case_a = StructuralCaseId::new(1).unwrap();
        let case_b = StructuralCaseId::new(2).unwrap();
        let domain = StructuralDomainId::new(1).unwrap();

        let mut program = empty_program();
        let types = &mut Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types;
        types.structural_types.extend([
            structural_decl(
                sum_ty,
                StructuralMultiplicity::Affine,
                false,
                None,
                StructuralTypeShape::Sum {
                    cases: vec![
                        case_decl(1, Vec::new()),
                        case_decl(
                            2,
                            vec![
                                field_decl(
                                    1,
                                    StructuralFieldType::ByteSequence(
                                        ByteSequenceCarrier::BoundedOwned { capacity: 8 },
                                    ),
                                ),
                                field_decl(2, StructuralFieldType::Structural(marker_ty)),
                            ],
                        ),
                    ],
                },
            ),
            structural_decl(
                marker_ty,
                StructuralMultiplicity::Unrestricted,
                false,
                None,
                StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
            ),
        ]);
        types.structural_domains.push(StructuralDomainDeclaration {
            subject_identity: Default::default(),
            access_policy: None,
            id: domain,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            carrier: marker_ty,
            required_memberships: None,
            complete_predicate_theory: false,
            predicate: None,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: None,
        });
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let mut referent = TerminalStructuralValue::minted(81, sum_ty, Vec::new());
        let root = StructuralRuntimePlace::from(&referent);
        execution
            .structural_cases
            .insert(
                root.clone(),
                StructuralCaseContents {
                    structural_type: sum_ty,
                    case: case_a,
                },
            )
            .unwrap();
        let projected_qualification = StructuralPathQualification {
            path: vec![
                StructuralPathSegment::Case(case_b),
                StructuralPathSegment::Field(TerminalIdentityIndex(20)),
            ]
            .into(),
            domain,
        };
        referent
            .projected_qualifications
            .push(projected_qualification.clone());
        let parameter = StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: sum_ty,
            access: StructuralAccess::MutableBorrow,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: vec![projected_qualification].into(),
            additional_input_qualifications: Vec::new().into(),
        };
        let mut boundary = idle_boundary();
        boundary.structural_parameters = vec![parameter.clone()];
        boundary.membership_ensures = vec![RuntimeDomainMembership::Structural {
            root: parameter.place,
            path: vec![
                Path::Case(case_b),
                Path::Field(StructuralFieldId::new(2).unwrap()),
            ],
            version: ContentPlaceVersion::Current,
            domain,
        }];
        let normal_qualifications = execution
            .capture_normal_qualifications(&referent, &parameter, &boundary, 0)
            .unwrap();
        let (mut binding, mut buffer) = make_binding_and_buffer(
            &execution,
            PlaceId::new(1).unwrap(),
            &referent,
            normal_qualifications,
        );
        buffer
            .replace(vec![
                TerminalBoundaryStorageValue {
                    path: Vec::new(),
                    contents: TerminalStorageContents::Case(case_b),
                },
                TerminalBoundaryStorageValue {
                    path: vec![
                        Path::Case(case_b),
                        Path::Field(StructuralFieldId::new(1).unwrap()),
                    ],
                    contents: TerminalStorageContents::Bytes(Arc::from(b"hi".as_slice())),
                },
            ])
            .unwrap();
        assert!(stage(&execution, &buffer, &mut binding).is_err());
        assert_eq!(execution.require_case(&root).unwrap().case, case_a);
    }
}
