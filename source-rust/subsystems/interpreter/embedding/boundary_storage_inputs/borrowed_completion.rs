#![deny(clippy::wildcard_enum_match_arm)]
// Validates and stages completed borrowed structural buffers (in-place scalar
// updates or whole-subtree sum-case replacements) and commits them to execution state.

use super::{StructuralLoanBinding, TerminalBoundaryStructuralBuffer};
use crate::boundary::effects::scalar_loans::satisfies_source_restriction;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::record::storage::ConstructorStorage;
use crate::storage::structural_storage::contents::{
    self, StorageLeaf, StorageLeafKind, TerminalBoundaryStorageValue, TerminalStorageContents,
};
use semantic_vocabulary::CanonicalStructuralPathSegment;
use std::sync::Arc;
use terminal_psi::StructuralAccess;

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

fn visible_completion_leaves(leaves: &[StorageLeaf]) -> impl Iterator<Item = &StorageLeaf> {
    leaves.iter().filter(|leaf| {
        matches!(
            leaf.kind,
            StorageLeafKind::Scalar { .. } | StorageLeafKind::Case { .. }
        )
    })
}

// Count every returned value before staging, even after the first case change.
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
    let leaves = contents::describe(
        execution,
        &binding.referent,
        binding.access,
        Some(buffer.values.as_ref()),
    )?
    .leaves;
    let changed_case = completion_changes_case(&leaves, &binding.original, buffer.values.len())?;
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
    for (leaf, value) in visible_completion_leaves(&leaves).zip(buffer.values.iter()) {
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
    // `ConstructorStorage` while requiring every opaque child and byte field to
    // stay intact (no opaque/byte child may be created or dropped). Otherwise,
    // scalar writes apply directly to the pinned original endpoints.
    if changed_case {
        let mut remaining_new_leaves = leaves.as_slice();
        for old in &binding.leaves {
            let retained = match &old.kind {
                StorageLeafKind::Opaque { declaration, .. } => advance_sorted_by_path(
                    &mut remaining_new_leaves,
                    &old.path,
                    |leaf| leaf.path.as_slice(),
                )
                .is_some_and(|leaf| {
                    matches!(&leaf.kind, StorageLeafKind::Opaque { declaration: current, .. } if current == declaration)
                }),
                StorageLeafKind::ByteField { declaration, .. } => advance_sorted_by_path(
                    &mut remaining_new_leaves,
                    &old.path,
                    |leaf| leaf.path.as_slice(),
                )
                .is_some_and(|leaf| {
                    matches!(&leaf.kind, StorageLeafKind::ByteField { declaration: current, .. } if current == declaration)
                }),
                StorageLeafKind::Scalar { .. }
                | StorageLeafKind::Case { .. }
                | StorageLeafKind::ByteArray { .. }
                | StorageLeafKind::EmptyScalarArray { .. } => true,
            };
            if !retained {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "case replacement cannot yet transfer or remove opaque child storage",
                ));
            }
        }
        let mut remaining_old_leaves = binding.leaves.as_slice();
        let mut byte_array_value_cursor = 0usize;
        for leaf in &leaves {
            match &leaf.kind {
                StorageLeafKind::Opaque {
                    destination,
                    declaration,
                } => {
                    let matched = advance_sorted_by_path(
                        &mut remaining_old_leaves,
                        &leaf.path,
                        |old| old.path.as_slice(),
                    )
                    .is_some_and(|old| {
                        matches!(&old.kind, StorageLeafKind::Opaque { declaration: original, .. } if original == declaration)
                    });
                    if !matched {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "case replacement cannot establish new opaque child storage",
                        ));
                    }
                    staged.retain_replacement_subtree(execution, destination)?;
                }
                StorageLeafKind::ByteField {
                    parent,
                    field,
                    declaration,
                } => {
                    let matched = advance_sorted_by_path(
                        &mut remaining_old_leaves,
                        &leaf.path,
                        |old| old.path.as_slice(),
                    )
                    .is_some_and(|old| {
                        matches!(&old.kind, StorageLeafKind::ByteField { declaration: original, .. } if original == declaration)
                    });
                    if !matched {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "case replacement lacks a semantic codec for new byte fields",
                        ));
                    }
                    let namespace = if matches!(
                        leaf.path.iter().rev().nth(1),
                        Some(CanonicalStructuralPathSegment::Case(_))
                    ) {
                        crate::boundary::values::StructuralFieldNamespace::CasePayload
                    } else {
                        crate::boundary::values::StructuralFieldNamespace::Member
                    };
                    staged.retain_byte_field(execution, parent, *field, namespace)?;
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
