// Mutable host byte-buffer staging (`TerminalBoundaryByteBuffer`), post-call
// capacity/scope validation, and writeback commit to guest byte storage.

use crate::boundary::effects::TerminalEffectRejection;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::ByteSequenceView;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use terminal_psi::StructuralAccess;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BoundaryByteWriteScope {
    View, // Fixed-length mutable window: host may overwrite bytes in place but cannot resize via `replace`.
    Owner, // Bounded owned sequence: host may resize up to `capacity` via `replace`.
}

#[derive(Debug)]
pub struct TerminalBoundaryByteBuffer {
    argument_index: usize,
    capacity: u64, // Exact required length when `scope == View`, or maximum inline capacity when `scope == Owner`.
    scope: BoundaryByteWriteScope,
    bytes: ByteSequenceStorage,
}

impl TerminalBoundaryByteBuffer {
    pub fn argument_index(&self) -> usize {
        self.argument_index
    }

    pub fn capacity(&self) -> u64 {
        self.capacity
    }

    pub fn bytes(&self) -> &[u8] {
        self.bytes.bytes()
    }

    pub fn bytes_mut(&mut self) -> &mut [u8] {
        self.bytes.bytes_mut()
    }

    pub fn replace(&mut self, bytes: &[u8]) -> Result<(), TerminalEffectRejection> {
        if self.scope != BoundaryByteWriteScope::Owner {
            return Err(TerminalEffectRejection::new(
                "boundary byte view grants no whole-field reaccess authority",
            ));
        }
        if bytes.len() as u128 > u128::from(self.capacity) {
            return Err(TerminalEffectRejection::new(
                "boundary byte replacement exceeds inline capacity",
            ));
        }
        self.bytes.replace(bytes).map_err(|reason| {
            TerminalEffectRejection::new(format!("boundary byte storage: {reason:?}"))
        })
    }
}

pub(crate) struct BoundaryByteBufferBinding {
    argument_index: usize,
    capacity: u64, // Rechecked against live storage on `validate` so guest backing cannot have shrunk or moved.
    scope: BoundaryByteWriteScope,
    source: ByteSequenceBinding,
}

fn checked_writeback_range(
    offset: usize,
    length: usize,
    backing_length: usize,
) -> Result<std::ops::Range<usize>, TerminalInterpretError> {
    let end = offset.checked_add(length).ok_or(malformed())?;
    if end > backing_length {
        return Err(malformed());
    }
    Ok(offset..end)
}

impl BoundaryByteBufferBinding {
    pub(crate) fn capture(
        execution: &TerminalExecution,
        argument_index: usize,
        source: &ByteSequenceBinding,
        scope: BoundaryByteWriteScope,
    ) -> Result<(Self, TerminalBoundaryByteBuffer), TerminalInterpretError> {
        let (bytes, capacity) = match source {
            ByteSequenceBinding::MutableArray {
                array,
                offset,
                length,
                ..
            } => {
                if scope != BoundaryByteWriteScope::View {
                    return Err(malformed());
                }
                source.validate_presented_referent(execution)?;
                let start = usize::try_from(*offset).map_err(|_| malformed())?;
                let end = usize::try_from(offset.checked_add(*length).ok_or(malformed())?)
                    .map_err(|_| malformed())?;
                let source = execution.stored_byte_array_read_view(array, start, end)?;
                let mut bytes =
                    ByteSequenceStorage::zeroed(source.len(), execution.account.as_ref())?;
                source.copy_to(bytes.bytes_mut())?;
                (bytes, *length)
            }
            ByteSequenceBinding::MutableField { .. } | ByteSequenceBinding::MutableOwner { .. } => {
                source.validate_presented_referent(execution)?;
                let (bytes, capacity) = execution.exclusive_owner_bytes(source)?;
                let length = u64::try_from(bytes.len()).map_err(|_| malformed())?;
                (
                    ByteSequenceStorage::copy(bytes.bytes(), execution.account.as_ref())?,
                    if scope == BoundaryByteWriteScope::View {
                        length
                    } else {
                        capacity
                    },
                )
            }
            ByteSequenceBinding::Representation(view)
                if view.access() == StructuralAccess::MutableBorrow =>
            {
                if scope != BoundaryByteWriteScope::View {
                    return Err(malformed());
                }
                source.validate_presented_referent(execution)?;
                let read = source.read_view(execution)?;
                let mut bytes =
                    ByteSequenceStorage::zeroed(read.len(), execution.account.as_ref())?;
                for (index, slot) in bytes.bytes_mut().iter_mut().enumerate() {
                    *slot = read.read(index)?;
                }
                let length = u64::try_from(view.len()).map_err(|_| malformed())?;
                (bytes, length)
            }
            ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_) => {
                return Err(malformed());
            }
        };
        Ok((
            Self {
                argument_index,
                capacity,
                scope,
                source: source.clone(),
            },
            TerminalBoundaryByteBuffer {
                argument_index,
                capacity,
                scope,
                bytes,
            },
        ))
    }

    pub(crate) fn validate(
        &self,
        execution: &TerminalExecution,
        buffer: &TerminalBoundaryByteBuffer,
    ) -> Result<(), TerminalInterpretError> {
        if buffer.argument_index != self.argument_index
            || buffer.capacity != self.capacity
            || buffer.scope != self.scope
            || buffer.bytes().len() as u128 > u128::from(self.capacity)
            || self.scope == BoundaryByteWriteScope::View
                && buffer.bytes().len() as u128 != u128::from(self.capacity)
        {
            return Err(malformed());
        }
        let current_capacity = match &self.source {
            ByteSequenceBinding::MutableArray {
                array,
                offset,
                length,
                ..
            } => {
                if self.scope != BoundaryByteWriteScope::View {
                    return Err(malformed());
                }
                self.source.validate_presented_referent(execution)?;
                let start = usize::try_from(*offset).map_err(|_| malformed())?;
                let end = usize::try_from(offset.checked_add(*length).ok_or(malformed())?)
                    .map_err(|_| malformed())?;
                let _ = execution.stored_byte_array_read_view(array, start, end)?;
                *length
            }
            ByteSequenceBinding::MutableField { .. } | ByteSequenceBinding::MutableOwner { .. } => {
                self.source.validate_presented_referent(execution)?;
                let (bytes, capacity) = execution.exclusive_owner_bytes(&self.source)?;
                let length = u64::try_from(bytes.len()).map_err(|_| malformed())?;
                if self.scope == BoundaryByteWriteScope::View {
                    length
                } else {
                    capacity
                }
            }
            ByteSequenceBinding::Representation(view)
                if view.access() == StructuralAccess::MutableBorrow =>
            {
                if self.scope != BoundaryByteWriteScope::View {
                    return Err(malformed());
                }
                self.source.validate_presented_referent(execution)?;
                let _ = view.provider_byte_window()?;
                u64::try_from(view.len()).map_err(|_| malformed())?
            }
            ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_) => {
                return Err(malformed());
            }
        };
        if current_capacity != self.capacity {
            return Err(malformed());
        }
        Ok(())
    }

    pub(crate) fn commit(
        self,
        execution: &mut TerminalExecution,
        buffer: TerminalBoundaryByteBuffer,
    ) -> Result<(), TerminalInterpretError> {
        if buffer.argument_index != self.argument_index
            || buffer.capacity != self.capacity
            || buffer.scope != self.scope
            || buffer.bytes().len() as u128 > u128::from(self.capacity)
            || (self.scope == BoundaryByteWriteScope::View
                && buffer.bytes().len() as u128 != u128::from(self.capacity))
        {
            return Err(malformed());
        }
        match self.source {
            ByteSequenceBinding::MutableArray {
                array,
                offset,
                length,
                ..
            } => {
                let start = usize::try_from(offset).map_err(|_| malformed())?;
                let expected_length = usize::try_from(length).map_err(|_| malformed())?;
                if buffer.bytes().len() != expected_length {
                    return Err(malformed());
                }
                let backing_length = execution.stored_byte_array_length(&array)?;
                let _ = checked_writeback_range(start, buffer.bytes().len(), backing_length)?;
                for (byte_offset, byte) in buffer.bytes().iter().copied().enumerate() {
                    execution.stored_byte_array_write(
                        &array,
                        start.checked_add(byte_offset).ok_or(malformed())?,
                        byte,
                    )?;
                }
            }
            ByteSequenceBinding::MutableField {
                field, capacity, ..
            } => {
                if buffer.bytes().len() as u128 > u128::from(capacity) {
                    return Err(malformed());
                }
                execution.require_guest_storage_mutation(&field.parent)?;
                execution.structural_byte_sequence_fields.insert(
                    field.clone(),
                    ByteSequenceBinding::Immutable(ByteSequenceView::new(buffer.bytes)),
                )?;
                execution.invalidate_stored_provenance(&field.parent);
            }
            ByteSequenceBinding::MutableOwner { home, capacity, .. } => {
                if buffer.bytes().len() as u128 > u128::from(capacity) {
                    return Err(malformed());
                }
                execution
                    .byte_owner_bytes_mut(&home)?
                    .replace_contents(ByteSequenceView::new(buffer.bytes));
            }
            ByteSequenceBinding::Representation(view)
                if view.access() == StructuralAccess::MutableBorrow =>
            {
                if let Some((allocation, offset, length)) = view.provider_byte_window()? {
                    if length != buffer.bytes().len() {
                        return Err(malformed());
                    }
                    let mut guard = execution
                        .provider_storage
                        .allocations
                        .get_mut(allocation)
                        .bytes_mut()
                        .ok_or_else(malformed)?
                        .write()
                        .map_err(TerminalInterpretError::ResidentStorage)?;
                    let range = checked_writeback_range(offset, length, guard.len())?;
                    let target = guard.get_mut(range).ok_or(malformed())?;
                    target.copy_from_slice(buffer.bytes());
                } else if !buffer.bytes().is_empty() {
                    return Err(malformed());
                }
            }
            ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_) => {
                return Err(malformed());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_empty_byte_view_is_still_a_loan() {
        let mut view = TerminalBoundaryByteBuffer {
            argument_index: 0,
            capacity: 0,
            scope: BoundaryByteWriteScope::View,
            bytes: ByteSequenceStorage::copy(b"", None).unwrap(),
        };
        let memory = crate::TerminalEffectMemory::Buffers {
            bytes: std::slice::from_mut(&mut view),
            storage: &mut [],
        };
        assert!(memory.require_empty().is_err());
    }

    #[test]
    fn writeback_range_rejects_overflow_and_backing_overrun() {
        assert_eq!(checked_writeback_range(2, 4, 6), Ok(2..6));
        assert_eq!(checked_writeback_range(6, 0, 6), Ok(6..6));
        assert!(matches!(
            checked_writeback_range(usize::MAX, 1, usize::MAX),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            checked_writeback_range(4, 3, 6),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }

    #[test]
    fn commit_page_backed_view_updates_only_the_borrowed_window() {
        use crate::boundary::values::TerminalStructuralValue;
        use crate::engine::calls::frames::tests::empty_program;
        use crate::storage::element_views::{ElementView, representation::RepresentationView};
        use crate::storage_providers::{ProviderStorageSlot, backing::ProviderBytes};
        use semantic_vocabulary::{
            IntegerSign, IntegerType, PlaceId, ScalarType, StructuralTypeId,
        };
        use std::sync::Arc;
        use terminal_semantics::{RepresentationElementLayout, RepresentationScalarLeaf};

        let mut execution = TerminalExecution::start_with_program(
            empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let allocation =
            execution
                .provider_storage
                .allocations
                .insert(ProviderStorageSlot::CoreBacking {
                    bytes: ProviderBytes::Owned(b"012345".to_vec()),
                });
        let layout = RepresentationElementLayout {
            size: 1,
            alignment: 1,
            leaves: vec![RepresentationScalarLeaf {
                path: Vec::new(),
                offset: 0,
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                ),
            }],
        };
        let view = ElementView::representation(
            RepresentationView::of_provider_bytes(allocation, 1, 4, layout).unwrap(),
            TerminalStructuralValue::minted(17, StructuralTypeId::new(1).unwrap(), Vec::new()),
            StructuralAccess::MutableBorrow,
            PlaceId::new(1).unwrap(),
        );
        let binding = BoundaryByteBufferBinding {
            argument_index: 0,
            capacity: 4,
            scope: BoundaryByteWriteScope::View,
            source: ByteSequenceBinding::Representation(Arc::new(view)),
        };
        let mut buffer = TerminalBoundaryByteBuffer {
            argument_index: 0,
            capacity: 4,
            scope: BoundaryByteWriteScope::View,
            bytes: ByteSequenceStorage::copy(b"page", None).unwrap(),
        };
        assert!(buffer.replace(b"larger").is_err());
        binding.commit(&mut execution, buffer).unwrap();
        let slot = execution.provider_storage.allocations.get(allocation);
        let bytes = slot.bytes().unwrap().read().unwrap();
        assert_eq!(&bytes[..], b"0page5");
    }

    #[test]
    fn commit_mutable_field_rejects_over_capacity_and_host_lent_parent() {
        use crate::boundary::values::{
            StructuralByteSequenceRuntimeField, StructuralRuntimePlace, TerminalStructuralValue,
        };
        use crate::engine::calls::frames::tests::empty_program;
        use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};

        let mut execution = TerminalExecution::start_with_program(
            empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let parent = StructuralRuntimePlace {
            opaque_identity: 11,
            path: Vec::new(),
        };
        let field = StructuralByteSequenceRuntimeField {
            parent: parent.clone(),
            namespace: crate::boundary::values::StructuralFieldNamespace::Member,
            field: StructuralFieldId::new(1).unwrap(),
        };
        execution
            .structural_byte_sequence_fields
            .insert(
                field.clone(),
                ByteSequenceBinding::Immutable(ByteSequenceView::new(
                    ByteSequenceStorage::copy(b"ok", None).unwrap(),
                )),
            )
            .unwrap();
        let source = ByteSequenceBinding::MutableField {
            field: field.clone(),
            capacity: 4,
            parent_type: StructuralTypeId::new(1).unwrap(),
            referent: TerminalStructuralValue::minted(
                11,
                StructuralTypeId::new(2).unwrap(),
                vec![],
            ),
            descriptor_home: None,
        };

        // Over-capacity buffer is rejected even if binding capacity was inflated.
        let binding_over = BoundaryByteBufferBinding {
            argument_index: 0,
            capacity: 8,
            scope: BoundaryByteWriteScope::Owner,
            source: source.clone(),
        };
        let buffer_over = TerminalBoundaryByteBuffer {
            argument_index: 0,
            capacity: 8,
            scope: BoundaryByteWriteScope::Owner,
            bytes: ByteSequenceStorage::copy(b"12345", None).unwrap(),
        };
        assert!(matches!(
            binding_over.commit(&mut execution, buffer_over),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));

        // Host-lent parent refuses guest byte-field writeback without overwriting.
        execution
            .component_lent_host_atoms
            .insert(parent.clone(), ())
            .unwrap();
        let binding_lent = BoundaryByteBufferBinding {
            argument_index: 0,
            capacity: 4,
            scope: BoundaryByteWriteScope::Owner,
            source: source.clone(),
        };
        let buffer_ok = TerminalBoundaryByteBuffer {
            argument_index: 0,
            capacity: 4,
            scope: BoundaryByteWriteScope::Owner,
            bytes: ByteSequenceStorage::copy(b"new", None).unwrap(),
        };
        assert!(matches!(
            binding_lent.commit(&mut execution, buffer_ok),
            Err(TerminalInterpretError::UnsupportedSemanticVariant(_))
        ));
        assert_eq!(
            execution
                .structural_byte_sequence_fields
                .require(&field)
                .unwrap()
                .immutable()
                .unwrap()
                .bytes(),
            b"ok"
        );

        // Once the host-lent guard is removed, valid writeback succeeds.
        execution.component_lent_host_atoms.remove(&parent);
        let binding_valid = BoundaryByteBufferBinding {
            argument_index: 0,
            capacity: 4,
            scope: BoundaryByteWriteScope::Owner,
            source,
        };
        let buffer_valid = TerminalBoundaryByteBuffer {
            argument_index: 0,
            capacity: 4,
            scope: BoundaryByteWriteScope::Owner,
            bytes: ByteSequenceStorage::copy(b"new", None).unwrap(),
        };
        binding_valid.commit(&mut execution, buffer_valid).unwrap();
        assert_eq!(
            execution
                .structural_byte_sequence_fields
                .require(&field)
                .unwrap()
                .immutable()
                .unwrap()
                .bytes(),
            b"new"
        );
    }
}
