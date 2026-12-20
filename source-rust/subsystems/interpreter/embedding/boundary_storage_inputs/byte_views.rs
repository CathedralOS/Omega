// Captures, validates, and commits original-residence byte-view loans
// (`TerminalBoundaryByteViewBuffer`), requiring explicit write acknowledgment on mutable borrows.

use super::{BoundaryStorageInputs, TerminalBoundaryStorageBuffer};
use crate::boundary::effects::TerminalEffectRejection;
use crate::boundary::effects::original_storage::TerminalOriginalStorageLoan;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::byte_arrays::storage::scalar_byte;
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::byte_sequences::{ByteSequenceView, OriginalByteArrayWindow};
use crate::storage::primitive_storage::{PrimitiveStorage, PrimitiveStorageEndpoint};
use std::sync::Arc;
use terminal_psi::{StructuralAccess, StructuralParameterDeclaration};
use terminal_semantics::descriptor_parameter_access;

#[derive(Debug)]
pub struct TerminalBoundaryByteViewBuffer {
    pub(crate) identity: Arc<()>, // Pointer-compared token pairing this buffer with its `BoundaryByteViewBinding`.
    pub(crate) argument_index: usize,
    pub(crate) access: StructuralAccess,
    length: u64,
    pub(crate) original_storage: Option<TerminalOriginalStorageLoan>, // Must be populated by `original_residence` before `validate_byte_views`.
    acknowledged: bool, // Mutable borrows require exactly one `acknowledge_original_write()` call from the host.
}

impl TerminalBoundaryByteViewBuffer {
    pub fn argument_index(&self) -> usize {
        self.argument_index
    }
    pub fn access(&self) -> StructuralAccess {
        self.access
    }
    pub fn length(&self) -> u64 {
        self.length
    }
    pub fn original_storage(&self) -> Option<&TerminalOriginalStorageLoan> {
        self.original_storage.as_ref()
    }
    pub fn acknowledge_original_write(&mut self) -> Result<(), TerminalEffectRejection> {
        if self.access != StructuralAccess::MutableBorrow
            || self.original_storage.is_none()
            || self.acknowledged
        {
            return Err(TerminalEffectRejection::new(
                "byte-view completion is not an unacknowledged original mutable loan",
            ));
        }
        self.acknowledged = true;
        Ok(())
    }
}

pub(crate) struct BoundaryByteViewBinding {
    identity: Arc<()>,
    pub(crate) argument_index: usize,
    pub(crate) access: StructuralAccess,
    pub(crate) source: ByteSequenceBinding,
    referent: TerminalStructuralValue,
    original: ByteSequenceStorage, // Pre-call byte snapshot checked for immutability on shared borrows.
    pub(crate) residents: Vec<std::rc::Rc<dyn crate::TerminalScalarBacking>>, // Raw-byte resident cells when not backed by an array window or provider representation.
}

impl BoundaryStorageInputs {
    pub(crate) fn capture_byte_view(
        &mut self,
        execution: &TerminalExecution,
        parameter: &StructuralParameterDeclaration,
        referent: &TerminalStructuralValue,
        source: &ByteSequenceBinding,
        argument_index: usize,
    ) -> Result<(), TerminalInterpretError> {
        let access = descriptor_parameter_access(parameter, execution.structural_types())
            .ok_or(malformed())?;
        if parameter.structural_type != referent.structural_type
            || !matches!(
                access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            )
            || access != source.access()
            || !parameter.projected_qualifications.is_empty()
            || (access == StructuralAccess::MutableBorrow
                && (!parameter.qualifications.is_empty()
                    || !referent.qualifications.is_empty()
                    || !referent.projected_qualifications.is_empty()))
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "original byte-view capture requires its exact readable access and qualification scope",
            ));
        }
        let length = execution.byte_descriptor_length(source, referent)?;
        let bytes = match source {
            ByteSequenceBinding::Immutable(bytes) => {
                ByteSequenceStorage::copy(bytes.bytes(), execution.account.as_ref())?
            }
            ByteSequenceBinding::MutableArray {
                array,
                offset,
                length,
                ..
            } => {
                let start = usize::try_from(*offset).map_err(|_| malformed())?;
                let end = usize::try_from(offset.checked_add(*length).ok_or(malformed())?)
                    .map_err(|_| malformed())?;
                let view = execution.stored_byte_array_read_view(array, start, end)?;
                ByteSequenceStorage::from_values(
                    view.len(),
                    (0..view.len()).map(|index| view.read(index)),
                    execution.account.as_ref(),
                )?
            }
            ByteSequenceBinding::Representation(_) => {
                let read = source.read_view(execution)?;
                ByteSequenceStorage::from_values(
                    read.len(),
                    (0..read.len()).map(|index| read.read(index)),
                    execution.account.as_ref(),
                )?
            }
            ByteSequenceBinding::MutableField { .. } | ByteSequenceBinding::MutableOwner { .. } => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "original byte-view capture does not support a replaceable bounded byte owner",
                ));
            }
        };
        if u64::try_from(bytes.bytes().len()).ok() != Some(length) {
            return Err(malformed());
        }
        let identity = Arc::new(());
        self.buffers.push(TerminalBoundaryStorageBuffer::ByteView(
            TerminalBoundaryByteViewBuffer {
                identity: Arc::clone(&identity),
                argument_index,
                access,
                length,
                original_storage: None,
                acknowledged: false,
            },
        ));
        self.byte_views.push(BoundaryByteViewBinding {
            identity,
            argument_index,
            access,
            source: source.clone(),
            referent: referent.clone(),
            original: bytes,
            residents: Vec::new(),
        });
        Ok(())
    }

    pub(crate) fn validate_byte_views(
        &self,
        execution: &TerminalExecution,
    ) -> Result<(), TerminalInterpretError> {
        let mut byte_view_buffers = self.buffers.iter().filter_map(|buffer| match buffer {
            TerminalBoundaryStorageBuffer::ByteView(buffer) => Some(buffer),
            TerminalBoundaryStorageBuffer::Scalar(_)
            | TerminalBoundaryStorageBuffer::Structural(_) => None,
        });
        let mut matched_count = 0usize;
        for binding in &self.byte_views {
            let buffer = byte_view_buffers.next().ok_or(malformed())?;
            matched_count += 1;
            if !Arc::ptr_eq(&buffer.identity, &binding.identity)
                || buffer.argument_index != binding.argument_index
                || buffer.access != binding.access
                || buffer.original_storage.is_none()
                || buffer.length
                    != execution.byte_descriptor_length(&binding.source, &binding.referent)?
                || (buffer.access == StructuralAccess::MutableBorrow && !buffer.acknowledged)
            {
                return Err(malformed());
            }
            if let Some(array) = binding.array_window()? {
                if buffer.access == StructuralAccess::SharedBorrow
                    && binding.original.bytes().len() != array.length
                {
                    return Err(malformed());
                }
                let end = array.offset.checked_add(array.length).ok_or(malformed())?;
                let mut mutable_storage =
                    (buffer.access == StructuralAccess::MutableBorrow).then(|| PrimitiveStorage {
                        endpoint: PrimitiveStorageEndpoint::ArrayElement {
                            array: array.array.clone(),
                            index: 0,
                        },
                        encoding: None,
                    });
                for (relative, index) in (array.offset..end).enumerate() {
                    let current = execution.stored_byte_array_read(&array.array, index)?;
                    if buffer.access == StructuralAccess::SharedBorrow {
                        validate_shared_array_snapshot(
                            binding.original.bytes(),
                            array.length,
                            relative,
                            current,
                        )?;
                    }
                    if let Some(storage) = mutable_storage.as_mut() {
                        if let PrimitiveStorageEndpoint::ArrayElement {
                            index: element_index,
                            ..
                        } = &mut storage.endpoint
                        {
                            *element_index = index;
                        }
                        execution.validate_scalar_loan_qualifications(storage)?;
                    }
                }
            } else if binding.is_provider_representation()? {
                if buffer.access == StructuralAccess::SharedBorrow {
                    let read = binding.source.read_view(execution)?;
                    if read.len() != binding.original.bytes().len() {
                        return Err(malformed());
                    }
                    for (index, expected) in binding.original.bytes().iter().enumerate() {
                        if read.read(index)? != *expected {
                            return Err(malformed());
                        }
                    }
                }
            } else {
                if buffer.access != StructuralAccess::SharedBorrow
                    || binding.residents.len() != binding.original.bytes().len()
                {
                    return Err(malformed());
                }
                for (resident, expected) in binding.residents.iter().zip(binding.original.bytes()) {
                    let current = resident
                        .read()
                        .map_err(TerminalInterpretError::ResidentStorage)?;
                    if scalar_byte(&current)? != *expected {
                        return Err(malformed());
                    }
                }
            }
        }
        if matched_count != self.byte_views.len() || byte_view_buffers.next().is_some() {
            return Err(malformed());
        }
        Ok(())
    }

    pub(crate) fn commit_byte_views(
        &mut self,
        execution: &mut TerminalExecution,
    ) -> Result<(), TerminalInterpretError> {
        let mut byte_view_buffers = self.buffers.iter().filter_map(|buffer| match buffer {
            TerminalBoundaryStorageBuffer::ByteView(buffer) => Some(buffer),
            TerminalBoundaryStorageBuffer::Scalar(_)
            | TerminalBoundaryStorageBuffer::Structural(_) => None,
        });
        for binding in &self.byte_views {
            let buffer = byte_view_buffers
                .next()
                .filter(|buffer| Arc::ptr_eq(&buffer.identity, &binding.identity))
                .ok_or(malformed())?;
            if binding.access != StructuralAccess::MutableBorrow {
                continue;
            }
            if binding.is_provider_representation()? {
                if !buffer.acknowledged {
                    return Err(malformed());
                }
                continue;
            }
            let array = binding.array_window()?.ok_or(malformed())?;
            if !buffer.acknowledged {
                return Err(malformed());
            }
            let end = array.offset.checked_add(array.length).ok_or(malformed())?;
            let mut storage = PrimitiveStorage {
                endpoint: PrimitiveStorageEndpoint::ArrayElement {
                    array: array.array.clone(),
                    index: 0,
                },
                encoding: None,
            };
            for index in array.offset..end {
                if let PrimitiveStorageEndpoint::ArrayElement {
                    index: element_index,
                    ..
                } = &mut storage.endpoint
                {
                    *element_index = index;
                }
                execution.record_original_scalar_write(&storage)?;
            }
        }
        Ok(())
    }
}

impl BoundaryByteViewBinding {
    pub(crate) fn entry_bytes(&self) -> &[u8] {
        self.original.bytes()
    }
    pub(crate) fn view_type(&self) -> semantic_vocabulary::StructuralTypeId {
        self.referent.structural_type
    }
    pub(crate) fn is_provider_representation(&self) -> Result<bool, TerminalInterpretError> {
        Ok(match &self.source {
            ByteSequenceBinding::Representation(view) => {
                view.provider_byte_window()?.is_some() || view.len() == 0
            }
            ByteSequenceBinding::Immutable(_)
            | ByteSequenceBinding::MutableArray { .. }
            | ByteSequenceBinding::MutableField { .. }
            | ByteSequenceBinding::MutableOwner { .. } => false,
        })
    }

    pub(crate) fn array_window(
        &self,
    ) -> Result<Option<OriginalByteArrayWindow>, TerminalInterpretError> {
        Ok(match &self.source {
            ByteSequenceBinding::Immutable(bytes) => bytes.original_array().cloned(),
            ByteSequenceBinding::MutableArray {
                array,
                array_type,
                offset,
                length,
                ..
            } => Some(OriginalByteArrayWindow {
                array: array.clone(),
                array_type: *array_type,
                offset: usize::try_from(*offset).map_err(|_| malformed())?,
                length: usize::try_from(*length).map_err(|_| malformed())?,
            }),
            ByteSequenceBinding::Representation(_) => None,
            ByteSequenceBinding::MutableField { .. } | ByteSequenceBinding::MutableOwner { .. } => {
                return Err(malformed());
            }
        })
    }

    pub(crate) fn raw_bytes(&self) -> Result<&ByteSequenceView, TerminalInterpretError> {
        match &self.source {
            ByteSequenceBinding::Immutable(bytes) if bytes.original_array().is_none() => Ok(bytes),
            ByteSequenceBinding::Immutable(_)
            | ByteSequenceBinding::Representation(_)
            | ByteSequenceBinding::MutableArray { .. }
            | ByteSequenceBinding::MutableField { .. }
            | ByteSequenceBinding::MutableOwner { .. } => Err(malformed()),
        }
    }
}

fn validate_shared_array_snapshot(
    expected: &[u8],
    window_length: usize,
    relative: usize,
    current: u8,
) -> Result<(), TerminalInterpretError> {
    if expected.len() != window_length || expected.get(relative) != Some(&current) {
        return Err(malformed());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_array_snapshot_validation_rejects_length_mismatch_without_panicking() {
        assert!(validate_shared_array_snapshot(&[10, 20], 2, 0, 10).is_ok());
        assert!(validate_shared_array_snapshot(&[10, 20], 2, 1, 20).is_ok());
        assert!(matches!(
            validate_shared_array_snapshot(&[10, 20], 2, 1, 99),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            validate_shared_array_snapshot(&[10], 2, 1, 20),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            validate_shared_array_snapshot(&[10, 20, 30], 2, 0, 10),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }
}
