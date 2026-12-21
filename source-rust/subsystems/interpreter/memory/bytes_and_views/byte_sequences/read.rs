// Read-only byte views over contiguous buffers, implicit zero spans, scalar cells, or representation element views.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::scalar_storage::ScalarCell;
use terminal_psi::StructuralArgument;

#[derive(Clone, Copy)]
enum ByteStorage<'storage> {
    Contiguous(&'storage [u8]),
    Zeroed(usize), // Materializes zeros on demand without allocating a backing buffer.
    Cells(&'storage [ScalarCell]),
    Representation {
        reader: &'storage dyn RepresentationByteReader, // Decouples read views from `TerminalExecution` so callers outside the engine can inspect bytes.
        view: &'storage crate::storage::element_views::ElementView,
    },
}

pub(crate) trait RepresentationByteReader {
    fn read_representation_byte(
        &self,
        view: &crate::storage::element_views::ElementView,
        index: usize,
    ) -> Result<u8, TerminalInterpretError>;
}

impl RepresentationByteReader for crate::engine::execution::TerminalExecution<'_> {
    fn read_representation_byte(
        &self,
        view: &crate::storage::element_views::ElementView,
        index: usize,
    ) -> Result<u8, TerminalInterpretError> {
        let scalar = self.read_element_view_scalar(
            view,
            index,
            &[],
            semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    8,
                )
                .map_err(|_| malformed())?,
            ),
        )?;
        crate::boundary::structural_inputs::byte_arrays::storage::scalar_byte(&scalar)
    }
}

#[derive(Clone, Copy)]
pub struct TerminalByteRead<'storage> {
    storage: ByteStorage<'storage>,
}

impl std::fmt::Debug for TerminalByteRead<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TerminalByteRead")
            .field("length", &self.len())
            .finish_non_exhaustive()
    }
}

impl PartialEq for TerminalByteRead<'_> {
    fn eq(&self, other: &Self) -> bool {
        // Fast-path identical storage shapes before falling back to byte-by-byte comparison across mixed representations.
        match (self.storage, other.storage) {
            (ByteStorage::Contiguous(left), ByteStorage::Contiguous(right)) => {
                return left == right;
            }
            (ByteStorage::Zeroed(left), ByteStorage::Zeroed(right)) => {
                return left == right;
            }
            (ByteStorage::Cells(left), ByteStorage::Cells(right)) if left == right => {
                return true;
            }
            _ => {}
        }
        self.len() == other.len()
            && (0..self.len()).all(|byte_index| {
                match (self.read(byte_index), other.read(byte_index)) {
                    (Ok(left), Ok(right)) => left == right,
                    _ => false,
                }
            })
    }
}

impl Eq for TerminalByteRead<'_> {}

impl<'storage> TerminalByteRead<'storage> {
    pub(crate) fn representation(
        reader: &'storage dyn RepresentationByteReader,
        view: &'storage crate::storage::element_views::ElementView,
    ) -> Self {
        Self {
            storage: ByteStorage::Representation { reader, view },
        }
    }

    pub(crate) fn contiguous(bytes: &'storage [u8]) -> Self {
        Self {
            storage: ByteStorage::Contiguous(bytes),
        }
    }

    pub(crate) fn zeroed(length: usize) -> Self {
        Self {
            storage: ByteStorage::Zeroed(length),
        }
    }

    pub(crate) fn cells(values: &'storage [ScalarCell]) -> Result<Self, TerminalInterpretError> {
        // Validate every cell up front so callers never observe a malformed scalar partway through reading or copying.
        for cell in values {
            crate::boundary::structural_inputs::byte_arrays::storage::scalar_byte(&cell.read()?)?;
        }
        Ok(Self {
            storage: ByteStorage::Cells(values),
        })
    }

    pub fn len(&self) -> usize {
        match self.storage {
            ByteStorage::Contiguous(bytes) => bytes.len(),
            ByteStorage::Zeroed(length) => length,
            ByteStorage::Cells(values) => values.len(),
            ByteStorage::Representation { view, .. } => view.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn read(&self, byte_index: usize) -> Result<u8, TerminalInterpretError> {
        match self.storage {
            ByteStorage::Contiguous(bytes) => bytes.get(byte_index).copied().ok_or(malformed()),
            ByteStorage::Zeroed(length) => (byte_index < length).then_some(0).ok_or(malformed()),
            ByteStorage::Representation { reader, view } => {
                reader.read_representation_byte(view, byte_index)
            }
            ByteStorage::Cells(values) => {
                let value = values.get(byte_index).ok_or(malformed())?.read()?;
                crate::boundary::structural_inputs::byte_arrays::storage::scalar_byte(&value)
            }
        }
    }

    pub fn copy_to(&self, destination: &mut [u8]) -> Result<(), TerminalInterpretError> {
        if destination.len() != self.len() {
            return Err(malformed());
        }
        match self.storage {
            ByteStorage::Contiguous(bytes) => destination.copy_from_slice(bytes),
            ByteStorage::Zeroed(_) => destination.fill(0),
            ByteStorage::Cells(values) => {
                for (cell, byte) in values.iter().zip(destination) {
                    *byte = crate::boundary::structural_inputs::byte_arrays::storage::scalar_byte(
                        &cell.read()?,
                    )?;
                }
            }
            ByteStorage::Representation { reader, view } => {
                for (byte_index, byte) in destination.iter_mut().enumerate() {
                    *byte = reader.read_representation_byte(view, byte_index)?;
                }
            }
        }
        Ok(())
    }
}

impl TerminalExecution<'_> {
    /// Resolve the source and validate its observed extent once for the entire word.
    pub(crate) fn byte_sequence_read(
        &self,
        source: &StructuralArgument,
        index: u64,
        observed_length: u64,
        width: usize,
    ) -> Result<u64, TerminalInterpretError> {
        let (selected, binding) = self.readable_byte_descriptor(source)?;
        if self.byte_descriptor_length(&binding, &selected)? != observed_length {
            return Err(malformed());
        }
        let start = usize::try_from(index).map_err(|_| malformed())?;
        let length = usize::try_from(observed_length).map_err(|_| malformed())?;
        match &binding {
            ByteSequenceBinding::MutableArray { array, offset, .. } => {
                let base = usize::try_from(*offset).map_err(|_| malformed())?;
                read_little_endian(start, length, width, |position| {
                    let absolute = base.checked_add(position).ok_or_else(malformed)?;
                    self.stored_byte_array_read(array, absolute)
                })
            }
            ByteSequenceBinding::MutableField { .. } | ByteSequenceBinding::MutableOwner { .. } => {
                let bytes = self.exclusive_owner_bytes(&binding)?.0.bytes();
                read_little_endian(start, length, width, |position| {
                    bytes.get(position).copied().ok_or_else(malformed)
                })
            }
            ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_) => {
                let view = binding.read_view(self)?;
                read_little_endian(start, length, width, |position| view.read(position))
            }
        }
    }
}

// Validate the complete access before consulting even the first scalar cell.
fn read_little_endian(
    start: usize,
    length: usize,
    width: usize,
    mut read_byte: impl FnMut(usize) -> Result<u8, TerminalInterpretError>,
) -> Result<u64, TerminalInterpretError> {
    if !matches!(width, 1 | 4 | 8) || start > length || width > length - start {
        return Err(malformed());
    }
    let mut word = [0u8; size_of::<u64>()];
    for (offset, byte) in word[..width].iter_mut().enumerate() {
        *byte = read_byte(start + offset)?;
    }
    Ok(u64::from_le_bytes(word))
}

#[cfg(test)]
mod tests {
    use super::{ByteStorage, TerminalByteRead};
    use crate::boundary::values::TerminalScalarValue;
    use crate::storage::scalar_storage::ScalarCell;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    #[test]
    fn word_reads_check_the_whole_window_and_only_visit_its_bytes() {
        let bytes = [0, 255, 0, 0, 128, 1, 2, 3, 4];
        for (width, expected) in [(1, 255), (4, 0x8000_00ff), (8, 0x0403_0201_8000_00ff)] {
            let mut next = 1;
            let word = super::read_little_endian(1, width + 1, width, |index| {
                assert_eq!(index, next);
                next += 1;
                Ok(bytes[index])
            })
            .unwrap();
            assert_eq!(word, expected);
            assert_eq!(next, 1 + width);
        }
        for (start, length, width) in [(0, 0, 1), (1, 4, 4), (usize::MAX, usize::MAX, 8), (0, 8, 2)]
        {
            assert!(
                super::read_little_endian(start, length, width, |_| {
                    panic!("invalid byte window reached storage")
                })
                .is_err()
            );
        }
        assert!(
            super::read_little_endian(1, 5, 4, |index| {
                if index == 4 {
                    Err(super::malformed())
                } else {
                    Ok(bytes[index])
                }
            })
            .is_err()
        );
    }

    fn scalar(byte: u128) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            value: IntegerValue::Unsigned(byte),
        }
    }

    #[test]
    fn byte_read_borrows_both_storage_representations_and_copies_only_on_request() {
        let backing = [4, 8, 15, 16];
        let scalar_backing = backing.map(|byte| ScalarCell::Local(scalar(u128::from(byte))));
        let contiguous = TerminalByteRead::contiguous(&backing[1..3]);
        let scalars = TerminalByteRead::cells(&scalar_backing[1..3]).unwrap();
        assert_eq!(contiguous, scalars);
        let ByteStorage::Contiguous(bytes) = contiguous.storage else {
            panic!("contiguous")
        };
        let ByteStorage::Cells(values) = scalars.storage else {
            panic!("scalars")
        };
        assert_eq!(bytes.as_ptr(), backing[1..].as_ptr());
        assert_eq!(values.as_ptr(), scalar_backing[1..].as_ptr());
        for view in [contiguous, scalars] {
            assert_eq!(view.len(), 2);
            assert_eq!(view.read(0).unwrap(), 8);
            assert_eq!(view.read(1).unwrap(), 15);
            assert!(view.read(2).is_err());
            let mut wrong_size = [99; 3];
            assert!(view.copy_to(&mut wrong_size).is_err());
            assert_eq!(wrong_size, [99; 3]);
            let mut output = [0; 2];
            view.copy_to(&mut output).unwrap();
            assert_eq!(output, [8, 15]);
        }
    }

    #[test]
    fn byte_read_checks_the_whole_window_before_exposing_malformed_scalars() {
        assert!(
            TerminalByteRead::cells(&[
                ScalarCell::Local(scalar(8)),
                ScalarCell::Local(scalar(256))
            ])
            .is_err()
        );
        assert!(
            TerminalByteRead::cells(&[ScalarCell::Local(TerminalScalarValue::Boolean(true))])
                .is_err()
        );
        for empty in [
            TerminalByteRead::contiguous(&[]),
            TerminalByteRead::cells(&[]).unwrap(),
        ] {
            assert!(empty.is_empty());
            assert!(empty.read(0).is_err());
            empty.copy_to(&mut []).unwrap();
        }
    }
}
