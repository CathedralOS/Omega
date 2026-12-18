// Read-only byte views over contiguous buffers, implicit zero spans, scalar cells, or representation element views.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::storage::scalar_storage::ScalarCell;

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

#[cfg(test)]
mod tests {
    use super::{ByteStorage, TerminalByteRead};
    use crate::boundary::values::TerminalScalarValue;
    use crate::storage::scalar_storage::ScalarCell;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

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
