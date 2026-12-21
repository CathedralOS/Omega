// Executes length queries, indexed byte reads, and indexed byte stores on inline byte-sequence fields.

use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use terminal_psi::{Operation, OperationKind, OperationResult};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{TerminalExecution, operation_kind};

impl TerminalExecution<'_> {
    fn u64_type() -> Result<IntegerType, TerminalInterpretError> {
        IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| malformed())
    }

    pub(crate) fn execute_structural_byte_sequence_field_length(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => StructuralByteSequenceFieldLength { source, path, field });
        let Some(result) = operation.result.as_scalar() else {
            return Err(malformed());
        };
        let count_type = Self::u64_type()?;
        if result.scalar_type != ScalarType::Integer(count_type) {
            return Err(malformed());
        }
        let (source_field, capacity) = self.byte_field_length_home(*source, path, *field)?;
        let length = self.byte_field_length(&source_field)?;
        if capacity.is_some_and(|capacity| length > capacity) {
            return Err(malformed());
        }
        self.values.insert(
            result.id,
            TerminalScalarValue::Integer {
                scalar_type: count_type,
                value: IntegerValue::Unsigned(u128::from(length)),
            },
        )?;
        Ok(())
    }

    pub(crate) fn execute_structural_byte_sequence_field_byte_store(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => StructuralByteSequenceFieldByteStore {
            destination, path, field, index, value, length, ..
        });
        if operation.result != OperationResult::Unit {
            return Err(malformed());
        }
        let (destination_field, capacity) =
            self.resolve_structural_byte_sequence_field(*destination, path, *field, true)?;
        let count_type = Self::u64_type()?;
        let byte_type = crate::storage::primitive_storage::encoding::byte_integer_type()?;
        let byte_index = self.unsigned_integer_value(*index, count_type)?;
        let live_length = self.unsigned_integer_value(*length, count_type)?;
        let byte = self.unsigned_integer_value(*value, byte_type)?;
        if live_length > capacity || byte_index >= live_length {
            return Err(malformed());
        }
        let byte = u8::try_from(byte).map_err(|_| malformed())?;
        let byte_index = usize::try_from(byte_index).map_err(|_| malformed())?;
        self.require_guest_storage_mutation(&destination_field.parent)?;
        let bytes = self
            .structural_byte_sequence_fields
            .get_mut(&destination_field)
            .ok_or(TerminalInterpretError::VerifiedStructuralPlaceMissing(
                *destination,
            ))?
            .immutable_mut()?;
        if u64::try_from(bytes.len()).ok() != Some(live_length) {
            return Err(malformed());
        }
        bytes.replace_byte(byte_index, byte)?;
        self.invalidate_stored_provenance(&destination_field.parent);
        Ok(())
    }

    pub(crate) fn execute_structural_byte_sequence_field_read(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => StructuralByteSequenceFieldRead {
            source, path, field, index, length, ..
        });
        let Some(result) = operation.result.as_scalar() else {
            return Err(malformed());
        };
        let byte_type = crate::storage::primitive_storage::encoding::byte_integer_type()?;
        if result.scalar_type != ScalarType::Integer(byte_type) {
            return Err(malformed());
        }
        let (source_field, capacity) = self.readable_byte_field(*source, path, *field)?;
        let count_type = Self::u64_type()?;
        let byte_index = self.unsigned_integer_value(*index, count_type)?;
        let live_length = self.unsigned_integer_value(*length, count_type)?;
        if capacity.is_some_and(|capacity| live_length > capacity) || byte_index >= live_length {
            return Err(malformed());
        }
        let bytes = self.byte_field_read(&source_field)?;
        if u64::try_from(bytes.len()).ok() != Some(live_length) {
            return Err(malformed());
        }
        let byte_index = usize::try_from(byte_index).map_err(|_| malformed())?;
        let byte = bytes.read(byte_index)?;
        self.values.insert(
            result.id,
            crate::storage::primitive_storage::encoding::unsigned_byte_scalar(byte)?,
        )?;
        Ok(())
    }
}
