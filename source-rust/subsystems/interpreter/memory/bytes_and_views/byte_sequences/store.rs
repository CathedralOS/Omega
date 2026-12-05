use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::byte_sequences::write::MutableByteSequenceStorage;
use semantic_vocabulary::IntegerValue;
use terminal_psi::{Operation, OperationKind, OperationResult};

impl TerminalExecution<'_> {
    pub(crate) fn execute_byte_sequence_store(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => ByteSequenceStore { destination, source, length, .. });
        if operation.result != OperationResult::Unit || source == destination {
            return Err(malformed());
        }
        let binding = self.byte_sequence_values.require(destination)?;
        let value = self.structural_value(*destination)?;
        let (owner, capacity) = match binding {
            ByteSequenceBinding::MutableField {
                field, capacity, ..
            } => {
                binding.validate_mutable_referent(self, value)?;
                (MutableByteSequenceStorage::Field(field.clone()), *capacity)
            }
            ByteSequenceBinding::MutableOwner { home, capacity, .. } => {
                binding.validate_mutable_referent(self, value)?;
                (MutableByteSequenceStorage::Owned(home.clone()), *capacity)
            }
            ByteSequenceBinding::Immutable(_) => {
                let (owner, _) = self.mutable_byte_sequence_storage(*destination)?;
                let terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity },
                ) = self.structural_declaration(value.structural_type)?.shape
                else {
                    return Err(malformed());
                };
                (owner, capacity)
            }
            ByteSequenceBinding::Representation(_) | ByteSequenceBinding::MutableArray { .. } => {
                return Err(malformed());
            }
        };
        let TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(length),
            ..
        } = self.values.get(length).ok_or(malformed())?
        else {
            return Err(malformed());
        };
        let bytes = self.byte_sequence_values.require(source)?.snapshot(self)?;
        if bytes.len() as u128 != *length || *length > u128::from(capacity) {
            return Err(malformed());
        }
        match owner {
            MutableByteSequenceStorage::Field(field) => {
                self.structural_byte_sequence_fields
                    .insert(field.clone(), ByteSequenceBinding::Immutable(bytes))?;
                self.invalidate_stored_provenance(&field.parent);
            }
            MutableByteSequenceStorage::Owned(home) => {
                *self.byte_owner_bytes_mut(&home)? = bytes.owned_snapshot();
            }
            MutableByteSequenceStorage::Array { .. }
            | MutableByteSequenceStorage::Representation(_) => return Err(malformed()),
        }
        Ok(())
    }
}
