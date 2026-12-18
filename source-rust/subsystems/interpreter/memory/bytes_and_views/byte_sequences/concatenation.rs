// Executes `EstablishByteSequenceConcatenation` into a newly minted bounded owned byte sequence within its declared capacity.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::execution::{OperationFlow, TerminalExecution, operation_kind};
use crate::storage::byte_sequences::{ByteSequenceView, binding::ByteSequenceBinding};
use terminal_psi::{ByteSequenceCarrier, Operation, OperationKind, StructuralTypeShape};

impl TerminalExecution<'_> {
    pub(crate) fn execute_byte_sequence_concatenation(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => EstablishByteSequenceConcatenation { left, right, .. });
        let result = operation.result.structural().ok_or(malformed())?;
        let StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity }) =
            self.structural_declaration(result.structural_type)?.shape
        else {
            return Err(malformed());
        };
        let left = self.byte_sequence_operand_view(left)?;
        let right = self.byte_sequence_operand_view(right)?;
        let length = left.len().checked_add(right.len()).ok_or(malformed())?;
        if u64::try_from(length).map_err(|_| malformed())? > capacity {
            return Err(malformed());
        }
        let bytes = super::storage::ByteSequenceStorage::concat(
            left.bytes(),
            right.bytes(),
            self.account.as_ref(),
        )?;
        let value = TerminalStructuralValue::minted(
            self.local_structural_identities.allocate()?,
            result.structural_type,
            result.qualifications.clone(),
        );
        self.byte_sequence_values.insert(
            result.place,
            ByteSequenceBinding::Immutable(ByteSequenceView::new(bytes)),
        )?;
        self.structural_values.insert(result.place, value)?;
        Ok(OperationFlow::Advance)
    }
}
