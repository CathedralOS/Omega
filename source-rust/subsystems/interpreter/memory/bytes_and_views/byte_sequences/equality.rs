// Executes `ByteSequenceEqual` by comparing the observed byte slices of both operands.

use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{OperationFlow, TerminalExecution, operation_kind};
use terminal_psi::{Operation, OperationKind};

impl TerminalExecution<'_> {
    pub(crate) fn execute_byte_sequence_equal(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => ByteSequenceEqual { left, right });
        self.require_boolean_result(operation)?;
        let left = self.byte_sequence_operand_view(left)?;
        let right = self.byte_sequence_operand_view(right)?;
        let verdict = left.bytes() == right.bytes();
        self.store_scalar(
            operation,
            TerminalScalarValue::BooleanBits(verdict, semantic_vocabulary::BooleanWidth::BYTE),
        )
    }
}
