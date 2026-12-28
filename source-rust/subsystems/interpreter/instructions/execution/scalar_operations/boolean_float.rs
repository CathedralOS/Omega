// Evaluates IEEE-754 float constants, comparisons, fused multiply-add, scalar representation views, and boolean operations.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{OperationFlow, TerminalExecution, dispatched_operation};
use crate::engine::scalar_operations::{
    float_result_policy::operand_meaning_ref, ieee_float_compare,
    nearest_ieee_float_fused_multiply_add,
};
use semantic_vocabulary::ScalarType;
use terminal_psi::OperationKind;
use terminal_semantics::ScalarRepresentationViewPair;

impl TerminalExecution<'_> {
    pub(crate) fn execute_ieee_float_constant(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IeeeFloatConstant { value });
        if operation.result.scalar().ok_or_else(malformed)?.scalar_type
            != ScalarType::IeeeFloat(value.format())
        {
            return Err(malformed());
        }
        self.store_scalar(operation, TerminalScalarValue::IeeeFloat(value))
    }

    pub(crate) fn execute_ieee_float_compare(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IeeeFloatCompare { comparison, left, right });
        let left = self
            .values
            .get(&left)
            .ok_or(TerminalInterpretError::VerifiedValueMissing(left))?;
        let right = self
            .values
            .get(&right)
            .ok_or(TerminalInterpretError::VerifiedValueMissing(right))?;
        if left.scalar_type() != right.scalar_type() {
            return Err(malformed());
        }
        let left = operand_meaning_ref(left)?;
        let right = operand_meaning_ref(right)?;
        self.require_boolean_result(operation)?;
        self.store_scalar(
            operation,
            TerminalScalarValue::BooleanBits(
                ieee_float_compare(comparison, left, right),
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
        )
    }

    pub(crate) fn execute_scalar_representation_view(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => ScalarRepresentationView { operand, .. });
        let result = operation.result.scalar().ok_or_else(malformed)?;
        let source = self.scalar_value(operand)?;
        let source_type = source.scalar_type();
        let source_value = crate::boundary::values::scalar_view_value(&source)?;
        let viewed = ScalarRepresentationViewPair::classify(source_type, result.scalar_type)
            .and_then(|pair| pair.view(source_value))
            .ok_or(malformed())?;
        let value = crate::boundary::values::scalar_from_view(result.scalar_type, viewed)?;
        self.values.insert(result.id, value)?;
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_nearest_ieee_float_fused_multiply_add(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => NearestIeeeFloatFusedMultiplyAdd {
            left, right, addend
        });
        let Some(format) = operation
            .result
            .scalar()
            .ok_or_else(malformed)?
            .scalar_type
            .as_ieee_float()
        else {
            return Err(malformed());
        };
        let read = |id| {
            let operand = self
                .values
                .get(&id)
                .ok_or(TerminalInterpretError::VerifiedValueMissing(id))?;
            if operand.scalar_type() != ScalarType::IeeeFloat(format) {
                return Err(malformed());
            }
            operand_meaning_ref(operand)
        };
        let result = nearest_ieee_float_fused_multiply_add(
            format,
            read(left)?,
            read(right)?,
            read(addend)?,
            self.float_evaluation,
        );
        self.store_scalar(operation, result)
    }

    pub(crate) fn execute_boolean_constant(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => BooleanConstant { value });
        self.require_boolean_result(operation)?;
        self.store_scalar(
            operation,
            TerminalScalarValue::BooleanBits(value, semantic_vocabulary::BooleanWidth::BYTE),
        )
    }

    pub(crate) fn execute_boolean_not(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => BooleanNot { operand });
        self.require_boolean_result(operation)?;
        let &TerminalScalarValue::BooleanBits(value, _) = self
            .values
            .get(&operand)
            .ok_or(TerminalInterpretError::VerifiedValueMissing(operand))?
        else {
            return Err(malformed());
        };
        self.store_scalar(
            operation,
            TerminalScalarValue::BooleanBits(!value, semantic_vocabulary::BooleanWidth::BYTE),
        )
    }

    pub(crate) fn execute_boolean_equal(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => BooleanEqual { left, right });
        self.require_boolean_result(operation)?;
        let &TerminalScalarValue::BooleanBits(left, _) = self
            .values
            .get(&left)
            .ok_or(TerminalInterpretError::VerifiedValueMissing(left))?
        else {
            return Err(malformed());
        };
        let &TerminalScalarValue::BooleanBits(right, _) = self
            .values
            .get(&right)
            .ok_or(TerminalInterpretError::VerifiedValueMissing(right))?
        else {
            return Err(malformed());
        };
        self.store_scalar(
            operation,
            TerminalScalarValue::BooleanBits(
                left == right,
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
        )
    }
}
