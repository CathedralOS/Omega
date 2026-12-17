//! Lower authenticated core calls to the same checked operations consumed
//! by both execution engines. Preserve the argument's loan and source.
use super::{BodyLowerer, Expression, ExpressionKind, SourceOrigin, ValueType};
use crate::{Unserved, refuse};
use language_core::ReferenceAccess;
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarBitOperation, ScalarType};
use symbol_resolved_trees::side_table::CoreObservation;
use syntax_trees::expression::{ExpressionHandle, TableCallExpression};
use terminal_check_tables::{Checked, Construct, Refusal};

impl BodyLowerer<'_, '_> {
    pub(super) fn lower_core_observation(
        &mut self,
        operation: CoreObservation,
        call: &TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let arguments = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        let (kind, result) = match (operation, arguments) {
            (CoreObservation::Bytes(predicate), &[view]) => (
                ExpressionKind::ByteSequencePredicate {
                    base: self.byte_argument(view, ReferenceAccess::Shared)?,
                    predicate,
                },
                Some(ValueType::plain(ScalarType::Boolean)),
            ),
            (CoreObservation::LoadLittleEndian(bits), &[view, offset]) => (
                ExpressionKind::ByteWordLoad {
                    base: self.byte_argument(view, ReferenceAccess::Shared)?,
                    index: self.unsigned_argument(offset, 64)?,
                    bits,
                },
                Some(self.unsigned_type(bits)?),
            ),
            (CoreObservation::StoreLittleEndian(bits), &[view, offset, value]) => (
                ExpressionKind::ByteWordStore {
                    base: self.byte_argument(view, ReferenceAccess::Mutable)?,
                    index: self.unsigned_argument(offset, 64)?,
                    value: self.unsigned_argument(value, bits)?,
                    bits,
                },
                None,
            ),
            (operation, &[argument]) => {
                let (operation, bits) = match operation {
                    CoreObservation::TrailingZeros(bits) => {
                        (ScalarBitOperation::TrailingZeros, bits)
                    }
                    CoreObservation::LeadingZeros(bits) => (ScalarBitOperation::LeadingZeros, bits),
                    CoreObservation::SwapBytes(bits) => (ScalarBitOperation::SwapBytes, bits),
                    _ => return Err(self.invalid_core_argument()),
                };
                (
                    ExpressionKind::IntegerBitOp {
                        operation,
                        operand: self.unsigned_argument(argument, bits)?,
                    },
                    Some(self.unsigned_type(bits)?),
                )
            }
            _ => return Err(self.invalid_core_argument()),
        };
        Ok(Expression {
            call_context: None,
            kind,
            result,
            source,
        })
    }

    fn byte_argument(
        &mut self,
        handle: ExpressionHandle,
        expected: ReferenceAccess,
    ) -> Checked<Box<Expression>> {
        let operand = self.lower_expression(handle)?;
        match &operand.kind {
            ExpressionKind::Borrow { access, .. } if *access == expected => Ok(Box::new(operand)),
            ExpressionKind::Borrow { .. } => Err(self.invalid_core_argument()),
            _ => Ok(Box::new(Expression {
                source: operand.source,
                result: operand.result,
                call_context: None,
                kind: ExpressionKind::Borrow {
                    place: Box::new(operand),
                    access: expected,
                    home: None,
                    window: None,
                },
            })),
        }
    }

    fn unsigned_type(&self, bits: u16) -> Checked<ValueType> {
        let integer = IntegerType::new(IntegerSign::Unsigned, bits)
            .map_err(|_| self.invalid_core_argument())?;
        Ok(ValueType::plain(ScalarType::Integer(integer)))
    }

    fn unsigned_argument(
        &mut self,
        handle: ExpressionHandle,
        bits: u16,
    ) -> Checked<Box<Expression>> {
        let expected = self.unsigned_type(bits)?;
        let mut operand = self.lower_expression(handle)?;
        if operand.result != Some(expected) {
            self.coerce_literal_expression(handle, &mut operand, expected);
        }
        if operand.result.and_then(ValueType::scalar) != expected.scalar() {
            return Err(self.invalid_core_argument());
        }
        Ok(Box::new(operand))
    }

    fn invalid_core_argument(&self) -> Refusal {
        refuse(
            self.machine_id,
            Construct::Machine,
            Unserved::Call("core observation argument differs from its declaration"),
        )
    }
}
