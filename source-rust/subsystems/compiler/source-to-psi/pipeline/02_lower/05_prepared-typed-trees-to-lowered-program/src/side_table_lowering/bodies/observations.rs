//! Lower authenticated core calls to the same checked operations consumed
//! by both execution engines. Preserve the argument's loan and source.
use super::{BodyLowerer, Expression, ExpressionKind, SourceOrigin, ValueType};
use crate::{Unserved, refuse};
use language_core::ReferenceAccess;
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarBitOperation, ScalarType};
use symbol_resolved_trees::side_table::CoreObservation;
use syntax_trees::expression::TableCallExpression;
use terminal_check_tables::{Checked, Construct};

impl BodyLowerer<'_, '_> {
    pub(super) fn lower_core_observation(
        &mut self,
        operation: CoreObservation,
        call: &TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let machine = self.machine_id;
        let invalid = || {
            refuse(
                machine,
                Construct::Machine,
                Unserved::Call("core observation argument differs from its declaration"),
            )
        };
        let &[argument] = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
        else {
            return Err(invalid());
        };
        let mut operand = self.lower_expression(argument)?;
        let mut bit_operation = |mut operand: Expression, operation, width| {
            let integer = IntegerType::new(IntegerSign::Unsigned, width).map_err(|_| invalid())?;
            let result = ValueType::plain(ScalarType::Integer(integer));
            if operand.result != Some(result) {
                self.coerce_literal_expression(argument, &mut operand, result);
            }
            if !matches!(operand.result, Some(ValueType::Scalar(ScalarType::Integer(actual), _)) if actual == integer)
            {
                return Err(invalid());
            }
            Ok((
                ExpressionKind::IntegerBitOp {
                    operation,
                    operand: Box::new(operand),
                },
                result,
            ))
        };
        let (kind, result) = match operation {
            CoreObservation::Bytes(predicate) => {
                match &operand.kind {
                    ExpressionKind::Borrow {
                        access: ReferenceAccess::Shared,
                        ..
                    } => {}
                    ExpressionKind::Borrow { .. } => return Err(invalid()),
                    _ => {
                        operand = Expression {
                            source: operand.source,
                            result: operand.result,
                            call_context: None,
                            kind: ExpressionKind::Borrow {
                                place: Box::new(operand),
                                access: ReferenceAccess::Shared,
                                home: None,
                                window: None,
                            },
                        };
                    }
                }
                (
                    ExpressionKind::ByteSequencePredicate {
                        base: Box::new(operand),
                        predicate,
                    },
                    ValueType::plain(ScalarType::Boolean),
                )
            }
            CoreObservation::TrailingZeros(width) => {
                bit_operation(operand, ScalarBitOperation::TrailingZeros, width)?
            }
            CoreObservation::LeadingZeros(width) => {
                bit_operation(operand, ScalarBitOperation::LeadingZeros, width)?
            }
            CoreObservation::SwapBytes(width) => {
                bit_operation(operand, ScalarBitOperation::SwapBytes, width)?
            }
        };
        Ok(Expression {
            call_context: None,
            kind,
            result: Some(result),
            source,
        })
    }
}
