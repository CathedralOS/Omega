//! Lower authenticated core calls to the same checked operations consumed
//! by both execution engines. Preserve the argument's loan and source.
use super::{
    BodyLowerer, Expression, ExpressionKind, SourceOrigin, StorageShape, ValueType,
    element_value_type_for_record,
};
use crate::lower::places::borrowed_access;
use crate::{Unserved, refuse};
use language_core::ReferenceAccess;
use language_core::sealed_intrinsics::CpuHintPrimitive;
use semantic_vocabulary::{
    IeeeFloatFormat, IntegerSign, IntegerType, ScalarBitOperation, ScalarType,
};
use symbol_resolved_trees::side_table::CoreObservation;
use syntax_trees::expression::{ExpressionHandle, TableCallExpression};
use terminal_check_tables::{Checked, Construct, Refusal};
use terminal_psi::ArrayExtent;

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
            (operation, &[destination, value]) => {
                let (primitive, element, length) = match operation {
                    CoreObservation::StoreStreamU8x16 => (
                        CpuHintPrimitive::StoreStreamU8x16,
                        self.unsigned_type(8)?,
                        16,
                    ),
                    CoreObservation::StoreStreamF32x8 => (
                        CpuHintPrimitive::StoreStreamF32x8,
                        ValueType::plain(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
                        8,
                    ),
                    _ => return Err(self.invalid_core_argument()),
                };
                let operands = vec![
                    self.array_loan(destination, ReferenceAccess::Mutable, element, length)?,
                    self.array_loan(value, ReferenceAccess::Shared, element, length)?,
                ];
                (
                    ExpressionKind::CpuHint {
                        primitive,
                        operands,
                    },
                    None,
                )
            }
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

    /// An explicit loan already names the array place. A stored reference must
    /// be followed before the replacement, so the write reaches its backing.
    fn array_loan(
        &mut self,
        handle: ExpressionHandle,
        expected: ReferenceAccess,
        expected_element: ValueType,
        expected_length: u64,
    ) -> Checked<Expression> {
        let operand = self.lower_expression(handle)?;
        let shape = |record| self.context.records.get(record).map(|record| &record.shape);
        let source = operand.source;
        let (place, home, window) = match operand.kind {
            ExpressionKind::Borrow {
                access,
                place,
                home,
                window,
            } if access == expected => (place, home, window),
            ExpressionKind::Borrow { .. } => return Err(self.invalid_core_argument()),
            _ => {
                let Some(ValueType::Record(record, ..)) = operand.result else {
                    return Err(self.invalid_core_argument());
                };
                let place = match (&operand.kind, shape(record)) {
                    (_, Some(StorageShape::Reference { referent, access }))
                        if *access == borrowed_access(expected) =>
                    {
                        Expression {
                            source,
                            call_context: None,
                            result: Some(ValueType::record(*referent)),
                            kind: ExpressionKind::Referent(Box::new(operand)),
                        }
                    }
                    (ExpressionKind::Slot(slot), Some(StorageShape::FixedArray { .. }))
                        if self.scope.borrowed_access(*slot) == Some(expected) =>
                    {
                        operand
                    }
                    _ => return Err(self.invalid_core_argument()),
                };
                (Box::new(place), None, None)
            }
        };
        let Some(ValueType::Record(record, ..)) = place.result else {
            return Err(self.invalid_core_argument());
        };
        let Some(StorageShape::FixedArray {
            element,
            qualification,
            length: ArrayExtent::Literal(length),
        }) = shape(record)
        else {
            return Err(self.invalid_core_argument());
        };
        if *length != expected_length
            || element_value_type_for_record(self.context, *element, *qualification)
                != Some(expected_element)
        {
            return Err(self.invalid_core_argument());
        }
        Ok(Expression {
            source,
            result: place.result,
            call_context: None,
            kind: ExpressionKind::Borrow {
                place,
                access: expected,
                home,
                window,
            },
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
