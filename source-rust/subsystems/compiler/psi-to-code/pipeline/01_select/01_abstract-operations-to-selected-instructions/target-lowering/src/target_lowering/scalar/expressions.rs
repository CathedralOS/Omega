// Defines `KnownScalar`/`KnownInteger` lowering values, scalar ABI shapes and
// parameter locations, and boolean/integer comparison lowering gated by
// `allow_scalar_cleanup`.

use crate::target_lowering::LoweringError;
use crate::target_lowering::control_flow::observations::ScalarValues;
use abstract_operations::AbstractParameter;
use calling_conventions::{ValueLocation, ValuePlacement, ValueShape};
use semantic_vocabulary::{
    BooleanWidth, IntegerSign, IntegerType, IntegerValue, OperationId, ScalarType, ValueId,
};
use target_operations::{
    ScalarParameterLocation, TargetBooleanExpression, TargetBooleanOperand,
    TargetIntegerExpression, TargetIntegerOperand, TargetScalarExpression,
};

pub(crate) fn scalar_shape(
    value: ValueId,
    scalar_type: ScalarType,
    require_native_parameter: bool,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
) -> Result<ValueShape, LoweringError> {
    // Native geometry belongs to the original artifact. A concrete raw
    // descriptor cannot recover membership missing from its retained catalog.
    let scalar_type = types
        .closed_scalar(scalar_type)
        .ok_or(LoweringError::ValueTypeMismatch(value))?;
    if require_native_parameter {
        return ValueShape::for_internal_scalar(scalar_type).ok_or_else(|| {
            match scalar_type.as_integer() {
                Some(integer) => LoweringError::ParameterWidthNotNativelySupported {
                    value,
                    bits: integer.bits(),
                },
                None => LoweringError::ValueTypeMismatch(value),
            }
        });
    }
    let bytes = match scalar_type {
        semantic_vocabulary::ClosedScalarType::Callable(_) => 8,
        semantic_vocabulary::ClosedScalarType::UnsizedBoolean => 1,
        semantic_vocabulary::ClosedScalarType::BooleanBits(width) => width.bytes(),
        semantic_vocabulary::ClosedScalarType::Integer(integer_type) => {
            integer_type.bits().div_ceil(8)
        }
        semantic_vocabulary::ClosedScalarType::IeeeFloat(format) => {
            return Ok(ValueShape::float(format.byte_size()));
        }
    };
    Ok(ValueShape::integer(
        u32::from(bytes),
        bytes.next_power_of_two().min(8),
    ))
}

pub(crate) fn scalar_parameter_location(
    parameter: &AbstractParameter,
    placement: &ValuePlacement,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
) -> Result<ScalarParameterLocation, LoweringError> {
    let expected_bytes =
        scalar_shape(parameter.value, parameter.scalar_type, true, types)?.byte_size;
    if expected_bytes > 8 && placement.shape.byte_size == expected_bytes {
        return Ok(ScalarParameterLocation::Multiword);
    }
    match placement.locations.as_slice() {
        [
            ValueLocation::Register {
                register,
                value_byte_offset: 0,
                byte_size,
            },
        ] if *byte_size == expected_bytes => Ok(ScalarParameterLocation::Register(*register)),
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                byte_size,
                ..
            },
        ] if *byte_size == expected_bytes => Ok(ScalarParameterLocation::IncomingStack {
            byte_offset: *stack_byte_offset,
        }),
        _ => Err(LoweringError::UnsupportedScalarParameterPlacement(
            parameter.value,
        )),
    }
}

pub(crate) fn insert_value(
    values: &mut ScalarValues<'_>,
    id: ValueId,
    value: KnownScalar,
) -> Result<(), LoweringError> {
    if values.insert(id, value).is_some() {
        return Err(LoweringError::DuplicateValue(id));
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum KnownScalar {
    Boolean(bool),
    BooleanRuntime(TargetBooleanExpression),
    Integer {
        scalar_type: IntegerType,
        value: KnownInteger,
    },
}

impl KnownScalar {
    pub(crate) fn into_expression(
        self,
        source_value: ValueId,
    ) -> Result<TargetScalarExpression, LoweringError> {
        Ok(match self {
            Self::Boolean(value) => {
                TargetScalarExpression::Boolean(TargetBooleanExpression::Immediate {
                    source_value,
                    value,
                })
            }
            Self::BooleanRuntime(expression) => TargetScalarExpression::Boolean(expression),
            Self::Integer { scalar_type, value } => TargetScalarExpression::Integer {
                scalar_type,
                expression: value.into_expression(source_value)?,
            },
        })
    }
}

// When `allow_scalar_cleanup` is false we preserve explicit runtime nodes
// instead of folding `!true` or eliminating double negation `!!x`, matching
// the `TargetScalarCleanup` optimization toggle.
pub(crate) fn negate_boolean(
    operand_id: ValueId,
    value: KnownScalar,
    psi_operation: OperationId,
    result: ValueId,
    allow_scalar_cleanup: bool,
) -> Result<KnownScalar, LoweringError> {
    match value {
        KnownScalar::Boolean(value) if allow_scalar_cleanup => Ok(KnownScalar::Boolean(!value)),
        KnownScalar::Boolean(value) => {
            Ok(KnownScalar::BooleanRuntime(TargetBooleanExpression::Not {
                psi_operation,
                operand: TargetBooleanOperand::Immediate {
                    source_value: operand_id,
                    value,
                },
            }))
        }
        KnownScalar::BooleanRuntime(expression) => {
            if allow_scalar_cleanup && let TargetBooleanExpression::Not { operand, .. } = expression
            {
                return Ok(KnownScalar::BooleanRuntime(TargetBooleanExpression::from(
                    operand,
                )));
            }
            let operand = expression
                .as_operand()
                .ok_or(LoweringError::ValueTypeMismatch(result))?;
            Ok(KnownScalar::BooleanRuntime(TargetBooleanExpression::Not {
                psi_operation,
                operand,
            }))
        }
        KnownScalar::Integer { .. } => Err(LoweringError::ValueTypeMismatch(result)),
    }
}

pub(crate) fn equal_boolean(
    (left_id, left_width, left): (ValueId, Option<BooleanWidth>, KnownScalar),
    (right_id, right_width, right): (ValueId, Option<BooleanWidth>, KnownScalar),
    psi_operation: OperationId,
    result: ValueId,
    allow_scalar_cleanup: bool,
) -> Result<KnownScalar, LoweringError> {
    let boolean_operand = |id: ValueId, scalar: KnownScalar| match scalar {
        KnownScalar::Boolean(value) => Ok(TargetBooleanOperand::Immediate {
            source_value: id,
            value,
        }),
        KnownScalar::BooleanRuntime(expression) => expression
            .as_operand()
            .ok_or(LoweringError::ValueTypeMismatch(result)),
        KnownScalar::Integer { .. } => Err(LoweringError::ValueTypeMismatch(result)),
    };
    if !allow_scalar_cleanup {
        return Ok(KnownScalar::BooleanRuntime(
            TargetBooleanExpression::Equal {
                psi_operation,
                left_width,
                right_width,
                left: boolean_operand(left_id, left)?,
                right: boolean_operand(right_id, right)?,
            },
        ));
    }
    match (left, right) {
        (KnownScalar::Boolean(left), KnownScalar::Boolean(right)) => {
            Ok(KnownScalar::Boolean(left == right))
        }
        (KnownScalar::BooleanRuntime(expression), KnownScalar::Boolean(true))
        | (KnownScalar::Boolean(true), KnownScalar::BooleanRuntime(expression)) => {
            Ok(KnownScalar::BooleanRuntime(expression))
        }
        (value, KnownScalar::Boolean(false)) => {
            negate_boolean(left_id, value, psi_operation, result, allow_scalar_cleanup)
        }
        (KnownScalar::Boolean(false), value) => {
            negate_boolean(right_id, value, psi_operation, result, allow_scalar_cleanup)
        }
        (KnownScalar::BooleanRuntime(left), KnownScalar::BooleanRuntime(right)) => Ok(
            KnownScalar::BooleanRuntime(TargetBooleanExpression::Equal {
                psi_operation,
                left_width,
                right_width,
                left: left
                    .as_operand()
                    .ok_or(LoweringError::ValueTypeMismatch(result))?,
                right: right
                    .as_operand()
                    .ok_or(LoweringError::ValueTypeMismatch(result))?,
            }),
        ),
        _ => Err(LoweringError::ValueTypeMismatch(result)),
    }
}

fn integer_pair(
    left: KnownScalar,
    right: KnownScalar,
    result: ValueId,
) -> Result<(IntegerType, KnownInteger, IntegerType, KnownInteger), LoweringError> {
    let (
        KnownScalar::Integer {
            scalar_type: left_type,
            value: left,
        },
        KnownScalar::Integer {
            scalar_type: right_type,
            value: right,
        },
    ) = (left, right)
    else {
        return Err(LoweringError::ValueTypeMismatch(result));
    };
    if left_type != right_type && (left_type.is_address() || right_type.is_address()) {
        return Err(LoweringError::ValueTypeMismatch(result));
    }
    Ok((left_type, left, right_type, right))
}

pub(crate) fn equal_integer(
    left_id: ValueId,
    left: KnownScalar,
    right_id: ValueId,
    right: KnownScalar,
    psi_operation: OperationId,
    result: ValueId,
    allow_scalar_cleanup: bool,
) -> Result<KnownScalar, LoweringError> {
    let (left_type, left, right_type, right) = integer_pair(left, right, result)?;
    match (left, right) {
        (KnownInteger::Immediate(left), KnownInteger::Immediate(right)) if allow_scalar_cleanup => {
            Ok(KnownScalar::Boolean(
                left_type
                    .compare_with(left, right_type, right)
                    .ok_or(LoweringError::ValueTypeMismatch(result))?
                    .is_eq(),
            ))
        }
        (left, right) => Ok(KnownScalar::BooleanRuntime(
            TargetBooleanExpression::IntegerEqual {
                psi_operation,
                scalar_type: left_type,
                right_scalar_type: right_type,
                left: left.into_operand(left_id)?,
                right: right.into_operand(right_id)?,
            },
        )),
    }
}

pub(crate) fn order_integer(
    left_id: ValueId,
    left: KnownScalar,
    right_id: ValueId,
    right: KnownScalar,
    psi_operation: OperationId,
    result: ValueId,
    inclusive: bool,
    allow_scalar_cleanup: bool,
) -> Result<KnownScalar, LoweringError> {
    let (left_type, left, right_type, right) = integer_pair(left, right, result)?;
    match (left, right) {
        (KnownInteger::Immediate(left), KnownInteger::Immediate(right)) if allow_scalar_cleanup => {
            let ordering = left_type
                .compare_with(left, right_type, right)
                .ok_or(LoweringError::ValueTypeMismatch(result))?;
            Ok(KnownScalar::Boolean(if inclusive {
                !ordering.is_gt()
            } else {
                ordering.is_lt()
            }))
        }
        (left, right) => {
            let left = left.into_operand(left_id)?;
            let right = right.into_operand(right_id)?;
            Ok(KnownScalar::BooleanRuntime(if inclusive {
                TargetBooleanExpression::IntegerLessOrEqual {
                    psi_operation,
                    scalar_type: left_type,
                    right_scalar_type: right_type,
                    left,
                    right,
                }
            } else {
                TargetBooleanExpression::IntegerLessThan {
                    psi_operation,
                    scalar_type: left_type,
                    right_scalar_type: right_type,
                    left,
                    right,
                }
            }))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum KnownInteger {
    Immediate(IntegerValue),
    WideImmediate(std::sync::Arc<[u64]>),
    Runtime(TargetIntegerExpression),
}

impl KnownInteger {
    pub(crate) fn into_expression(
        self,
        source_value: ValueId,
    ) -> Result<TargetIntegerExpression, LoweringError> {
        match self {
            Self::Immediate(value) => Ok(TargetIntegerExpression::Immediate {
                source_value,
                value,
            }),
            Self::WideImmediate(_) => Err(LoweringError::ValueTypeMismatch(source_value)),
            Self::Runtime(expression) => Ok(expression),
        }
    }

    pub(crate) fn into_operand(
        self,
        source_value: ValueId,
    ) -> Result<TargetIntegerOperand, LoweringError> {
        match self {
            Self::Immediate(value) => Ok(TargetIntegerOperand::Immediate {
                source_value,
                value,
            }),
            Self::WideImmediate(_) => Err(LoweringError::ValueTypeMismatch(source_value)),
            Self::Runtime(expression) => expression
                .as_operand()
                .ok_or(LoweringError::ValueTypeMismatch(source_value)),
        }
    }
}

pub(crate) fn unsigned_u64_endpoint<'a, E>(
    values: &'a ScalarValues<'_>,
    invalid: impl Fn() -> E + 'a,
) -> impl Fn(ValueId) -> Result<TargetIntegerOperand, E> + 'a {
    move |value| {
        let Some(KnownScalar::Integer {
            scalar_type,
            value: known,
        }) = values.get(&value)
        else {
            return Err(invalid());
        };
        if scalar_type.sign() != IntegerSign::Unsigned || scalar_type.bits() != Some(64) {
            return Err(invalid());
        }
        known.into_operand(value).map_err(|_| invalid())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_cleanup_gates_boolean_identities_and_integer_constant_compares() {
        let operation = OperationId::new(1).unwrap();
        let left_id = ValueId::new(1).unwrap();
        let right_id = ValueId::new(2).unwrap();
        let result_id = ValueId::new(3).unwrap();
        let runtime_operand = TargetBooleanOperand::Immediate {
            source_value: left_id,
            value: true,
        };
        let runtime_bool = TargetBooleanExpression::from(runtime_operand);
        let negated_runtime = KnownScalar::BooleanRuntime(TargetBooleanExpression::Not {
            psi_operation: operation,
            operand: runtime_operand,
        });

        // Double negation folds `!!x -> x` when `TargetScalarCleanup` is enabled,
        // and rejects non-materialized recipe nesting when disabled.
        assert!(matches!(
            negate_boolean(
                left_id,
                negated_runtime.clone(),
                operation,
                result_id,
                false,
            ),
            Err(LoweringError::ValueTypeMismatch(id)) if id == result_id
        ));
        let folded_not =
            negate_boolean(left_id, negated_runtime, operation, result_id, true).unwrap();
        assert_eq!(
            folded_not,
            KnownScalar::BooleanRuntime(runtime_bool.clone())
        );

        // Boolean constant negation: `!true -> false` folds only when enabled.
        assert!(matches!(
            negate_boolean(
                left_id,
                KnownScalar::Boolean(true),
                operation,
                result_id,
                false
            )
            .unwrap(),
            KnownScalar::BooleanRuntime(TargetBooleanExpression::Not { .. })
        ));
        assert_eq!(
            negate_boolean(
                left_id,
                KnownScalar::Boolean(true),
                operation,
                result_id,
                true
            )
            .unwrap(),
            KnownScalar::Boolean(false)
        );

        // Boolean equality identities: `x == true -> x`, `x == false -> !x`, `true == false -> false`.
        let width = BooleanWidth::new(13).unwrap();
        let unfolded_eq_true = equal_boolean(
            (
                left_id,
                Some(width),
                KnownScalar::BooleanRuntime(runtime_bool.clone()),
            ),
            (
                right_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::Boolean(true),
            ),
            operation,
            result_id,
            false,
        )
        .unwrap();
        assert!(matches!(
            unfolded_eq_true,
            KnownScalar::BooleanRuntime(TargetBooleanExpression::Equal {
                left_width, right_width: Some(BooleanWidth::BYTE), ..
            }) if left_width == Some(width)
        ));
        let folded_eq_true = equal_boolean(
            (
                left_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::BooleanRuntime(runtime_bool.clone()),
            ),
            (
                right_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::Boolean(true),
            ),
            operation,
            result_id,
            true,
        )
        .unwrap();
        assert_eq!(
            folded_eq_true,
            KnownScalar::BooleanRuntime(runtime_bool.clone())
        );

        let unfolded_eq_false = equal_boolean(
            (
                left_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::BooleanRuntime(runtime_bool.clone()),
            ),
            (
                right_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::Boolean(false),
            ),
            operation,
            result_id,
            false,
        )
        .unwrap();
        assert!(matches!(
            unfolded_eq_false,
            KnownScalar::BooleanRuntime(TargetBooleanExpression::Equal { .. })
        ));
        let folded_eq_false = equal_boolean(
            (
                left_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::BooleanRuntime(runtime_bool),
            ),
            (
                right_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::Boolean(false),
            ),
            operation,
            result_id,
            true,
        )
        .unwrap();
        assert!(matches!(
            folded_eq_false,
            KnownScalar::BooleanRuntime(TargetBooleanExpression::Not { .. })
        ));

        let unfolded_const_eq = equal_boolean(
            (
                left_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::Boolean(true),
            ),
            (
                right_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::Boolean(false),
            ),
            operation,
            result_id,
            false,
        )
        .unwrap();
        assert!(matches!(
            unfolded_const_eq,
            KnownScalar::BooleanRuntime(TargetBooleanExpression::Equal { .. })
        ));
        let folded_const_eq = equal_boolean(
            (
                left_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::Boolean(true),
            ),
            (
                right_id,
                Some(BooleanWidth::BYTE),
                KnownScalar::Boolean(false),
            ),
            operation,
            result_id,
            true,
        )
        .unwrap();
        assert_eq!(folded_const_eq, KnownScalar::Boolean(false));

        // Integer constant comparisons stay runtime expressions when cleanup is disabled.
        let unsigned_64 = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let three = KnownScalar::Integer {
            scalar_type: unsigned_64,
            value: KnownInteger::Immediate(IntegerValue::Unsigned(3)),
        };
        let five = KnownScalar::Integer {
            scalar_type: unsigned_64,
            value: KnownInteger::Immediate(IntegerValue::Unsigned(5)),
        };
        assert!(matches!(
            equal_integer(
                left_id,
                three.clone(),
                right_id,
                three.clone(),
                operation,
                result_id,
                false
            )
            .unwrap(),
            KnownScalar::BooleanRuntime(TargetBooleanExpression::IntegerEqual { .. })
        ));
        assert_eq!(
            equal_integer(
                left_id,
                three.clone(),
                right_id,
                three.clone(),
                operation,
                result_id,
                true
            )
            .unwrap(),
            KnownScalar::Boolean(true)
        );
        assert!(matches!(
            order_integer(
                left_id,
                three.clone(),
                right_id,
                five.clone(),
                operation,
                result_id,
                false,
                false,
            )
            .unwrap(),
            KnownScalar::BooleanRuntime(TargetBooleanExpression::IntegerLessThan { .. })
        ));
        assert_eq!(
            order_integer(
                left_id, three, right_id, five, operation, result_id, false, true
            )
            .unwrap(),
            KnownScalar::Boolean(true)
        );
    }

    #[test]
    fn equal_boolean_rejects_integer_paired_with_true_when_cleanup_enabled() {
        let operation = OperationId::new(1).unwrap();
        let left_id = ValueId::new(1).unwrap();
        let right_id = ValueId::new(2).unwrap();
        let result_id = ValueId::new(3).unwrap();
        let int_scalar = KnownScalar::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            value: KnownInteger::Immediate(IntegerValue::Unsigned(1)),
        };
        assert!(matches!(
            equal_boolean(
                (left_id, Some(BooleanWidth::BYTE), int_scalar.clone()),
                (right_id, Some(BooleanWidth::BYTE), KnownScalar::Boolean(true)),
                operation,
                result_id,
                true,
            ),
            Err(LoweringError::ValueTypeMismatch(id)) if id == result_id
        ));
        assert!(matches!(
            equal_boolean(
                (left_id, Some(BooleanWidth::BYTE), KnownScalar::Boolean(true)),
                (right_id, Some(BooleanWidth::BYTE), int_scalar),
                operation,
                result_id,
                true,
            ),
            Err(LoweringError::ValueTypeMismatch(id)) if id == result_id
        ));
    }
}
