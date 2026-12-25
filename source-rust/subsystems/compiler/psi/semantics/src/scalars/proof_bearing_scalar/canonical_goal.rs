// Defines `CanonicalScalarGoal` and lowers each proof-bearing integer operation's formation obligation into a validated kernel `Proposition` over fixed, unbounded, address, and parameter-width carriers.

use semantic_vocabulary::{
    ClosedIntegerType, IntegerCarrier, IntegerMathTerm, IntegerSign, IntegerType, IntegerValue,
    Proposition, ScalarTerm, ScalarType,
};

use crate::{OperationSemanticError, ScalarLeafGoalShape};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonicalScalarGoal {
    ExactCastRepresentable {
        source_type: IntegerType,
        target_type: IntegerType,
        operand: ScalarTerm,
    },
    ExactShiftCount {
        value_type: IntegerType,
        count_type: IntegerType,
        count: ScalarTerm,
    },
    ExactShiftLeftRepresentable {
        value_type: IntegerType,
        count_type: IntegerType,
        value: ScalarTerm,
        count: ScalarTerm,
    },
    ExactArithmeticRepresentable {
        integer_type: IntegerType,
        expression: ScalarTerm,
    },
    ExactDivisionDefined {
        integer_type: IntegerType,
        left: ScalarTerm,
        right: ScalarTerm,
    },
    NonzeroDivisor {
        integer_type: IntegerType,
        divisor: ScalarTerm,
    },
}

impl CanonicalScalarGoal {
    /// A computed term owes the same safety condition wherever it is
    /// used. Inspect this node after its operands have been formed;
    /// callers must also discharge every nested term's condition.
    /// This describes a question, without assuming or proving it.
    pub fn for_term(term: &ScalarTerm) -> Result<Option<Self>, OperationSemanticError> {
        term.validate_after_operands()
            .map_err(OperationSemanticError::InvalidProposition)?;
        Ok(match term {
            ScalarTerm::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } => Some(Self::ExactCastRepresentable {
                source_type: *source_type,
                target_type: *target_type,
                operand: operand.as_ref().clone(),
            }),
            ScalarTerm::ExactIntegerShiftRight {
                value_type,
                count_type,
                count,
                ..
            } => Some(Self::ExactShiftCount {
                value_type: *value_type,
                count_type: *count_type,
                count: count.as_ref().clone(),
            }),
            ScalarTerm::ExactIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            } => Some(Self::ExactShiftLeftRepresentable {
                value_type: *value_type,
                count_type: *count_type,
                value: value.as_ref().clone(),
                count: count.as_ref().clone(),
            }),
            ScalarTerm::ExactIntegerAdd { scalar_type, .. }
            | ScalarTerm::ExactIntegerSubtract { scalar_type, .. }
            | ScalarTerm::ExactIntegerMultiply { scalar_type, .. } => {
                Some(Self::ExactArithmeticRepresentable {
                    integer_type: *scalar_type,
                    expression: term.clone(),
                })
            }
            ScalarTerm::ExactIntegerDivide {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::ExactIntegerRemainder {
                scalar_type,
                left,
                right,
            } => Some(Self::ExactDivisionDefined {
                integer_type: *scalar_type,
                left: left.as_ref().clone(),
                right: right.as_ref().clone(),
            }),
            ScalarTerm::WrappingIntegerDivide {
                scalar_type, right, ..
            }
            | ScalarTerm::WrappingIntegerRemainder {
                scalar_type, right, ..
            }
            | ScalarTerm::SaturatingIntegerDivide {
                scalar_type, right, ..
            }
            | ScalarTerm::SaturatingIntegerRemainder {
                scalar_type, right, ..
            } => Some(Self::NonzeroDivisor {
                integer_type: *scalar_type,
                divisor: right.as_ref().clone(),
            }),
            _ => None,
        })
    }

    pub const fn shape(&self) -> ScalarLeafGoalShape {
        match self {
            Self::ExactCastRepresentable { .. } => ScalarLeafGoalShape::ExactCastRepresentable,
            Self::ExactShiftCount { .. } => ScalarLeafGoalShape::ExactShiftCount,
            Self::ExactShiftLeftRepresentable { .. } => {
                ScalarLeafGoalShape::ExactShiftLeftRepresentable
            }
            Self::ExactArithmeticRepresentable { .. } => {
                ScalarLeafGoalShape::ExactArithmeticRepresentable
            }
            Self::ExactDivisionDefined { .. } => ScalarLeafGoalShape::ExactDivisionDefined,
            Self::NonzeroDivisor { .. } => ScalarLeafGoalShape::NonzeroDivisor,
        }
    }

    pub fn kernel_proposition(&self) -> Result<Proposition, OperationSemanticError> {
        let proposition = match self {
            Self::ExactCastRepresentable {
                source_type,
                target_type,
                operand,
            } => exact_cast_representability_proposition(*source_type, *target_type, operand)?,
            Self::NonzeroDivisor {
                integer_type,
                divisor,
            } => nonzero_divisor_proposition(*integer_type, divisor)?,
            Self::ExactDivisionDefined {
                integer_type,
                left,
                right,
            } => exact_division_defined_proposition(*integer_type, left, right)?,
            Self::ExactShiftCount {
                value_type,
                count_type,
                count,
            } => exact_shift_count_proposition(*value_type, *count_type, count)?,
            Self::ExactShiftLeftRepresentable {
                value_type,
                count_type,
                value,
                count,
            } => exact_shift_left_representability_proposition(
                *value_type,
                *count_type,
                value,
                count,
            )?,
            Self::ExactArithmeticRepresentable {
                integer_type,
                expression,
            } => match expression {
                ScalarTerm::ExactIntegerAdd { .. } => {
                    exact_add_representability_proposition(*integer_type, expression)?
                }
                ScalarTerm::ExactIntegerSubtract { .. } => {
                    exact_subtract_representability_proposition(*integer_type, expression)?
                }
                ScalarTerm::ExactIntegerMultiply { .. } => {
                    exact_multiply_representability_proposition(*integer_type, expression)?
                }
                _ => {
                    return Err(OperationSemanticError::ExactArithmeticExpressionShapeMismatch);
                }
            },
        };
        proposition
            .validate()
            .map_err(OperationSemanticError::InvalidProposition)?;
        Ok(proposition)
    }
}

// Concrete endpoints and shifts require a known carrier; a rigid width
// contributes no guessed range even when its binder is positive.
fn concrete_integer(integer: IntegerType) -> Result<ClosedIntegerType, OperationSemanticError> {
    integer
        .try_into()
        .map_err(|_| OperationSemanticError::UnresolvedIntegerWidth(integer))
}

fn exact_multiply_representability_proposition(
    integer_type: IntegerType,
    expression: &ScalarTerm,
) -> Result<Proposition, OperationSemanticError> {
    if !integer_type.is_computational() {
        return Err(OperationSemanticError::ExactArithmeticRequiresFixedInteger(
            integer_type,
        ));
    }
    let ScalarTerm::ExactIntegerMultiply {
        scalar_type,
        left,
        right,
    } = expression
    else {
        unreachable!("exact-multiply projection is selected by expression shape")
    };
    let [(_, mathematical_left), (_, mathematical_right)] = exact_integer_operands(
        integer_type,
        scalar_type,
        left,
        right,
        |result, left, right| result == left && result == right,
    )?;
    if integer_type.is_unbounded() {
        return Ok(Proposition::Truth);
    }
    if integer_type.bits().is_some()
        && let Some(proposition) =
            literal_pair_representability_big(left.as_ref(), right.as_ref(), |left, right| {
                integer_type.exact_mul_big(left, right)
            })
    {
        return Ok(proposition);
    }
    if matches!(mathematical_left, IntegerMathTerm::IntegerLiteral(literal) if literal.magnitude() == 0)
        || matches!(mathematical_right, IntegerMathTerm::IntegerLiteral(literal) if literal.magnitude() == 0)
    {
        return Ok(Proposition::Truth);
    }
    let one = integer_type.one();
    if left.integer_value() == Some((integer_type, one))
        || right.integer_value() == Some((integer_type, one))
    {
        return Ok(Proposition::Truth);
    }

    let product =
        IntegerMathTerm::Multiply(Box::new(mathematical_left), Box::new(mathematical_right));
    let embedded_negative_one = integer_type.sign() == IntegerSign::Signed
        && (left.integer_value() == Some((integer_type, IntegerValue::Signed(-1)))
            || right.integer_value() == Some((integer_type, IntegerValue::Signed(-1))));
    let lower = if integer_type.sign() == IntegerSign::Signed && !embedded_negative_one {
        Some(Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::carrier_minimum(integer_type)
                .ok_or(OperationSemanticError::UnresolvedIntegerWidth(integer_type))?,
            product.clone(),
        ))
    } else {
        None
    };
    let upper = Some(Proposition::IntegerMathLessOrEqual(
        product,
        IntegerMathTerm::carrier_maximum(integer_type)
            .ok_or(OperationSemanticError::UnresolvedIntegerWidth(integer_type))?,
    ));
    Ok(canonical_pair(lower, upper))
}

// A parameter width's endpoints are terms over its binder
// (`IntegerMathTerm::carrier_minimum`), so exact add and subtract
// owe the same range at every width the body admits.
fn exact_subtract_representability_proposition(
    integer_type: IntegerType,
    expression: &ScalarTerm,
) -> Result<Proposition, OperationSemanticError> {
    let ScalarTerm::ExactIntegerSubtract {
        scalar_type,
        left,
        right,
    } = expression
    else {
        unreachable!("exact-subtract projection is selected by expression shape")
    };
    let [
        (left_type, mathematical_left),
        (right_type, mathematical_right),
    ] = exact_integer_operands(
        integer_type,
        scalar_type,
        left,
        right,
        IntegerType::admits_exact_subtract_operands,
    )?;
    if let Some(proposition) =
        literal_pair_representability_big(left.as_ref(), right.as_ref(), |left, right| {
            integer_type.exact_sub_big(left_type, left, right_type, right)
        })
    {
        return Ok(proposition);
    }
    if (left_type == integer_type
        && matches!(mathematical_right, IntegerMathTerm::IntegerLiteral(literal) if literal.magnitude() == 0))
        || left == right
    {
        return Ok(Proposition::Truth);
    }

    let difference =
        IntegerMathTerm::Subtract(Box::new(mathematical_left), Box::new(mathematical_right));
    let upper_endpoint = if integer_type.sign() == IntegerSign::Signed || left_type != integer_type
    {
        IntegerMathTerm::carrier_maximum(integer_type)
    } else {
        None
    };
    let lower_endpoint = IntegerMathTerm::carrier_minimum(integer_type);
    let (lower, upper) = match (lower_endpoint, upper_endpoint) {
        (Some(lower_bound), Some(upper_bound)) => (
            Some(Proposition::IntegerMathLessOrEqual(
                lower_bound,
                difference.clone(),
            )),
            Some(Proposition::IntegerMathLessOrEqual(difference, upper_bound)),
        ),
        (Some(lower_bound), None) => (
            Some(Proposition::IntegerMathLessOrEqual(lower_bound, difference)),
            None,
        ),
        (None, Some(upper_bound)) => (
            None,
            Some(Proposition::IntegerMathLessOrEqual(difference, upper_bound)),
        ),
        (None, None) => (None, None),
    };
    Ok(canonical_pair(lower, upper))
}

fn exact_add_representability_proposition(
    integer_type: IntegerType,
    expression: &ScalarTerm,
) -> Result<Proposition, OperationSemanticError> {
    let ScalarTerm::ExactIntegerAdd {
        scalar_type,
        left,
        right,
    } = expression
    else {
        unreachable!("exact-add projection is selected by expression shape")
    };
    let [
        (left_type, mathematical_left),
        (right_type, mathematical_right),
    ] = exact_integer_operands(
        integer_type,
        scalar_type,
        left,
        right,
        IntegerType::admits_exact_add_operands,
    )?;
    if integer_type.is_unbounded() {
        return Ok(Proposition::Truth);
    }
    if let Some(proposition) =
        literal_pair_representability_big(left.as_ref(), right.as_ref(), |left, right| {
            integer_type.exact_add_big(left_type, left, right_type, right)
        })
    {
        return Ok(proposition);
    }
    if (right_type == integer_type
        && matches!(mathematical_left, IntegerMathTerm::IntegerLiteral(literal) if literal.magnitude() == 0))
        || (left_type == integer_type
            && matches!(mathematical_right, IntegerMathTerm::IntegerLiteral(literal) if literal.magnitude() == 0))
    {
        return Ok(Proposition::Truth);
    }

    let sum = IntegerMathTerm::Add(Box::new(mathematical_left), Box::new(mathematical_right));
    let lower_endpoint = if integer_type.sign() == IntegerSign::Signed {
        IntegerMathTerm::carrier_minimum(integer_type)
    } else {
        None
    };
    let upper_endpoint = IntegerMathTerm::carrier_maximum(integer_type);
    let (lower, upper) = match (lower_endpoint, upper_endpoint) {
        (Some(lower_bound), Some(upper_bound)) => (
            Some(Proposition::IntegerMathLessOrEqual(
                lower_bound,
                sum.clone(),
            )),
            Some(Proposition::IntegerMathLessOrEqual(sum, upper_bound)),
        ),
        (Some(lower_bound), None) => (
            Some(Proposition::IntegerMathLessOrEqual(lower_bound, sum)),
            None,
        ),
        (None, Some(upper_bound)) => (
            None,
            Some(Proposition::IntegerMathLessOrEqual(sum, upper_bound)),
        ),
        (None, None) => (None, None),
    };
    Ok(canonical_pair(lower, upper))
}

fn exact_integer_operands(
    integer_type: IntegerType,
    scalar_type: &IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
    admits: fn(IntegerType, IntegerType, IntegerType) -> bool,
) -> Result<[(IntegerType, IntegerMathTerm); 2], OperationSemanticError> {
    if *scalar_type != integer_type {
        return Err(
            OperationSemanticError::ExactArithmeticExpressionTypeMismatch {
                declared: integer_type,
                actual: ScalarType::Integer(*scalar_type),
            },
        );
    }
    let mismatch = || OperationSemanticError::ExactArithmeticOperandTypeMismatch {
        declared: integer_type,
        left: left.scalar_type(),
        right: right.scalar_type(),
    };
    let (ScalarType::Integer(left_type), ScalarType::Integer(right_type)) =
        (left.scalar_type(), right.scalar_type())
    else {
        return Err(mismatch());
    };
    if !admits(integer_type, left_type, right_type) {
        return Err(OperationSemanticError::ExactArithmeticOperandTypeMismatch {
            declared: integer_type,
            left: left.scalar_type(),
            right: right.scalar_type(),
        });
    }
    let mathematical_left = integer_math_operand(left_type, left, |_| mismatch())?;
    let mathematical_right = integer_math_operand(right_type, right, |_| mismatch())?;
    Ok([
        (left_type, mathematical_left),
        (right_type, mathematical_right),
    ])
}

fn integer_math_operand(
    declared: IntegerType,
    term: &ScalarTerm,
    mismatch: impl FnOnce(ScalarType) -> OperationSemanticError,
) -> Result<IntegerMathTerm, OperationSemanticError> {
    if term.scalar_type() != ScalarType::Integer(declared) {
        return Err(mismatch(term.scalar_type()));
    }
    // A computed operand keeps its scalar policy in the existing
    // embedding. Validate it before neutral/zero shortcuts can erase
    // it from the final question; formation of every nested partial
    // operation is still a separate obligation of the caller.
    term.validate()
        .map_err(OperationSemanticError::InvalidProposition)?;
    IntegerMathTerm::embed(term.clone()).ok_or_else(|| mismatch(term.scalar_type()))
}

fn append_conjunct(mut proposition: Proposition, conjuncts: &mut Vec<Proposition>) {
    match &mut proposition {
        Proposition::Truth => {}
        Proposition::Conjunction(parts) => conjuncts.extend(std::mem::take(parts)),
        _ => conjuncts.push(proposition),
    }
}

fn canonical_pair(first: Option<Proposition>, second: Option<Proposition>) -> Proposition {
    match (first, second) {
        (None, None) => Proposition::Truth,
        (Some(only), None) | (None, Some(only)) => only,
        (Some(first), Some(second)) => Proposition::Conjunction(vec![first, second]),
    }
}

fn canonical_conjunction(mut conjuncts: Vec<Proposition>) -> Proposition {
    match conjuncts.len() {
        0 => Proposition::Truth,
        1 => conjuncts.pop().expect("one canonical conjunct"),
        _ => Proposition::Conjunction(conjuncts),
    }
}

fn representability(representable: Option<IntegerValue>) -> Proposition {
    if representable.is_some() {
        Proposition::Truth
    } else {
        Proposition::Falsehood
    }
}

fn literal_pair_representability(
    left: &ScalarTerm,
    right: &ScalarTerm,
    exact: impl FnOnce(IntegerValue, IntegerValue) -> Option<IntegerValue>,
) -> Option<Proposition> {
    let (
        ScalarTerm::Integer {
            value: left_value, ..
        },
        ScalarTerm::Integer {
            value: right_value, ..
        },
    ) = (left, right)
    else {
        return None;
    };
    Some(representability(exact(*left_value, *right_value)))
}

fn literal_pair_representability_big(
    left: &ScalarTerm,
    right: &ScalarTerm,
    exact: impl FnOnce(&bignum::BigInt, &bignum::BigInt) -> Option<bignum::BigInt>,
) -> Option<Proposition> {
    let ((_, left_value), (_, right_value)) = (left.integer_big()?, right.integer_big()?);
    Some(if exact(&left_value, &right_value).is_some() {
        Proposition::Truth
    } else {
        Proposition::Falsehood
    })
}

fn exact_shift_left_representability_proposition(
    value_type: IntegerType,
    count_type: IntegerType,
    value: &ScalarTerm,
    count: &ScalarTerm,
) -> Result<Proposition, OperationSemanticError> {
    let count_proposition = exact_shift_count_proposition(value_type, count_type, count)?;
    let mathematical_value = integer_math_operand(value_type, value, |actual| {
        OperationSemanticError::ExactShiftLeftValueTypeMismatch {
            declared: value_type,
            actual,
        }
    })?;
    let mathematical_count = integer_math_operand(count_type, count, |actual| {
        OperationSemanticError::ExactShiftCountTypeMismatch {
            declared: count_type,
            actual,
        }
    })?;
    if count_proposition == Proposition::Falsehood {
        return Ok(Proposition::Falsehood);
    }
    if value_type.bits().is_some()
        && count_type.bits().is_some()
        && let Some(proposition) = literal_pair_representability(value, count, |value, count| {
            value_type.exact_shift_left(value, count_type, count)
        })
    {
        return Ok(proposition);
    }

    if matches!(mathematical_count, IntegerMathTerm::IntegerLiteral(literal) if literal.magnitude() == 0)
        || matches!(mathematical_value, IntegerMathTerm::IntegerLiteral(literal) if literal.magnitude() == 0)
    {
        return Ok(count_proposition);
    }
    let mut conjuncts = Vec::with_capacity(4);
    append_conjunct(count_proposition, &mut conjuncts);
    let shifted = IntegerMathTerm::ShiftLeft {
        value: Box::new(mathematical_value),
        count: Box::new(mathematical_count),
    };
    if value_type.sign() == IntegerSign::Signed {
        conjuncts.push(Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::carrier_minimum(value_type)
                .ok_or(OperationSemanticError::UnresolvedIntegerWidth(value_type))?,
            shifted.clone(),
        ));
    }
    conjuncts.push(Proposition::IntegerMathLessOrEqual(
        shifted,
        IntegerMathTerm::carrier_maximum(value_type)
            .ok_or(OperationSemanticError::UnresolvedIntegerWidth(value_type))?,
    ));
    Ok(canonical_conjunction(conjuncts))
}

fn exact_cast_representability_proposition(
    source_type: IntegerType,
    target_type: IntegerType,
    operand: &ScalarTerm,
) -> Result<Proposition, OperationSemanticError> {
    if matches!(
        source_type.width(),
        Some(semantic_vocabulary::IntegerWidth::Parameter(_))
    ) {
        return Err(OperationSemanticError::UnresolvedIntegerWidth(source_type));
    }
    if !source_type.can_exact_cast_to(target_type) {
        return Err(OperationSemanticError::ExactCastUnsupportedCarriers {
            source: source_type,
            target: target_type,
        });
    }
    if matches!(
        target_type.width(),
        Some(semantic_vocabulary::IntegerWidth::Parameter(_))
    ) {
        return exact_cast_to_parameter_width(source_type, target_type, operand);
    }
    if operand.scalar_type() != ScalarType::Integer(source_type) {
        return Err(OperationSemanticError::ExactCastOperandTypeMismatch {
            declared: source_type,
            actual: operand.scalar_type(),
        });
    }
    if let Some((_, value)) = operand.integer_big() {
        return Ok(
            if source_type.exact_cast_big_to(target_type, &value).is_some() {
                Proposition::Truth
            } else {
                Proposition::Falsehood
            },
        );
    }
    // A clause can cast a computed operand, as a result summary
    // `result == (count * 2) as u16` does. Its range is stated over the
    // operand's embedding; each nested partial operation still owes its own
    // formation condition.
    let value = match operand {
        ScalarTerm::Value { id, .. } => IntegerMathTerm::MathValue {
            source_type,
            value: *id,
        },
        _ => integer_math_operand(source_type, operand, |_| {
            OperationSemanticError::ExactCastRequiresValueOrLiteralOperand
        })?,
    };
    let source_minimum = source_type.minimum_big();
    let source_maximum = source_type.maximum_big();
    let target_minimum = target_type.minimum_big();
    let target_maximum = target_type.maximum_big();
    let need_lower = target_minimum.is_some_and(|target_min| {
        !source_minimum
            .as_ref()
            .is_some_and(|source_min| !(target_min > *source_min))
    });
    let need_upper = target_maximum.is_some_and(|target_max| {
        !source_maximum
            .as_ref()
            .is_some_and(|source_max| !(target_max < *source_max))
    });
    let (lower, upper) = match (need_lower, need_upper) {
        (true, true) => (
            Some(Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::carrier_minimum(target_type)
                    .ok_or(OperationSemanticError::UnresolvedIntegerWidth(target_type))?,
                value.clone(),
            )),
            Some(Proposition::IntegerMathLessOrEqual(
                value,
                IntegerMathTerm::carrier_maximum(target_type)
                    .ok_or(OperationSemanticError::UnresolvedIntegerWidth(target_type))?,
            )),
        ),
        (true, false) => (
            Some(Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::carrier_minimum(target_type)
                    .ok_or(OperationSemanticError::UnresolvedIntegerWidth(target_type))?,
                value,
            )),
            None,
        ),
        (false, true) => (
            None,
            Some(Proposition::IntegerMathLessOrEqual(
                value,
                IntegerMathTerm::carrier_maximum(target_type)
                    .ok_or(OperationSemanticError::UnresolvedIntegerWidth(target_type))?,
            )),
        ),
        (false, false) => (None, None),
    };
    Ok(canonical_pair(lower, upper))
}

/// An exact conversion from a closed carrier into a parameter width
/// owes the target's range at every width the body admits: `value
/// <= 2^N - 1` (or `2^(N-1) - 1`), and the target's least value
/// from a signed source. This is also how a literal
/// lands at a parameter width (`numeric_values.md`, "A symbolic
/// width uses an expected `u<N>`/`i<N>` type or an explicit exact
/// conversion").
fn exact_cast_to_parameter_width(
    source_type: IntegerType,
    target_type: IntegerType,
    operand: &ScalarTerm,
) -> Result<Proposition, OperationSemanticError> {
    if operand.scalar_type() != ScalarType::Integer(source_type) {
        return Err(OperationSemanticError::ExactCastOperandTypeMismatch {
            declared: source_type,
            actual: operand.scalar_type(),
        });
    }
    let value = match operand {
        ScalarTerm::Value { id, .. } => IntegerMathTerm::MathValue {
            source_type,
            value: *id,
        },
        ScalarTerm::Integer { value, .. } => IntegerMathTerm::literal(*value),
        _ => return Err(OperationSemanticError::ExactCastRequiresValueOrLiteralOperand),
    };
    // An unsigned value is at least zero, which is at least every
    // carrier's least value.
    let lower_endpoint = if source_type.sign() == IntegerSign::Signed {
        IntegerMathTerm::carrier_minimum(target_type)
    } else {
        None
    };
    let upper_endpoint = IntegerMathTerm::carrier_maximum(target_type);
    let (lower, upper) = match (lower_endpoint, upper_endpoint) {
        (Some(lower_bound), Some(upper_bound)) => (
            Some(Proposition::IntegerMathLessOrEqual(
                lower_bound,
                value.clone(),
            )),
            Some(Proposition::IntegerMathLessOrEqual(value, upper_bound)),
        ),
        (Some(lower_bound), None) => (
            Some(Proposition::IntegerMathLessOrEqual(lower_bound, value)),
            None,
        ),
        (None, Some(upper_bound)) => (
            None,
            Some(Proposition::IntegerMathLessOrEqual(value, upper_bound)),
        ),
        (None, None) => (None, None),
    };
    Ok(canonical_pair(lower, upper))
}

fn carrier_width(integer: IntegerType) -> Option<IntegerMathTerm> {
    match integer.width()? {
        semantic_vocabulary::IntegerWidth::Bits(bits) => Some(IntegerMathTerm::literal(
            IntegerValue::Unsigned(u128::from(bits)),
        )),
        semantic_vocabulary::IntegerWidth::Parameter(parameter) => {
            Some(IntegerMathTerm::MathValue {
                source_type: IntegerType::width_binder(),
                value: parameter.value,
            })
        }
    }
}

fn exact_shift_count_proposition(
    value_type: IntegerType,
    count_type: IntegerType,
    count: &ScalarTerm,
) -> Result<Proposition, OperationSemanticError> {
    if value_type.carrier() != IntegerCarrier::Fixed {
        return Err(OperationSemanticError::ExactShiftCountRequiresFixedValueInteger(value_type));
    }
    if count_type.carrier() != IntegerCarrier::Fixed {
        return Err(OperationSemanticError::ExactShiftCountRequiresFixedCountInteger(count_type));
    }
    if count.scalar_type() != ScalarType::Integer(count_type) {
        return Err(OperationSemanticError::ExactShiftCountTypeMismatch {
            declared: count_type,
            actual: count.scalar_type(),
        });
    }
    let (Ok(known_value_type), Ok(known_count_type)) =
        (concrete_integer(value_type), concrete_integer(count_type))
    else {
        let mathematical_count = integer_math_operand(count_type, count, |actual| {
            OperationSemanticError::ExactShiftCountTypeMismatch {
                declared: count_type,
                actual,
            }
        })?;
        let width = carrier_width(value_type)
            .ok_or(OperationSemanticError::UnresolvedIntegerWidth(value_type))?;
        let maximum = IntegerMathTerm::Subtract(
            Box::new(width),
            Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
        );
        let (upper, lower) = if count_type.sign() == IntegerSign::Signed {
            (
                Some(Proposition::IntegerMathLessOrEqual(
                    mathematical_count.clone(),
                    maximum,
                )),
                Some(Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::literal(IntegerValue::Signed(0)),
                    mathematical_count,
                )),
            )
        } else {
            (
                Some(Proposition::IntegerMathLessOrEqual(
                    mathematical_count,
                    maximum,
                )),
                None,
            )
        };
        return Ok(canonical_pair(upper, lower));
    };
    if let ScalarTerm::Integer { value, .. } = count {
        let count = match value {
            IntegerValue::Signed(count) => u128::try_from(*count).ok(),
            IntegerValue::Unsigned(count) => Some(*count),
        };
        return Ok(
            if count.is_some_and(|count| count < u128::from(known_value_type.bits())) {
                Proposition::Truth
            } else {
                Proposition::Falsehood
            },
        );
    }

    let lower_bound = if count_type.sign() == IntegerSign::Signed {
        Some(Proposition::LessOrEqual(
            ScalarTerm::integer(count_type, IntegerValue::Signed(0))
                .map_err(OperationSemanticError::InvalidProposition)?,
            count.clone(),
        ))
    } else {
        None
    };
    let maximum = u128::from(known_value_type.bits() - 1);
    let maximum = match count_type.sign() {
        IntegerSign::Signed => i128::try_from(maximum).ok().map(IntegerValue::Signed),
        IntegerSign::Unsigned => Some(IntegerValue::Unsigned(maximum)),
    };
    let upper_bound = if let Some(maximum) = maximum
        && count_type.admits(maximum)
        && known_count_type.maximum_value() != Some(maximum)
    {
        Some(Proposition::LessOrEqual(
            count.clone(),
            ScalarTerm::integer(count_type, maximum)
                .map_err(OperationSemanticError::InvalidProposition)?,
        ))
    } else {
        None
    };
    Ok(canonical_pair(upper_bound, lower_bound))
}

fn nonzero_divisor_proposition(
    integer_type: IntegerType,
    divisor: &ScalarTerm,
) -> Result<Proposition, OperationSemanticError> {
    if integer_type.carrier() != IntegerCarrier::Fixed {
        return Err(OperationSemanticError::NonzeroDivisorRequiresFixedInteger(
            integer_type,
        ));
    }
    if divisor.scalar_type() != ScalarType::Integer(integer_type) {
        return Err(OperationSemanticError::NonzeroDivisorTypeMismatch {
            declared: integer_type,
            actual: divisor.scalar_type(),
        });
    }
    let Ok(known_integer_type) = concrete_integer(integer_type) else {
        let mathematical_divisor = integer_math_operand(integer_type, divisor, |actual| {
            OperationSemanticError::NonzeroDivisorTypeMismatch {
                declared: integer_type,
                actual,
            }
        })?;
        return Ok(match integer_type.sign() {
            IntegerSign::Unsigned => Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
                mathematical_divisor,
            ),
            IntegerSign::Signed => Proposition::Disjunction(vec![
                Proposition::IntegerMathLessOrEqual(
                    mathematical_divisor.clone(),
                    IntegerMathTerm::literal(IntegerValue::Signed(-1)),
                ),
                Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::literal(IntegerValue::Signed(1)),
                    mathematical_divisor,
                ),
            ]),
        });
    };
    Ok(match integer_type.sign() {
        IntegerSign::Unsigned => Proposition::LessOrEqual(
            ScalarTerm::integer(integer_type, IntegerValue::Unsigned(1))
                .map_err(OperationSemanticError::InvalidProposition)?,
            divisor.clone(),
        ),
        IntegerSign::Signed => {
            let negative = Proposition::LessOrEqual(
                divisor.clone(),
                ScalarTerm::integer(integer_type, IntegerValue::Signed(-1))
                    .map_err(OperationSemanticError::InvalidProposition)?,
            );
            if known_integer_type.bits() == 1 {
                negative
            } else {
                Proposition::Disjunction(vec![
                    negative,
                    Proposition::LessOrEqual(
                        ScalarTerm::integer(integer_type, IntegerValue::Signed(1))
                            .map_err(OperationSemanticError::InvalidProposition)?,
                        divisor.clone(),
                    ),
                ])
            }
        }
    })
}

fn exact_division_defined_proposition(
    integer_type: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<Proposition, OperationSemanticError> {
    if !integer_type.is_computational() {
        return Err(OperationSemanticError::ExactDivisionRequiresFixedInteger(
            integer_type,
        ));
    }
    let expected = ScalarType::Integer(integer_type);
    if left.scalar_type() != expected || right.scalar_type() != expected {
        return Err(OperationSemanticError::ExactDivisionOperandTypeMismatch {
            declared: integer_type,
            left: left.scalar_type(),
            right: right.scalar_type(),
        });
    }
    if integer_type.bits().is_none() && !integer_type.is_unbounded() {
        let mathematical_left = integer_math_operand(integer_type, left, |actual| {
            OperationSemanticError::ExactDivisionOperandTypeMismatch {
                declared: integer_type,
                left: actual,
                right: right.scalar_type(),
            }
        })?;
        let mathematical_right = integer_math_operand(integer_type, right, |actual| {
            OperationSemanticError::ExactDivisionOperandTypeMismatch {
                declared: integer_type,
                left: left.scalar_type(),
                right: actual,
            }
        })?;
        if integer_type.sign() == IntegerSign::Unsigned {
            return Ok(Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
                mathematical_right,
            ));
        }
        let minimum_plus_one = IntegerMathTerm::Add(
            Box::new(
                IntegerMathTerm::carrier_minimum(integer_type)
                    .ok_or(OperationSemanticError::UnresolvedIntegerWidth(integer_type))?,
            ),
            Box::new(IntegerMathTerm::literal(IntegerValue::Signed(1))),
        );
        let minus_one_case = Proposition::Conjunction(vec![
            Proposition::IntegerMathLessOrEqual(
                mathematical_right.clone(),
                IntegerMathTerm::literal(IntegerValue::Signed(-1)),
            ),
            Proposition::IntegerMathLessOrEqual(minimum_plus_one, mathematical_left),
        ]);
        return Ok(Proposition::Disjunction(vec![
            Proposition::IntegerMathLessOrEqual(
                mathematical_right.clone(),
                IntegerMathTerm::literal(IntegerValue::Signed(-2)),
            ),
            Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::literal(IntegerValue::Signed(1)),
                mathematical_right,
            ),
            minus_one_case,
        ]));
    }
    if integer_type.sign() == IntegerSign::Unsigned {
        return Ok(Proposition::LessOrEqual(
            ScalarTerm::integer(integer_type, IntegerValue::Unsigned(1))
                .map_err(OperationSemanticError::InvalidProposition)?,
            right.clone(),
        ));
    }
    if integer_type.is_unbounded() {
        return Ok(Proposition::Disjunction(vec![
            Proposition::LessOrEqual(
                right.clone(),
                ScalarTerm::integer(integer_type, IntegerValue::Signed(-1))
                    .map_err(OperationSemanticError::InvalidProposition)?,
            ),
            Proposition::LessOrEqual(
                ScalarTerm::integer(integer_type, IntegerValue::Signed(1))
                    .map_err(OperationSemanticError::InvalidProposition)?,
                right.clone(),
            ),
        ]));
    }
    let known_integer_type = concrete_integer(integer_type)?;

    let minimum_plus_one = known_integer_type
        .minimum_big()
        .add(&bignum::BigInt::from_u64(1));
    let minus_one_case = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(
            right.clone(),
            ScalarTerm::integer(integer_type, IntegerValue::Signed(-1))
                .map_err(OperationSemanticError::InvalidProposition)?,
        ),
        Proposition::LessOrEqual(
            ScalarTerm::integer_literal(integer_type, minimum_plus_one)
                .map_err(OperationSemanticError::InvalidProposition)?,
            left.clone(),
        ),
    ]);
    // For `signed_min / -1` (and `% -1`), the quotient overflows two's-complement range;
    // a 1-bit signed carrier (`{-1, 0}`) has no positive or `<= -2` divisors, so only
    // the `-1` branch with `left >= min + 1` (i.e. `left == 0`) can succeed.
    if known_integer_type.bits() == 1 {
        return Ok(minus_one_case);
    }

    Ok(Proposition::Disjunction(vec![
        Proposition::LessOrEqual(
            right.clone(),
            ScalarTerm::integer(integer_type, IntegerValue::Signed(-2))
                .map_err(OperationSemanticError::InvalidProposition)?,
        ),
        Proposition::LessOrEqual(
            ScalarTerm::integer(integer_type, IntegerValue::Signed(1))
                .map_err(OperationSemanticError::InvalidProposition)?,
            right.clone(),
        ),
        minus_one_case,
    ]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{MachineId, ValueId, WidthParameter};

    fn width_param() -> IntegerType {
        IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(1).unwrap(),
            },
        )
    }

    #[test]
    fn exact_cast_to_parameter_width_accepts_fixed_unbounded_and_address_sources() {
        let target = width_param();
        for source in [
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            IntegerType::unbounded(IntegerSign::Signed),
            IntegerType::address(64).unwrap(),
        ] {
            let goal = CanonicalScalarGoal::ExactCastRepresentable {
                source_type: source,
                target_type: target,
                operand: ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(source)),
            };
            assert!(
                goal.kernel_proposition().is_ok(),
                "expected exact cast from {source:?} to {target:?} to form a goal"
            );
        }
    }

    #[test]
    fn exact_cast_refuses_unsupported_address_and_unbounded_carrier_pairs() {
        let address = IntegerType::address(64).unwrap();
        let unbounded = IntegerType::unbounded(IntegerSign::Unsigned);
        for (source, target) in [
            (address, address),
            (address, unbounded),
            (unbounded, address),
        ] {
            let goal = CanonicalScalarGoal::ExactCastRepresentable {
                source_type: source,
                target_type: target,
                operand: ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(source)),
            };
            assert_eq!(
                goal.kernel_proposition(),
                Err(OperationSemanticError::ExactCastUnsupportedCarriers { source, target })
            );
        }
    }
}
