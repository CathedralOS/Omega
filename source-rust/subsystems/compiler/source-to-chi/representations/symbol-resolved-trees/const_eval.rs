// Single canonical compile-time scalar, arithmetic, rational, cast, and
// expression constant-evaluation kernel shared by Stage 03 (width/extent
// typing), Stage 04 (full side-table constant preparation), and
// `compile_time_invocations/constants`.
//
// Scope boundary: this module evaluates pure syntax + resolved-symbol
// operations over flat scalar values (`ConstScalar`) without depending on
// Stage 03+ typed tables (`typed-trees`) or Stage 04+ prepared tables
// (`prepared-source`). Stage 03 and Stage 04 supply lightweight monomorphic
// environment adapters (`UnsignedConstEnv`, `SignedConstEnv`) and map
// `ConstFoldError` into their own refusal diagnostics.

use core::fmt;

use numerics::arithmetic::ArithmeticDomain;
use source_text::SourceSpan;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, StaticMachineArgument, TableCallExpression,
    UnaryOperator,
};
use syntax_trees::statement::{
    StatementHandle, StatementNode, TableTransition, TransitionExit, TransitionGuardNode,
    TransitionTargetNode,
};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

use crate::side_table::{ResolvedSideTable, SymbolId};

/// Scalar value evaluated by the shared compile-time constant kernel.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstScalar {
    Bool(bool),
    Uint(u64),
    Int(i64),
    FloatBits(u64),
}

/// Exact out-of-range mathematical value reported on unsigned overflow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExactOverflowValue {
    Unsigned(u128),
    Signed(i128),
}

impl fmt::Display for ExactOverflowValue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Unsigned(value) => fmt::Display::fmt(&value, formatter),
            Self::Signed(value) => fmt::Display::fmt(&value, formatter),
        }
    }
}

/// Structured fail-closed error returned by the shared constant evaluator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstFoldError {
    UnsignedOverflow {
        exact: Option<ExactOverflowValue>,
        maximum: u64,
        span: SourceSpan,
    },
    SignedOverflow(SourceSpan),
    ShiftOverflow(SourceSpan),
    CastOverflow(SourceSpan),
    ZeroDivisor(SourceSpan),
    FractionalUntypedDivision(SourceSpan),
}

/// Controls how non-`Exact` arithmetic policies and out-of-range shifts behave
/// during unsigned binary folding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnsignedPolicyMode {
    /// Stage 04 full folding: supports `Wrapping` and `Saturating` policies,
    /// masks `ShiftLeft` to `bit_width`, and reports out-of-range shifts as
    /// `ConstFoldError::ShiftOverflow`.
    FullPolicies,
    /// Stage 03 static-extent/width folding: reports `Exact` overflow (and any
    /// value exceeding `unsigned_maximum`), returns `Ok(None)` for non-`Exact`
    /// `u64` overflow and out-of-range shifts without masking.
    ExactCheckedOnly,
}

/// Inputs to [`eval_binary_scalar`].
#[derive(Debug, Clone, Copy)]
pub struct BinaryScalarOp {
    pub operator: BinaryOperator,
    pub policy: ArithmeticDomain,
    pub negation: bool,
    pub bit_width: Option<u32>,
    pub unsigned_maximum: u64,
    pub untyped_division: bool,
    pub policy_mode: UnsignedPolicyMode,
    pub expression_span: SourceSpan,
    pub right_span: SourceSpan,
}

/// Destination scalar carrier for [`eval_cast_scalar`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarCastTarget {
    SignedInt(Option<u32>),
    UnsignedInt(Option<u32>),
    Float32,
    Float64,
    Bool,
}

#[inline]
pub fn unsigned_width_max(bit_width: Option<u32>) -> u64 {
    match bit_width {
        Some(width) if width > 0 && width < 64 => (1u64 << width) - 1,
        Some(_) | None => u64::MAX,
    }
}

#[inline]
pub fn signed_width_bounds(bit_width: Option<u32>) -> (i64, i64) {
    match bit_width {
        Some(width) if width > 1 && width < 64 => {
            let max = (1i64 << (width - 1)) - 1;
            let min = -(1i64 << (width - 1));
            (min, max)
        }
        Some(_) | None => (i64::MIN, i64::MAX),
    }
}

#[inline]
pub fn wrap_unsigned_to_width(value: u64, bit_width: Option<u32>) -> u64 {
    value & unsigned_width_max(bit_width)
}

#[inline]
pub fn wrap_signed_to_width(value: i64, bit_width: Option<u32>) -> i64 {
    match bit_width {
        Some(width) if width > 0 && width < 64 => {
            let shift = 64 - width;
            (value << shift) >> shift
        }
        Some(_) | None => value,
    }
}

/// Evaluates a unary scalar operator over a constant scalar value.
#[inline]
pub fn eval_unary_scalar(operator: UnaryOperator, operand: ConstScalar) -> Option<ConstScalar> {
    match operator {
        UnaryOperator::LogicalNot => match operand {
            ConstScalar::Bool(flag) => Some(ConstScalar::Bool(!flag)),
            ConstScalar::Uint(_) | ConstScalar::Int(_) | ConstScalar::FloatBits(_) => None,
        },
        UnaryOperator::BitwiseNot => match operand {
            ConstScalar::Uint(value) => Some(ConstScalar::Uint(!value)),
            ConstScalar::Int(value) => Some(ConstScalar::Int(!value)),
            ConstScalar::Bool(_) | ConstScalar::FloatBits(_) => None,
        },
        UnaryOperator::Dereference => None,
    }
}

/// Evaluates a binary scalar operator over two constant scalar values with
/// exact overflow, width, policy, and division-by-zero checks.
pub fn eval_binary_scalar(
    operation: BinaryScalarOp,
    left: ConstScalar,
    right: ConstScalar,
) -> Result<Option<ConstScalar>, ConstFoldError> {
    let BinaryScalarOp {
        operator,
        policy,
        negation,
        bit_width,
        unsigned_maximum,
        untyped_division,
        policy_mode,
        expression_span,
        right_span,
    } = operation;

    // 64-bit constant folding cannot accurately wrap, saturate, or shift wide (>64-bit) integers.
    if bit_width.is_some_and(|width| width > 64) {
        return Ok(None);
    }

    // Normalize mixed Uint/Int operands when one side fits cleanly in the other's domain.
    let (left, right) = match (left, right) {
        (ConstScalar::Uint(lhs), ConstScalar::Int(rhs)) => {
            if let Ok(rhs_u64) = u64::try_from(rhs) {
                (ConstScalar::Uint(lhs), ConstScalar::Uint(rhs_u64))
            } else if let Ok(lhs_i64) = i64::try_from(lhs) {
                (ConstScalar::Int(lhs_i64), ConstScalar::Int(rhs))
            } else {
                (left, right)
            }
        }
        (ConstScalar::Int(lhs), ConstScalar::Uint(rhs)) => {
            if let Ok(lhs_u64) = u64::try_from(lhs) {
                (ConstScalar::Uint(lhs_u64), ConstScalar::Uint(rhs))
            } else if let Ok(rhs_i64) = i64::try_from(rhs) {
                (ConstScalar::Int(lhs), ConstScalar::Int(rhs_i64))
            } else {
                (left, right)
            }
        }
        (ConstScalar::Bool(_), _)
        | (ConstScalar::Uint(_), _)
        | (ConstScalar::Int(_), _)
        | (ConstScalar::FloatBits(_), _) => (left, right),
    };

    let raw_result: Option<ConstScalar> = match (left, right) {
        (ConstScalar::Uint(lhs), ConstScalar::Uint(rhs)) => {
            let max_val = unsigned_maximum;
            match operator {
                BinaryOperator::Add => match (policy_mode, policy) {
                    (_, ArithmeticDomain::Exact) => {
                        match lhs.checked_add(rhs).filter(|&value| value <= max_val) {
                            Some(result) => Some(ConstScalar::Uint(result)),
                            None => {
                                return Err(ConstFoldError::UnsignedOverflow {
                                    exact: Some(ExactOverflowValue::Unsigned(
                                        u128::from(lhs) + u128::from(rhs),
                                    )),
                                    maximum: max_val,
                                    span: expression_span,
                                });
                            }
                        }
                    }
                    (UnsignedPolicyMode::FullPolicies, ArithmeticDomain::Wrapping) => Some(
                        ConstScalar::Uint(wrap_unsigned_to_width(lhs.wrapping_add(rhs), bit_width)),
                    ),
                    (UnsignedPolicyMode::FullPolicies, ArithmeticDomain::Saturating) => {
                        Some(ConstScalar::Uint(lhs.saturating_add(rhs).min(max_val)))
                    }
                    (UnsignedPolicyMode::FullPolicies, ArithmeticDomain::Trapping) => None,
                    (
                        UnsignedPolicyMode::ExactCheckedOnly,
                        ArithmeticDomain::Wrapping
                        | ArithmeticDomain::Saturating
                        | ArithmeticDomain::Trapping,
                    ) => lhs.checked_add(rhs).map(ConstScalar::Uint),
                },
                BinaryOperator::Subtract => match (policy_mode, policy) {
                    (_, ArithmeticDomain::Exact) => match lhs.checked_sub(rhs) {
                        Some(result) => Some(ConstScalar::Uint(result)),
                        None => {
                            return Err(ConstFoldError::UnsignedOverflow {
                                exact: Some(ExactOverflowValue::Signed(
                                    i128::from(lhs) - i128::from(rhs),
                                )),
                                maximum: max_val,
                                span: expression_span,
                            });
                        }
                    },
                    (UnsignedPolicyMode::FullPolicies, ArithmeticDomain::Wrapping) => Some(
                        ConstScalar::Uint(wrap_unsigned_to_width(lhs.wrapping_sub(rhs), bit_width)),
                    ),
                    (UnsignedPolicyMode::FullPolicies, ArithmeticDomain::Saturating) => {
                        Some(ConstScalar::Uint(lhs.saturating_sub(rhs)))
                    }
                    (UnsignedPolicyMode::FullPolicies, ArithmeticDomain::Trapping) => None,
                    (
                        UnsignedPolicyMode::ExactCheckedOnly,
                        ArithmeticDomain::Wrapping
                        | ArithmeticDomain::Saturating
                        | ArithmeticDomain::Trapping,
                    ) => lhs.checked_sub(rhs).map(ConstScalar::Uint),
                },
                BinaryOperator::Multiply => match (policy_mode, policy) {
                    (_, ArithmeticDomain::Exact) => {
                        match lhs.checked_mul(rhs).filter(|&value| value <= max_val) {
                            Some(result) => Some(ConstScalar::Uint(result)),
                            None => {
                                return Err(ConstFoldError::UnsignedOverflow {
                                    exact: Some(ExactOverflowValue::Unsigned(
                                        u128::from(lhs) * u128::from(rhs),
                                    )),
                                    maximum: max_val,
                                    span: expression_span,
                                });
                            }
                        }
                    }
                    (UnsignedPolicyMode::FullPolicies, ArithmeticDomain::Wrapping) => Some(
                        ConstScalar::Uint(wrap_unsigned_to_width(lhs.wrapping_mul(rhs), bit_width)),
                    ),
                    (UnsignedPolicyMode::FullPolicies, ArithmeticDomain::Saturating) => {
                        Some(ConstScalar::Uint(lhs.saturating_mul(rhs).min(max_val)))
                    }
                    (UnsignedPolicyMode::FullPolicies, ArithmeticDomain::Trapping) => None,
                    (
                        UnsignedPolicyMode::ExactCheckedOnly,
                        ArithmeticDomain::Wrapping
                        | ArithmeticDomain::Saturating
                        | ArithmeticDomain::Trapping,
                    ) => lhs.checked_mul(rhs).map(ConstScalar::Uint),
                },
                BinaryOperator::Divide => {
                    if rhs == 0 {
                        return Err(ConstFoldError::ZeroDivisor(right_span));
                    }
                    if untyped_division && lhs % rhs != 0 {
                        return Err(ConstFoldError::FractionalUntypedDivision(expression_span));
                    }
                    Some(ConstScalar::Uint(lhs / rhs))
                }
                BinaryOperator::Modulo => {
                    if rhs == 0 {
                        return Err(ConstFoldError::ZeroDivisor(right_span));
                    }
                    Some(ConstScalar::Uint(lhs % rhs))
                }
                BinaryOperator::BitwiseAnd => Some(ConstScalar::Uint(lhs & rhs)),
                BinaryOperator::BitwiseOr => Some(ConstScalar::Uint(lhs | rhs)),
                BinaryOperator::BitwiseXor => Some(ConstScalar::Uint(lhs ^ rhs)),
                BinaryOperator::ShiftLeft => match policy_mode {
                    UnsignedPolicyMode::FullPolicies => {
                        let max_shift = bit_width.unwrap_or(64);
                        match u32::try_from(rhs)
                            .ok()
                            .filter(|&shift| shift < max_shift)
                            .and_then(|shift| lhs.checked_shl(shift))
                        {
                            Some(result) => {
                                Some(ConstScalar::Uint(wrap_unsigned_to_width(result, bit_width)))
                            }
                            None => return Err(ConstFoldError::ShiftOverflow(expression_span)),
                        }
                    }
                    UnsignedPolicyMode::ExactCheckedOnly => u32::try_from(rhs)
                        .ok()
                        .and_then(|shift| lhs.checked_shl(shift))
                        .map(ConstScalar::Uint),
                },
                BinaryOperator::ShiftRight => match policy_mode {
                    UnsignedPolicyMode::FullPolicies => {
                        let max_shift = bit_width.unwrap_or(64);
                        match u32::try_from(rhs)
                            .ok()
                            .filter(|&shift| shift < max_shift)
                            .and_then(|shift| lhs.checked_shr(shift))
                        {
                            Some(result) => Some(ConstScalar::Uint(result)),
                            None => return Err(ConstFoldError::ShiftOverflow(expression_span)),
                        }
                    }
                    UnsignedPolicyMode::ExactCheckedOnly => u32::try_from(rhs)
                        .ok()
                        .and_then(|shift| lhs.checked_shr(shift))
                        .map(ConstScalar::Uint),
                },
                BinaryOperator::Equal => Some(ConstScalar::Bool(lhs == rhs)),
                BinaryOperator::NotEqual => Some(ConstScalar::Bool(lhs != rhs)),
                BinaryOperator::Less => Some(ConstScalar::Bool(lhs < rhs)),
                BinaryOperator::LessOrEqual => Some(ConstScalar::Bool(lhs <= rhs)),
                BinaryOperator::Greater => Some(ConstScalar::Bool(lhs > rhs)),
                BinaryOperator::GreaterOrEqual => Some(ConstScalar::Bool(lhs >= rhs)),
                BinaryOperator::And | BinaryOperator::Or => None,
            }
        }
        (ConstScalar::Int(lhs), ConstScalar::Int(rhs)) => {
            let (minimum_value, max_val) = signed_width_bounds(bit_width);
            match operator {
                BinaryOperator::Add => match policy {
                    ArithmeticDomain::Exact => match lhs
                        .checked_add(rhs)
                        .filter(|&value| value >= minimum_value && value <= max_val)
                    {
                        Some(result) => Some(ConstScalar::Int(result)),
                        None => return Err(ConstFoldError::SignedOverflow(expression_span)),
                    },
                    ArithmeticDomain::Wrapping => Some(ConstScalar::Int(wrap_signed_to_width(
                        lhs.wrapping_add(rhs),
                        bit_width,
                    ))),
                    ArithmeticDomain::Saturating => Some(ConstScalar::Int(
                        lhs.saturating_add(rhs).clamp(minimum_value, max_val),
                    )),
                    ArithmeticDomain::Trapping => None,
                },
                BinaryOperator::Subtract => match policy {
                    ArithmeticDomain::Exact => match lhs
                        .checked_sub(rhs)
                        .filter(|&value| value >= minimum_value && value <= max_val)
                    {
                        Some(result) => Some(ConstScalar::Int(result)),
                        None => return Err(ConstFoldError::SignedOverflow(expression_span)),
                    },
                    ArithmeticDomain::Wrapping => Some(ConstScalar::Int(wrap_signed_to_width(
                        lhs.wrapping_sub(rhs),
                        bit_width,
                    ))),
                    ArithmeticDomain::Saturating => Some(ConstScalar::Int(
                        lhs.saturating_sub(rhs).clamp(minimum_value, max_val),
                    )),
                    ArithmeticDomain::Trapping => None,
                },
                BinaryOperator::Multiply => match policy {
                    ArithmeticDomain::Exact => match lhs
                        .checked_mul(rhs)
                        .filter(|&value| value >= minimum_value && value <= max_val)
                    {
                        Some(result) => Some(ConstScalar::Int(result)),
                        None => return Err(ConstFoldError::SignedOverflow(expression_span)),
                    },
                    ArithmeticDomain::Wrapping => Some(ConstScalar::Int(wrap_signed_to_width(
                        lhs.wrapping_mul(rhs),
                        bit_width,
                    ))),
                    ArithmeticDomain::Saturating => Some(ConstScalar::Int(
                        lhs.saturating_mul(rhs).clamp(minimum_value, max_val),
                    )),
                    ArithmeticDomain::Trapping => None,
                },
                BinaryOperator::Divide => {
                    if rhs == 0 {
                        return Err(ConstFoldError::ZeroDivisor(right_span));
                    }
                    if untyped_division && lhs.checked_rem(rhs) != Some(0) {
                        return Err(ConstFoldError::FractionalUntypedDivision(expression_span));
                    }
                    match lhs
                        .checked_div(rhs)
                        .filter(|&value| value >= minimum_value && value <= max_val)
                    {
                        Some(result) => Some(ConstScalar::Int(result)),
                        None => return Err(ConstFoldError::SignedOverflow(expression_span)),
                    }
                }
                BinaryOperator::Modulo => {
                    if rhs == 0 {
                        return Err(ConstFoldError::ZeroDivisor(right_span));
                    }
                    match lhs.checked_rem(rhs) {
                        Some(result) => Some(ConstScalar::Int(result)),
                        None => return Err(ConstFoldError::SignedOverflow(expression_span)),
                    }
                }
                BinaryOperator::BitwiseAnd => Some(ConstScalar::Int(lhs & rhs)),
                BinaryOperator::BitwiseOr => Some(ConstScalar::Int(lhs | rhs)),
                BinaryOperator::BitwiseXor => Some(ConstScalar::Int(lhs ^ rhs)),
                BinaryOperator::ShiftLeft => {
                    let max_shift = bit_width.unwrap_or(64);
                    match u32::try_from(rhs)
                        .ok()
                        .filter(|&shift| shift < max_shift)
                        .and_then(|shift| lhs.checked_shl(shift))
                    {
                        Some(result) => {
                            Some(ConstScalar::Int(wrap_signed_to_width(result, bit_width)))
                        }
                        None => return Err(ConstFoldError::ShiftOverflow(expression_span)),
                    }
                }
                BinaryOperator::ShiftRight => {
                    let max_shift = bit_width.unwrap_or(64);
                    match u32::try_from(rhs)
                        .ok()
                        .filter(|&shift| shift < max_shift)
                        .and_then(|shift| lhs.checked_shr(shift))
                    {
                        Some(result) => Some(ConstScalar::Int(result)),
                        None => return Err(ConstFoldError::ShiftOverflow(expression_span)),
                    }
                }
                BinaryOperator::Equal => Some(ConstScalar::Bool(lhs == rhs)),
                BinaryOperator::NotEqual => Some(ConstScalar::Bool(lhs != rhs)),
                BinaryOperator::Less => Some(ConstScalar::Bool(lhs < rhs)),
                BinaryOperator::LessOrEqual => Some(ConstScalar::Bool(lhs <= rhs)),
                BinaryOperator::Greater => Some(ConstScalar::Bool(lhs > rhs)),
                BinaryOperator::GreaterOrEqual => Some(ConstScalar::Bool(lhs >= rhs)),
                BinaryOperator::And | BinaryOperator::Or => None,
            }
        }
        (ConstScalar::Uint(0) | ConstScalar::Int(0), ConstScalar::FloatBits(rhs_bits))
            if negation && operator == BinaryOperator::Subtract =>
        {
            Some(ConstScalar::FloatBits(rhs_bits ^ (1u64 << 63)))
        }
        (ConstScalar::FloatBits(lhs_bits), ConstScalar::FloatBits(rhs_bits)) => {
            let lhs = f64::from_bits(lhs_bits);
            let rhs = f64::from_bits(rhs_bits);
            match operator {
                BinaryOperator::Add => Some(ConstScalar::FloatBits((lhs + rhs).to_bits())),
                BinaryOperator::Subtract if negation => {
                    Some(ConstScalar::FloatBits(rhs_bits ^ (1u64 << 63)))
                }
                BinaryOperator::Subtract => Some(ConstScalar::FloatBits((lhs - rhs).to_bits())),
                BinaryOperator::Multiply => Some(ConstScalar::FloatBits((lhs * rhs).to_bits())),
                BinaryOperator::Divide => Some(ConstScalar::FloatBits((lhs / rhs).to_bits())),
                BinaryOperator::Modulo => Some(ConstScalar::FloatBits((lhs % rhs).to_bits())),
                BinaryOperator::Equal => Some(ConstScalar::Bool(lhs == rhs)),
                BinaryOperator::NotEqual => Some(ConstScalar::Bool(lhs != rhs)),
                BinaryOperator::Less => Some(ConstScalar::Bool(lhs < rhs)),
                BinaryOperator::LessOrEqual => Some(ConstScalar::Bool(lhs <= rhs)),
                BinaryOperator::Greater => Some(ConstScalar::Bool(lhs > rhs)),
                BinaryOperator::GreaterOrEqual => Some(ConstScalar::Bool(lhs >= rhs)),
                BinaryOperator::And
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
                | BinaryOperator::Or
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight => None,
            }
        }
        (ConstScalar::Bool(lhs), ConstScalar::Bool(rhs)) => match operator {
            BinaryOperator::And => Some(ConstScalar::Bool(lhs && rhs)),
            BinaryOperator::Or => Some(ConstScalar::Bool(lhs || rhs)),
            BinaryOperator::Equal => Some(ConstScalar::Bool(lhs == rhs)),
            BinaryOperator::NotEqual => Some(ConstScalar::Bool(lhs != rhs)),
            BinaryOperator::Add
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::Divide
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Modulo
            | BinaryOperator::Multiply
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::Subtract => None,
        },
        (
            ConstScalar::Bool(_),
            ConstScalar::Uint(_) | ConstScalar::Int(_) | ConstScalar::FloatBits(_),
        )
        | (
            ConstScalar::Uint(_),
            ConstScalar::Bool(_) | ConstScalar::Int(_) | ConstScalar::FloatBits(_),
        )
        | (
            ConstScalar::Int(_),
            ConstScalar::Bool(_) | ConstScalar::Uint(_) | ConstScalar::FloatBits(_),
        )
        | (
            ConstScalar::FloatBits(_),
            ConstScalar::Bool(_) | ConstScalar::Uint(_) | ConstScalar::Int(_),
        ) => None,
    };

    Ok(match raw_result {
        Some(ConstScalar::Bool(flag)) if negation => Some(ConstScalar::Bool(!flag)),
        Some(other) => Some(other),
        None => None,
    })
}

/// Evaluates a scalar cast with exact carrier range checks.
pub fn eval_cast_scalar(
    value: ConstScalar,
    target: ScalarCastTarget,
    span: SourceSpan,
) -> Result<Option<ConstScalar>, ConstFoldError> {
    match (target, value) {
        (ScalarCastTarget::SignedInt(bit_width), ConstScalar::Uint(unsigned_value)) => {
            let (minimum_value, max_val) = signed_width_bounds(bit_width);
            match i64::try_from(unsigned_value)
                .ok()
                .filter(|&converted| converted >= minimum_value && converted <= max_val)
            {
                Some(converted) => Ok(Some(ConstScalar::Int(converted))),
                None => Err(ConstFoldError::CastOverflow(span)),
            }
        }
        (ScalarCastTarget::UnsignedInt(bit_width), ConstScalar::Uint(unsigned_value)) => {
            let max_val = unsigned_width_max(bit_width);
            if unsigned_value <= max_val {
                Ok(Some(ConstScalar::Uint(unsigned_value)))
            } else {
                Err(ConstFoldError::CastOverflow(span))
            }
        }
        (ScalarCastTarget::UnsignedInt(bit_width), ConstScalar::Int(signed_value)) => {
            let max_val = unsigned_width_max(bit_width);
            match u64::try_from(signed_value)
                .ok()
                .filter(|&converted| converted <= max_val)
            {
                Some(converted) => Ok(Some(ConstScalar::Uint(converted))),
                None => Err(ConstFoldError::CastOverflow(span)),
            }
        }
        (ScalarCastTarget::SignedInt(bit_width), ConstScalar::Int(signed_value)) => {
            let (minimum_value, max_val) = signed_width_bounds(bit_width);
            if signed_value >= minimum_value && signed_value <= max_val {
                Ok(Some(ConstScalar::Int(signed_value)))
            } else {
                Err(ConstFoldError::CastOverflow(span))
            }
        }
        (ScalarCastTarget::SignedInt(_), ConstScalar::Bool(flag)) => {
            Ok(Some(ConstScalar::Int(i64::from(flag))))
        }
        (ScalarCastTarget::UnsignedInt(_), ConstScalar::Bool(flag)) => {
            Ok(Some(ConstScalar::Uint(u64::from(flag))))
        }
        (
            ScalarCastTarget::Float32 | ScalarCastTarget::Float64,
            ConstScalar::Uint(unsigned_value),
        ) => Ok(Some(ConstScalar::FloatBits(
            (unsigned_value as f64).to_bits(),
        ))),
        (ScalarCastTarget::Float32 | ScalarCastTarget::Float64, ConstScalar::Int(signed_value)) => {
            Ok(Some(ConstScalar::FloatBits(
                (signed_value as f64).to_bits(),
            )))
        }
        (ScalarCastTarget::Float32, ConstScalar::FloatBits(bits)) => {
            let narrowed = f64::from(f64::from_bits(bits) as f32);
            Ok(Some(ConstScalar::FloatBits(narrowed.to_bits())))
        }
        (ScalarCastTarget::Float64, ConstScalar::FloatBits(bits)) => {
            Ok(Some(ConstScalar::FloatBits(bits)))
        }
        (ScalarCastTarget::Bool, ConstScalar::Bool(flag)) => Ok(Some(ConstScalar::Bool(flag))),
        (
            ScalarCastTarget::SignedInt(_) | ScalarCastTarget::UnsignedInt(_),
            ConstScalar::FloatBits(_),
        )
        | (ScalarCastTarget::Float32 | ScalarCastTarget::Float64, ConstScalar::Bool(_))
        | (
            ScalarCastTarget::Bool,
            ConstScalar::Uint(_) | ConstScalar::Int(_) | ConstScalar::FloatBits(_),
        ) => Ok(None),
    }
}

/// Evaluates checked `i128` arithmetic for signed compile-time expressions.
#[inline]
pub fn eval_binary_i128(operator: BinaryOperator, left: i128, right: i128) -> Option<i128> {
    match operator {
        BinaryOperator::Add => left.checked_add(right),
        BinaryOperator::Subtract => left.checked_sub(right),
        BinaryOperator::Multiply => left.checked_mul(right),
        BinaryOperator::Divide if right != 0 => left.checked_div(right),
        BinaryOperator::Modulo if right != 0 => left.checked_rem(right),
        BinaryOperator::And
        | BinaryOperator::BitwiseAnd
        | BinaryOperator::BitwiseOr
        | BinaryOperator::BitwiseXor
        | BinaryOperator::Divide
        | BinaryOperator::Equal
        | BinaryOperator::Greater
        | BinaryOperator::GreaterOrEqual
        | BinaryOperator::Less
        | BinaryOperator::LessOrEqual
        | BinaryOperator::Modulo
        | BinaryOperator::NotEqual
        | BinaryOperator::Or
        | BinaryOperator::ShiftLeft
        | BinaryOperator::ShiftRight => None,
    }
}

pub fn gcd_i128(mut left: i128, mut right: i128) -> i128 {
    left = left.abs();
    right = right.abs();
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    if left == 0 { 1 } else { left }
}

pub fn reduce_rational(numerator: i128, denominator: i128) -> Option<(i128, i128)> {
    if denominator == 0 {
        return None;
    }
    let (num, den) = if denominator < 0 {
        (numerator.checked_neg()?, denominator.checked_neg()?)
    } else {
        (numerator, denominator)
    };
    let divisor = gcd_i128(num, den);
    Some((num / divisor, den / divisor))
}

/// Returns true when `expression` consists solely of untyped integer literals,
/// empty-statement blocks, unary ops, and binary ops.
pub fn is_untyped_numeric_const_expr(syntax: &SyntaxTrees, expression: ExpressionHandle) -> bool {
    if !expression.is_valid() {
        return false;
    }
    match syntax.expressions.expression(expression) {
        ExpressionNode::Integer(literal) => literal.landing().is_none(),
        ExpressionNode::Block(block) if block.statements.is_empty() && block.tail.is_valid() => {
            is_untyped_numeric_const_expr(syntax, block.tail)
        }
        ExpressionNode::Unary(unary) => is_untyped_numeric_const_expr(syntax, unary.operand),
        ExpressionNode::Binary(binary) => {
            is_untyped_numeric_const_expr(syntax, binary.left)
                && is_untyped_numeric_const_expr(syntax, binary.right)
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Call(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => false,
    }
}

/// Evaluates an exact-policy anonymous rational expression tree over untyped
/// integer literals, recording whether any intermediate quotient was fractional.
pub fn evaluate_exact_rational_const(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    fractional: &mut bool,
    fractional_expression: &mut Option<ExpressionHandle>,
) -> Option<(i128, i128)> {
    match syntax.expressions.expression(expression) {
        ExpressionNode::Integer(literal) => {
            if literal.landing().is_some() {
                return None;
            }
            let value = i128::from(literal.value_u64()?);
            Some((value, 1))
        }
        ExpressionNode::Block(block) if block.statements.is_empty() && block.tail.is_valid() => {
            evaluate_exact_rational_const(syntax, block.tail, fractional, fractional_expression)
        }
        ExpressionNode::Binary(binary) if binary.policy == ArithmeticDomain::Exact => {
            let (l_num, l_den) = evaluate_exact_rational_const(
                syntax,
                binary.left,
                fractional,
                fractional_expression,
            )?;
            let (r_num, r_den) = evaluate_exact_rational_const(
                syntax,
                binary.right,
                fractional,
                fractional_expression,
            )?;
            match binary.operator {
                BinaryOperator::Add => {
                    let num = l_num
                        .checked_mul(r_den)?
                        .checked_add(r_num.checked_mul(l_den)?)?;
                    let denominator = l_den.checked_mul(r_den)?;
                    reduce_rational(num, denominator)
                }
                BinaryOperator::Subtract => {
                    let num = l_num
                        .checked_mul(r_den)?
                        .checked_sub(r_num.checked_mul(l_den)?)?;
                    let denominator = l_den.checked_mul(r_den)?;
                    reduce_rational(num, denominator)
                }
                BinaryOperator::Multiply => {
                    let num = l_num.checked_mul(r_num)?;
                    let denominator = l_den.checked_mul(r_den)?;
                    reduce_rational(num, denominator)
                }
                BinaryOperator::Divide => {
                    if r_num == 0 {
                        return None;
                    }
                    let num = l_num.checked_mul(r_den)?;
                    let denominator = l_den.checked_mul(r_num)?;
                    let reduced = reduce_rational(num, denominator)?;
                    if reduced.1 != 1 {
                        *fractional = true;
                        fractional_expression.get_or_insert(expression);
                    }
                    Some(reduced)
                }
                BinaryOperator::And
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
                | BinaryOperator::Equal
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Modulo
                | BinaryOperator::NotEqual
                | BinaryOperator::Or
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight => None,
            }
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Call(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => None,
    }
}

/// Resolves a call's callee symbol from `ResolvedSideTable`, checking the call
/// expression itself first and falling back to `call.callee`.
#[inline]
pub fn resolved_call_callee_symbol(
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    expression: ExpressionHandle,
    call: &TableCallExpression,
) -> Option<SymbolId> {
    resolved
        .expression_symbol(dense_index, expression)
        .or_else(|| {
            call.callee
                .is_valid()
                .then(|| resolved.expression_symbol(dense_index, call.callee))
                .flatten()
        })
}

/// Resolves a call's callee symbol checking `call.callee` first and falling
/// back to the enclosing call expression handle.
#[inline]
pub fn resolved_call_callee_symbol_callee_first(
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    expression: ExpressionHandle,
    call: &TableCallExpression,
) -> Option<SymbolId> {
    call.callee
        .is_valid()
        .then(|| resolved.expression_symbol(dense_index, call.callee))
        .flatten()
        .or_else(|| resolved.expression_symbol(dense_index, expression))
}

/// Returns the static machine/type arguments attached to a call, whether
/// written directly on the call (`foo::<T>()`) or on its callee name.
#[inline]
pub fn call_static_arguments<'a>(
    syntax: &'a SyntaxTrees,
    call: &'a TableCallExpression,
) -> &'a [StaticMachineArgument] {
    if !call.machine_arguments.is_empty() {
        &call.machine_arguments
    } else if call.callee.is_valid()
        && let ExpressionNode::Name {
            application: Some(application),
            ..
        } = syntax.expressions.expression(call.callee)
    {
        &application.arguments
    } else {
        &[]
    }
}

/// Returns the transition when `statement` is an unconditional, pattern-free,
/// continuation-free `StatementNode::Transition`.
#[inline]
pub fn unconditional_transition(
    syntax: &SyntaxTrees,
    statement: StatementHandle,
) -> Option<&TableTransition> {
    let StatementNode::Transition(transfer_handle) = syntax.statements.statement(statement) else {
        return None;
    };
    let transfer = syntax.statements.transition(*transfer_handle);
    (matches!(transfer.guard, TransitionGuardNode::Always)
        && transfer.patterns.is_empty()
        && !transfer.continuation.is_valid())
    .then_some(transfer)
}

/// Extracts the returned value expression of a single unconditional exit
/// statement (`StatementNode::Expression` or an unconditional value
/// `StatementNode::Transition`).
#[inline]
pub fn unconditional_value_result(
    syntax: &SyntaxTrees,
    statement: StatementHandle,
    require_ordinary_exit: bool,
) -> Option<ExpressionHandle> {
    match syntax.statements.statement(statement) {
        StatementNode::Expression(expression) => Some(*expression),
        StatementNode::Transition(transfer_handle) => {
            let transfer = syntax.statements.transition(*transfer_handle);
            let exit_ok =
                !require_ordinary_exit || matches!(transfer.exit, TransitionExit::Ordinary);
            if !(exit_ok
                && matches!(transfer.guard, TransitionGuardNode::Always)
                && transfer.patterns.is_empty()
                && !transfer.continuation.is_valid()
                && transfer.target.is_valid())
            {
                return None;
            }
            match syntax.statements.transition_target(transfer.target) {
                TransitionTargetNode::Value(value) => Some(*value),
                TransitionTargetNode::Named(_) | TransitionTargetNode::Terminal => None,
            }
        }
        StatementNode::Assembly(_)
        | StatementNode::RootBinding(_)
        | StatementNode::AssemblyFact(_)
        | StatementNode::Assignment(_)
        | StatementNode::Call(_)
        | StatementNode::Dispatch(_)
        | StatementNode::LocalData(_)
        | StatementNode::ProofOutputBindingStatement(_)
        | StatementNode::AuthoredAssembly(_) => None,
    }
}

/// Monomorphic environment hook supplied to [`fold_unsigned_const_expr`].
pub trait UnsignedConstEnv {
    fn lookup_symbol_u64(&self, symbol: SymbolId) -> Option<u64>;
    fn eval_call_u64(
        &self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
        depth: usize,
    ) -> Option<u64>;
}

/// Evaluates an unsigned constant expression tree against `maximum` using the
/// shared [`eval_binary_scalar`] arithmetic engine. Preserves fail-closed zero
/// divisor detection even when the left operand is symbolic.
pub fn fold_unsigned_const_expr<E: UnsignedConstEnv>(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    env: &E,
    handle: ExpressionHandle,
    depth: usize,
    maximum: u64,
) -> Result<Option<u64>, ConstFoldError> {
    if !handle.is_valid() || depth >= 32 {
        return Ok(None);
    }
    let value = match syntax.expressions.expression(handle) {
        ExpressionNode::Integer(literal) => literal.value_u64(),
        ExpressionNode::Call(call) => env.eval_call_u64(handle, call, depth + 1),
        ExpressionNode::Name { .. } => {
            let Some(symbol) = resolved.expression_symbol(dense_index, handle) else {
                return Ok(None);
            };
            env.lookup_symbol_u64(symbol)
        }
        ExpressionNode::Binary(binary) => {
            let left = fold_unsigned_const_expr(
                syntax,
                dense_index,
                resolved,
                env,
                binary.left,
                depth + 1,
                maximum,
            )?;
            let right = fold_unsigned_const_expr(
                syntax,
                dense_index,
                resolved,
                env,
                binary.right,
                depth + 1,
                maximum,
            )?;
            if matches!(
                binary.operator,
                BinaryOperator::Divide | BinaryOperator::Modulo
            ) && right == Some(0)
            {
                return Err(ConstFoldError::ZeroDivisor(
                    syntax.expressions.source_span(binary.right),
                ));
            }
            let (Some(left), Some(right)) = (left, right) else {
                return Ok(None);
            };
            match eval_binary_scalar(
                BinaryScalarOp {
                    operator: binary.operator,
                    policy: binary.policy,
                    negation: false,
                    bit_width: None,
                    unsigned_maximum: u64::MAX,
                    untyped_division: false,
                    policy_mode: UnsignedPolicyMode::ExactCheckedOnly,
                    expression_span: syntax.expressions.source_span(handle),
                    right_span: syntax.expressions.source_span(binary.right),
                },
                ConstScalar::Uint(left),
                ConstScalar::Uint(right),
            )? {
                Some(ConstScalar::Uint(result)) => Some(result),
                Some(ConstScalar::Bool(_) | ConstScalar::Int(_) | ConstScalar::FloatBits(_))
                | None => None,
            }
        }
        ExpressionNode::Cast(cast_handle) => fold_unsigned_const_expr(
            syntax,
            dense_index,
            resolved,
            env,
            syntax.expressions.cast(*cast_handle).value,
            depth + 1,
            u64::MAX,
        )?,
        ExpressionNode::Block(block) => {
            if syntax
                .statements
                .block_statements(block.statements)
                .is_empty()
                && block.tail.is_valid()
            {
                fold_unsigned_const_expr(
                    syntax,
                    dense_index,
                    resolved,
                    env,
                    block.tail,
                    depth + 1,
                    maximum,
                )?
            } else {
                None
            }
        }
        ExpressionNode::Match(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => None,
    };
    if value.is_some_and(|folded| folded > maximum) {
        return Err(ConstFoldError::UnsignedOverflow {
            exact: None,
            maximum,
            span: syntax.expressions.source_span(handle),
        });
    }
    Ok(value)
}

/// Monomorphic environment hook supplied to [`eval_signed_i128_const_expr`].
pub trait SignedConstEnv {
    fn resolve_nullary_machine_result(
        &self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
    ) -> Option<ExpressionHandle>;
}

/// Evaluates a signed `i128` constant expression tree (used for signed const
/// argument validation).
pub fn eval_signed_i128_const_expr<E: SignedConstEnv>(
    syntax: &SyntaxTrees,
    env: &E,
    handle: ExpressionHandle,
    depth: usize,
) -> Option<i128> {
    if !handle.is_valid() || depth >= 32 {
        return None;
    }
    match syntax.expressions.expression(handle) {
        ExpressionNode::Integer(literal) => literal.value_u64().map(i128::from),
        ExpressionNode::Binary(binary) => {
            let left = eval_signed_i128_const_expr(syntax, env, binary.left, depth + 1)?;
            let right = eval_signed_i128_const_expr(syntax, env, binary.right, depth + 1)?;
            eval_binary_i128(binary.operator, left, right)
        }
        ExpressionNode::Cast(cast_handle) => eval_signed_i128_const_expr(
            syntax,
            env,
            syntax.expressions.cast(*cast_handle).value,
            depth + 1,
        ),
        ExpressionNode::Block(block) => {
            if syntax.items.statements(block.statements).is_empty() && block.tail.is_valid() {
                eval_signed_i128_const_expr(syntax, env, block.tail, depth + 1)
            } else {
                None
            }
        }
        ExpressionNode::Call(call) => {
            let result_expression = env.resolve_nullary_machine_result(handle, call)?;
            eval_signed_i128_const_expr(syntax, env, result_expression, depth + 1)
        }
        ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Match(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::String(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::ZeroValue(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_text::Span;

    fn span(start: usize, end: usize) -> SourceSpan {
        SourceSpan {
            source_id: source_text::SourceId(0),
            span: Span { start, end },
        }
    }

    fn full_op(
        operator: BinaryOperator,
        policy: ArithmeticDomain,
        bit_width: Option<u32>,
    ) -> BinaryScalarOp {
        BinaryScalarOp {
            operator,
            policy,
            negation: false,
            bit_width,
            unsigned_maximum: unsigned_width_max(bit_width),
            untyped_division: false,
            policy_mode: UnsignedPolicyMode::FullPolicies,
            expression_span: span(1, 5),
            right_span: span(4, 5),
        }
    }

    #[test]
    fn binary_scalar_unsigned_policies_and_overflow_twins() {
        // Exact u8: in-range vs overflow carries exact value & maximum.
        assert_eq!(
            eval_binary_scalar(
                full_op(BinaryOperator::Add, ArithmeticDomain::Exact, Some(8)),
                ConstScalar::Uint(200),
                ConstScalar::Uint(55),
            ),
            Ok(Some(ConstScalar::Uint(255)))
        );
        assert_eq!(
            eval_binary_scalar(
                full_op(BinaryOperator::Add, ArithmeticDomain::Exact, Some(8)),
                ConstScalar::Uint(200),
                ConstScalar::Uint(56),
            ),
            Err(ConstFoldError::UnsignedOverflow {
                exact: Some(ExactOverflowValue::Unsigned(256)),
                maximum: 255,
                span: span(1, 5),
            })
        );
        // Exact underflow carries negative signed exact value.
        assert_eq!(
            eval_binary_scalar(
                full_op(BinaryOperator::Subtract, ArithmeticDomain::Exact, Some(8)),
                ConstScalar::Uint(3),
                ConstScalar::Uint(5),
            ),
            Err(ConstFoldError::UnsignedOverflow {
                exact: Some(ExactOverflowValue::Signed(-2)),
                maximum: 255,
                span: span(1, 5),
            })
        );
        // Wrapping, Saturating, and Trapping.
        assert_eq!(
            eval_binary_scalar(
                full_op(BinaryOperator::Add, ArithmeticDomain::Wrapping, Some(8)),
                ConstScalar::Uint(250),
                ConstScalar::Uint(10),
            ),
            Ok(Some(ConstScalar::Uint(4)))
        );
        assert_eq!(
            eval_binary_scalar(
                full_op(BinaryOperator::Add, ArithmeticDomain::Saturating, Some(8)),
                ConstScalar::Uint(250),
                ConstScalar::Uint(10),
            ),
            Ok(Some(ConstScalar::Uint(255)))
        );
        assert_eq!(
            eval_binary_scalar(
                full_op(BinaryOperator::Add, ArithmeticDomain::Trapping, Some(8)),
                ConstScalar::Uint(250),
                ConstScalar::Uint(10),
            ),
            Ok(None)
        );
    }

    #[test]
    fn binary_scalar_division_shifts_and_signed_twins() {
        // Division by zero reports right_span.
        assert_eq!(
            eval_binary_scalar(
                full_op(BinaryOperator::Divide, ArithmeticDomain::Exact, Some(64)),
                ConstScalar::Uint(10),
                ConstScalar::Uint(0),
            ),
            Err(ConstFoldError::ZeroDivisor(span(4, 5)))
        );
        // Untyped division accepts exact quotient and rejects fractional quotient.
        let mut untyped_div = full_op(BinaryOperator::Divide, ArithmeticDomain::Exact, None);
        untyped_div.untyped_division = true;
        assert_eq!(
            eval_binary_scalar(untyped_div, ConstScalar::Uint(12), ConstScalar::Uint(4)),
            Ok(Some(ConstScalar::Uint(3)))
        );
        assert_eq!(
            eval_binary_scalar(untyped_div, ConstScalar::Uint(12), ConstScalar::Uint(5)),
            Err(ConstFoldError::FractionalUntypedDivision(span(1, 5)))
        );
        // Shift overflow vs ExactCheckedOnly behavior.
        assert_eq!(
            eval_binary_scalar(
                full_op(BinaryOperator::ShiftLeft, ArithmeticDomain::Exact, Some(8)),
                ConstScalar::Uint(1),
                ConstScalar::Uint(8),
            ),
            Err(ConstFoldError::ShiftOverflow(span(1, 5)))
        );
        let stage03_shift = BinaryScalarOp {
            policy_mode: UnsignedPolicyMode::ExactCheckedOnly,
            bit_width: None,
            unsigned_maximum: u64::MAX,
            ..full_op(BinaryOperator::ShiftLeft, ArithmeticDomain::Exact, None)
        };
        assert_eq!(
            eval_binary_scalar(stage03_shift, ConstScalar::Uint(1), ConstScalar::Uint(64)),
            Ok(None)
        );
        // Signed i8 overflow vs wrapping.
        assert_eq!(
            eval_binary_scalar(
                full_op(BinaryOperator::Add, ArithmeticDomain::Exact, Some(8)),
                ConstScalar::Int(127),
                ConstScalar::Int(1),
            ),
            Err(ConstFoldError::SignedOverflow(span(1, 5)))
        );
        assert_eq!(
            eval_binary_scalar(
                full_op(BinaryOperator::Add, ArithmeticDomain::Wrapping, Some(8)),
                ConstScalar::Int(127),
                ConstScalar::Int(1),
            ),
            Ok(Some(ConstScalar::Int(-128)))
        );
    }

    #[test]
    fn unary_cast_and_rational_twins() {
        assert_eq!(
            eval_unary_scalar(UnaryOperator::LogicalNot, ConstScalar::Bool(true)),
            Some(ConstScalar::Bool(false))
        );
        assert_eq!(
            eval_unary_scalar(UnaryOperator::BitwiseNot, ConstScalar::Uint(0)),
            Some(ConstScalar::Uint(u64::MAX))
        );
        assert_eq!(
            eval_unary_scalar(UnaryOperator::Dereference, ConstScalar::Uint(1)),
            None
        );

        assert_eq!(
            eval_cast_scalar(
                ConstScalar::Uint(255),
                ScalarCastTarget::UnsignedInt(Some(8)),
                span(0, 3),
            ),
            Ok(Some(ConstScalar::Uint(255)))
        );
        assert_eq!(
            eval_cast_scalar(
                ConstScalar::Uint(256),
                ScalarCastTarget::UnsignedInt(Some(8)),
                span(0, 3),
            ),
            Err(ConstFoldError::CastOverflow(span(0, 3)))
        );
        assert_eq!(
            eval_cast_scalar(
                ConstScalar::Int(-1),
                ScalarCastTarget::UnsignedInt(Some(8)),
                span(0, 3),
            ),
            Err(ConstFoldError::CastOverflow(span(0, 3)))
        );

        assert_eq!(reduce_rational(-6, -4), Some((3, 2)));
        assert_eq!(reduce_rational(5, 0), None);
        assert_eq!(eval_binary_i128(BinaryOperator::Subtract, 3, 10), Some(-7));
        assert_eq!(eval_binary_i128(BinaryOperator::Divide, 10, 0), None);
    }
}
