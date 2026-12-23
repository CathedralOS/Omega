// Type validation, `ValueTypes` lookup, and denotation/result-equation construction for goal-free scalar leaf operations.

use crate::operations::OperationSemanticTag;
use crate::{
    GoalFreeScalarLeafSchema, OperationSemanticError, ScalarLeafDenotation, ScalarLeafFactShape,
    ScalarLeafOperandShape, ScalarLeafResultShape, operation_semantic_row,
};
use semantic_vocabulary::{IntegerValue, Proposition, ScalarTerm, ScalarType, ValueId};
use terminal_psi::{Operation, OperationKind};

/// The scalar type of each value the scalar-leaf semantics reads. A
/// caller that holds value types in a dense table passes the table; it
/// need not build a map keyed by value identity to ask.
pub trait ValueTypes {
    fn value_type(&self, value: ValueId) -> Option<ScalarType>;
}

impl ValueTypes for arena::IdTable<ValueId, ScalarType> {
    fn value_type(&self, value: ValueId) -> Option<ScalarType> {
        self.get(value).copied()
    }
}

/// Value types read from declarations whose identities need not be
/// dense: indexed in O(1) when densely 1-based, otherwise searched by
/// binary search.
pub struct SortedValueTypes {
    rows: Vec<(ValueId, ScalarType)>, // Strictly ascending by `ValueId` with no duplicate IDs.
    dense: bool, // True iff row `i` has `ValueId == i + 1`, enabling direct O(1) indexing.
}

impl SortedValueTypes {
    /// `None` when one value is declared twice.
    pub fn new(mut rows: Vec<(ValueId, ScalarType)>) -> Option<Self> {
        let dense = if rows
            .iter()
            .enumerate()
            .all(|(index, (value, _))| value.get() == (index + 1) as u64)
        {
            true
        } else {
            rows.sort_unstable_by_key(|(value, _)| *value);
            if rows.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return None;
            }
            rows.iter()
                .enumerate()
                .all(|(index, (value, _))| value.get() == (index + 1) as u64)
        };
        Some(Self { rows, dense })
    }
}

impl ValueTypes for SortedValueTypes {
    fn value_type(&self, value: ValueId) -> Option<ScalarType> {
        if self.dense {
            return usize::try_from(value.get().checked_sub(1)?)
                .ok()
                .and_then(|index| self.rows.get(index))
                .map(|(_, scalar_type)| *scalar_type);
        }
        let &(first_id, first_type) = self.rows.first()?;
        if value <= first_id {
            return (value == first_id).then_some(first_type);
        }
        let last_index = self.rows.len() - 1;
        let (last_id, last_type) = self.rows[last_index];
        if value >= last_id {
            return (value == last_id).then_some(last_type);
        }
        if last_index <= 1 {
            return None;
        }
        if let Some(offset) = value
            .get()
            .checked_sub(first_id.get())
            .and_then(|slot| usize::try_from(slot).ok())
            && let Some(&(candidate_id, candidate_type)) = self.rows.get(offset)
            && candidate_id == value
        {
            return Some(candidate_type);
        }
        self.rows[1..last_index]
            .binary_search_by_key(&value, |(row, _)| *row)
            .ok()
            .map(|position| self.rows[1 + position].1)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ScalarLeafInputs {
    IntegerLiteral(IntegerValue),
    FloatLiteral(semantic_vocabulary::IeeeFloatValue),
    BooleanLiteral(bool),
    Unary(ValueId),
    Binary(ValueId, ValueId),
}

fn scalar_leaf_inputs(operation: &OperationKind) -> Option<ScalarLeafInputs> {
    match operation {
        OperationKind::IntegerConstant { value } => Some(ScalarLeafInputs::IntegerLiteral(*value)),
        OperationKind::BooleanConstant { value } => Some(ScalarLeafInputs::BooleanLiteral(*value)),
        OperationKind::IeeeFloatConstant { value } => Some(ScalarLeafInputs::FloatLiteral(*value)),
        OperationKind::BooleanNot { operand }
        | OperationKind::IntegerBitwiseNot { operand }
        | OperationKind::IntegerWiden { operand } => Some(ScalarLeafInputs::Unary(*operand)),
        OperationKind::BooleanEqual { left, right }
        | OperationKind::IntegerEqual { left, right }
        | terminal_psi::integer_less_or_equal_pair_pattern!(left, right, ..)
        | OperationKind::IntegerBitwiseAnd { left, right }
        | OperationKind::IntegerBitwiseOr { left, right }
        | OperationKind::IntegerBitwiseXor { left, right }
        | OperationKind::WrappingIntegerShiftLeft {
            value: left,
            count: right,
        }
        | OperationKind::WrappingIntegerShiftRight {
            value: left,
            count: right,
        }
        | OperationKind::WrappingIntegerAdd { left, right }
        | OperationKind::SaturatingIntegerAdd { left, right }
        | OperationKind::WrappingIntegerSubtract { left, right }
        | OperationKind::SaturatingIntegerSubtract { left, right }
        | OperationKind::WrappingIntegerMultiply { left, right }
        | OperationKind::SaturatingIntegerMultiply { left, right } => {
            Some(ScalarLeafInputs::Binary(*left, *right))
        }
        _ => None,
    }
}

pub(crate) fn value_term(
    value: ValueId,
    value_types: &(impl ValueTypes + ?Sized),
) -> Result<ScalarTerm, OperationSemanticError> {
    value_types
        .value_type(value)
        .map(|scalar_type| ScalarTerm::value(value, scalar_type))
        .ok_or(OperationSemanticError::UnknownValue(value))
}

pub(crate) fn integer_type(term: &ScalarTerm) -> Option<semantic_vocabulary::IntegerType> {
    match term.scalar_type() {
        ScalarType::Integer(integer_type) => Some(integer_type),
        ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
    }
}

fn validate_result_shape(
    tag: OperationSemanticTag,
    shape: ScalarLeafResultShape,
    actual: ScalarType,
) -> Result<(), OperationSemanticError> {
    let valid = match shape {
        ScalarLeafResultShape::DeclaredInteger => matches!(actual, ScalarType::Integer(_)),
        ScalarLeafResultShape::DeclaredFloat => matches!(actual, ScalarType::IeeeFloat(_)),
        ScalarLeafResultShape::Boolean => matches!(actual, ScalarType::BooleanBits(_)),
    };
    valid
        .then_some(())
        .ok_or(OperationSemanticError::ResultShapeMismatch(tag))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ValidatedLeafOperands {
    IntegerLiteral(IntegerValue),
    FloatLiteral(semantic_vocabulary::IeeeFloatValue),
    BooleanLiteral(bool),
    Unary(ValueId, ScalarType),
    Binary((ValueId, ScalarType), (ValueId, ScalarType)),
}

fn validate_operand_shape(
    tag: OperationSemanticTag,
    schema: GoalFreeScalarLeafSchema,
    inputs: ScalarLeafInputs,
    result_type: ScalarType,
    value_types: &(impl ValueTypes + ?Sized),
) -> Result<ValidatedLeafOperands, OperationSemanticError> {
    let type_of = |value: ValueId| {
        value_types
            .value_type(value)
            .ok_or(OperationSemanticError::UnknownValue(value))
    };
    let mismatch = || OperationSemanticError::OperandShapeMismatch(tag);
    match (schema.operands, inputs) {
        (ScalarLeafOperandShape::IntegerLiteral, ScalarLeafInputs::IntegerLiteral(value)) => {
            Ok(ValidatedLeafOperands::IntegerLiteral(value))
        }
        (ScalarLeafOperandShape::BooleanLiteral, ScalarLeafInputs::BooleanLiteral(value)) => {
            Ok(ValidatedLeafOperands::BooleanLiteral(value))
        }
        (ScalarLeafOperandShape::FloatLiteral, ScalarLeafInputs::FloatLiteral(value)) => {
            (result_type == ScalarType::IeeeFloat(value.format()))
                .then_some(ValidatedLeafOperands::FloatLiteral(value))
                .ok_or_else(mismatch)
        }
        (ScalarLeafOperandShape::UnaryBoolean, ScalarLeafInputs::Unary(operand)) => {
            let operand_type = type_of(operand)?;
            matches!(operand_type, ScalarType::BooleanBits(_))
                .then_some(ValidatedLeafOperands::Unary(operand, operand_type))
                .ok_or_else(mismatch)
        }
        (ScalarLeafOperandShape::BinaryBoolean, ScalarLeafInputs::Binary(left, right)) => {
            let left_type = type_of(left)?;
            if !matches!(left_type, ScalarType::BooleanBits(_)) {
                return Err(mismatch());
            }
            let right_type = type_of(right)?;
            (right_type == left_type)
                .then_some(ValidatedLeafOperands::Binary(
                    (left, left_type),
                    (right, right_type),
                ))
                .ok_or_else(mismatch)
        }
        (ScalarLeafOperandShape::UnaryInteger, ScalarLeafInputs::Unary(operand)) => {
            if !matches!(result_type, ScalarType::Integer(_)) {
                return Err(mismatch());
            }
            let operand_type = type_of(operand)?;
            (operand_type == result_type)
                .then_some(ValidatedLeafOperands::Unary(operand, operand_type))
                .ok_or_else(mismatch)
        }
        (ScalarLeafOperandShape::BinaryInteger, ScalarLeafInputs::Binary(left, right)) => {
            let left_type = type_of(left)?;
            let right_type = type_of(right)?;
            let valid = if matches!(result_type, ScalarType::BooleanBits(_)) {
                // Integer comparisons admit mixed fixed widths, but address-typed integers
                // may only be compared against an identical address type.
                matches!((left_type, right_type),
                    (ScalarType::Integer(left), ScalarType::Integer(right))
                        if left == right || (!left.is_address() && !right.is_address()))
            } else {
                matches!(left_type, ScalarType::Integer(_))
                    && left_type == right_type
                    && result_type == left_type
            };
            valid
                .then_some(ValidatedLeafOperands::Binary(
                    (left, left_type),
                    (right, right_type),
                ))
                .ok_or_else(mismatch)
        }
        (ScalarLeafOperandShape::WideningInteger, ScalarLeafInputs::Unary(operand)) => {
            let operand_type = type_of(operand)?;
            let (ScalarType::Integer(source), ScalarType::Integer(target)) =
                (operand_type, result_type)
            else {
                return Err(mismatch());
            };
            source
                .can_widen_to(target)
                .then_some(ValidatedLeafOperands::Unary(operand, operand_type))
                .ok_or_else(mismatch)
        }
        (ScalarLeafOperandShape::IntegerShift, ScalarLeafInputs::Binary(value, count)) => {
            let value_type = type_of(value)?;
            if value_type != result_type || !matches!(result_type, ScalarType::Integer(_)) {
                return Err(mismatch());
            }
            let count_type = type_of(count)?;
            matches!(count_type, ScalarType::Integer(_))
                .then_some(ValidatedLeafOperands::Binary(
                    (value, value_type),
                    (count, count_type),
                ))
                .ok_or_else(mismatch)
        }
        _ => Err(mismatch()),
    }
}

fn denotation_term(
    tag: OperationSemanticTag,
    schema: GoalFreeScalarLeafSchema,
    inputs: ValidatedLeafOperands,
    result_type: ScalarType,
) -> Result<ScalarTerm, OperationSemanticError> {
    let invalid = || OperationSemanticError::DenotationShapeMismatch(tag);
    let built = match (schema.denotation, inputs) {
        (ScalarLeafDenotation::IntegerConstant, ValidatedLeafOperands::IntegerLiteral(value)) => {
            let Some(integer_type) = result_type.as_integer() else {
                return Err(invalid());
            };
            ScalarTerm::integer(integer_type, value)
        }
        (ScalarLeafDenotation::BooleanConstant, ValidatedLeafOperands::BooleanLiteral(value)) => {
            return Ok(ScalarTerm::boolean(value));
        }
        (ScalarLeafDenotation::FloatConstant, ValidatedLeafOperands::FloatLiteral(value)) => {
            return Ok(ScalarTerm::IeeeFloatLiteral(value));
        }
        (ScalarLeafDenotation::BooleanNot, ValidatedLeafOperands::Unary(operand, operand_type)) => {
            ScalarTerm::boolean_not(ScalarTerm::value(operand, operand_type))
        }
        (
            ScalarLeafDenotation::BooleanEqual,
            ValidatedLeafOperands::Binary((left, left_type), (right, right_type)),
        ) => ScalarTerm::boolean_equal(
            ScalarTerm::value(left, left_type),
            ScalarTerm::value(right, right_type),
        ),
        (
            ScalarLeafDenotation::IntegerEqual,
            ValidatedLeafOperands::Binary((left, left_type), (right, right_type)),
        ) => {
            let left = ScalarTerm::value(left, left_type);
            let integer_type = integer_type(&left).ok_or_else(invalid)?;
            ScalarTerm::integer_equal(integer_type, left, ScalarTerm::value(right, right_type))
        }
        (
            ScalarLeafDenotation::IntegerLessThan,
            ValidatedLeafOperands::Binary((left, left_type), (right, right_type)),
        ) => {
            let left = ScalarTerm::value(left, left_type);
            let integer_type = integer_type(&left).ok_or_else(invalid)?;
            ScalarTerm::integer_less_than(integer_type, left, ScalarTerm::value(right, right_type))
        }
        (
            ScalarLeafDenotation::IntegerLessOrEqual,
            ValidatedLeafOperands::Binary((left, left_type), (right, right_type)),
        ) => {
            let left = ScalarTerm::value(left, left_type);
            let integer_type = integer_type(&left).ok_or_else(invalid)?;
            ScalarTerm::integer_less_or_equal(
                integer_type,
                left,
                ScalarTerm::value(right, right_type),
            )
        }
        (
            ScalarLeafDenotation::IntegerBitwiseNot,
            ValidatedLeafOperands::Unary(operand, operand_type),
        ) => {
            let Some(integer_type) = result_type.as_integer() else {
                return Err(invalid());
            };
            ScalarTerm::integer_bitwise_not(integer_type, ScalarTerm::value(operand, operand_type))
        }
        (
            ScalarLeafDenotation::IntegerWiden,
            ValidatedLeafOperands::Unary(operand, operand_type),
        ) => {
            let operand = ScalarTerm::value(operand, operand_type);
            let source_type = integer_type(&operand).ok_or_else(invalid)?;
            let Some(target_type) = result_type.as_integer() else {
                return Err(invalid());
            };
            ScalarTerm::integer_widen(source_type, target_type, operand)
        }
        (
            ScalarLeafDenotation::IntegerBitwiseAnd,
            ValidatedLeafOperands::Binary((left, left_type), (right, right_type)),
        ) => {
            let Some(integer_type) = result_type.as_integer() else {
                return Err(invalid());
            };
            ScalarTerm::integer_bitwise_and(
                integer_type,
                ScalarTerm::value(left, left_type),
                ScalarTerm::value(right, right_type),
            )
        }
        (
            ScalarLeafDenotation::IntegerBitwiseOr,
            ValidatedLeafOperands::Binary((left, left_type), (right, right_type)),
        ) => {
            let Some(integer_type) = result_type.as_integer() else {
                return Err(invalid());
            };
            ScalarTerm::integer_bitwise_or(
                integer_type,
                ScalarTerm::value(left, left_type),
                ScalarTerm::value(right, right_type),
            )
        }
        (
            ScalarLeafDenotation::IntegerBitwiseXor,
            ValidatedLeafOperands::Binary((left, left_type), (right, right_type)),
        ) => {
            let Some(integer_type) = result_type.as_integer() else {
                return Err(invalid());
            };
            ScalarTerm::integer_bitwise_xor(
                integer_type,
                ScalarTerm::value(left, left_type),
                ScalarTerm::value(right, right_type),
            )
        }
        (
            ScalarLeafDenotation::WrappingIntegerShiftLeft,
            ValidatedLeafOperands::Binary((value, value_type), (count, count_type)),
        ) => {
            let Some(result_int_type) = result_type.as_integer() else {
                return Err(invalid());
            };
            let count = ScalarTerm::value(count, count_type);
            let count_int_type = integer_type(&count).ok_or_else(invalid)?;
            ScalarTerm::wrapping_integer_shift_left(
                result_int_type,
                count_int_type,
                ScalarTerm::value(value, value_type),
                count,
            )
        }
        (
            ScalarLeafDenotation::WrappingIntegerShiftRight,
            ValidatedLeafOperands::Binary((value, value_type), (count, count_type)),
        ) => {
            let Some(result_int_type) = result_type.as_integer() else {
                return Err(invalid());
            };
            let count = ScalarTerm::value(count, count_type);
            let count_int_type = integer_type(&count).ok_or_else(invalid)?;
            ScalarTerm::wrapping_integer_shift_right(
                result_int_type,
                count_int_type,
                ScalarTerm::value(value, value_type),
                count,
            )
        }
        (denotation, ValidatedLeafOperands::Binary((left, left_type), (right, right_type))) => {
            let Some(integer_type) = result_type.as_integer() else {
                return Err(invalid());
            };
            let left = ScalarTerm::value(left, left_type);
            let right = ScalarTerm::value(right, right_type);
            match denotation {
                ScalarLeafDenotation::WrappingIntegerAdd => {
                    ScalarTerm::wrapping_integer_add(integer_type, left, right)
                }
                ScalarLeafDenotation::SaturatingIntegerAdd => {
                    ScalarTerm::saturating_integer_add(integer_type, left, right)
                }
                ScalarLeafDenotation::WrappingIntegerSubtract => {
                    ScalarTerm::wrapping_integer_subtract(integer_type, left, right)
                }
                ScalarLeafDenotation::SaturatingIntegerSubtract => {
                    ScalarTerm::saturating_integer_subtract(integer_type, left, right)
                }
                ScalarLeafDenotation::WrappingIntegerMultiply => {
                    ScalarTerm::wrapping_integer_multiply(integer_type, left, right)
                }
                ScalarLeafDenotation::SaturatingIntegerMultiply => {
                    ScalarTerm::saturating_integer_multiply(integer_type, left, right)
                }
                _ => return Err(invalid()),
            }
        }
        _ => return Err(invalid()),
    };
    built.map_err(OperationSemanticError::InvalidProposition)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoalFreeScalarLeafSemantics {
    result_equation: Proposition,
    fact_shape: ScalarLeafFactShape,
}

impl GoalFreeScalarLeafSemantics {
    pub fn result_equation(&self) -> &Proposition {
        &self.result_equation
    }
}

/// Check the declared operand and result types of a goal-free scalar leaf
/// without constructing its denotation. Other operations have their own rules.
pub fn validate_goal_free_scalar_leaf_types(
    operation: &Operation,
    value_types: &(impl ValueTypes + ?Sized),
) -> Result<(), OperationSemanticError> {
    checked_goal_free_scalar_leaf(operation, value_types).map(|_| ())
}

struct CheckedGoalFreeScalarLeaf<'operation> {
    tag: OperationSemanticTag,
    schema: GoalFreeScalarLeafSchema,
    operands: ValidatedLeafOperands,
    result: &'operation terminal_psi::ValueDeclaration,
}

fn checked_goal_free_scalar_leaf<'operation>(
    operation: &'operation Operation,
    value_types: &(impl ValueTypes + ?Sized),
) -> Result<Option<CheckedGoalFreeScalarLeaf<'operation>>, OperationSemanticError> {
    let row = operation_semantic_row(&operation.kind)?;
    let Some(schema) = row.goal_free_scalar_leaf else {
        return Ok(None);
    };
    let inputs = scalar_leaf_inputs(&operation.kind)
        .ok_or(OperationSemanticError::OperandShapeMismatch(row.tag))?;
    let result = operation
        .result
        .scalar_ref()
        .ok_or(OperationSemanticError::MissingScalarResult(row.tag))?;
    validate_result_shape(row.tag, schema.result, result.scalar_type)?;
    let operands =
        validate_operand_shape(row.tag, schema, inputs, result.scalar_type, value_types)?;
    Ok(Some(CheckedGoalFreeScalarLeaf {
        tag: row.tag,
        schema,
        operands,
        result,
    }))
}

pub fn goal_free_scalar_leaf_semantics(
    operation: &Operation,
    value_types: &(impl ValueTypes + ?Sized),
) -> Result<Option<GoalFreeScalarLeafSemantics>, OperationSemanticError> {
    let Some(CheckedGoalFreeScalarLeaf {
        tag,
        schema,
        operands,
        result,
    }) = checked_goal_free_scalar_leaf(operation, value_types)?
    else {
        return Ok(None);
    };
    let denotation = denotation_term(tag, schema, operands, result.scalar_type)?;
    Ok(Some(GoalFreeScalarLeafSemantics {
        result_equation: Proposition::Equal(
            ScalarTerm::value(result.id, result.scalar_type),
            denotation,
        ),
        fact_shape: schema.fact(),
    }))
}

pub(crate) fn goal_free_scalar_leaf_denotation(
    operation: &Operation,
    value_types: &(impl ValueTypes + ?Sized),
) -> Result<Option<ScalarTerm>, OperationSemanticError> {
    let Some(CheckedGoalFreeScalarLeaf {
        tag,
        schema,
        operands,
        result,
    }) = checked_goal_free_scalar_leaf(operation, value_types)?
    else {
        return Ok(None);
    };
    denotation_term(tag, schema, operands, result.scalar_type).map(Some)
}
