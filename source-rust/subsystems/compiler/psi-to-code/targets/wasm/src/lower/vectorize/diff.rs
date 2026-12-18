//! Recognize single-diamond absolute difference and wrapped absolute value
//! patterns inside a counted loop body before Wasm stack lowering.

use abstract_operations::{
    AbstractBlock, AbstractFunction, AbstractOperation as Operation,
    IntegerArithmeticOperator as Arithmetic, IntegerOverflowPolicy as Overflow,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ValueId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DifferencePattern {
    /// Ordered distance: `if left >= right { left - right } else { right - left }`.
    Ordered {
        left: ValueId,
        right: ValueId,
        scalar_type: IntegerType,
    },
    /// Wrapped absolute value: `if value < 0 { 0 -% value } else { value }`.
    WrappedAbs {
        value: ValueId,
        scalar_type: IntegerType,
    },
}

#[derive(Clone, Copy)]
pub(super) struct DiamondMatch<'a> {
    pub(super) result: ValueId,
    pub(super) pattern: DifferencePattern,
    pub(super) merge: &'a AbstractBlock,
}

#[derive(Clone, Copy)]
struct Comparison {
    left: ValueId,
    right: ValueId,
    /// True when the branch condition holds for `left >= right` (or `left > right`).
    true_when_left_ge: bool,
}

fn boolean_constant(operations: &[Operation], id: ValueId) -> Option<bool> {
    operations.iter().find_map(|op| match op {
        Operation::BooleanConstant { result, value, .. } if *result == id => Some(*value),
        _ => None,
    })
}

fn resolve_comparison(operations: &[Operation], condition: ValueId) -> Option<(usize, Comparison)> {
    let mut target = condition;
    let mut inverted = false;
    let mut consumed_end = operations.len();
    for (index, operation) in operations.iter().enumerate().rev() {
        match operation {
            Operation::BooleanEqual {
                result,
                left,
                right,
                ..
            } if *result == target => {
                if let Some(value) = boolean_constant(operations, *right) {
                    target = *left;
                    if !value {
                        inverted = !inverted;
                    }
                    consumed_end = index;
                } else {
                    let value = boolean_constant(operations, *left)?;
                    target = *right;
                    if !value {
                        inverted = !inverted;
                    }
                    consumed_end = index;
                }
            }
            Operation::BooleanNot {
                result, operand, ..
            } if *result == target => {
                target = *operand;
                inverted = !inverted;
                consumed_end = index;
            }
            Operation::IntegerLessThan {
                result,
                left,
                right,
                ..
            } if *result == target => {
                return Some((
                    index.min(consumed_end),
                    Comparison {
                        left: *left,
                        right: *right,
                        // `left < right` is false when `left >= right`.
                        true_when_left_ge: inverted,
                    },
                ));
            }
            Operation::IntegerLessOrEqual {
                result,
                left,
                right,
                ..
            } if *result == target => {
                return Some((
                    index.min(consumed_end),
                    Comparison {
                        left: *left,
                        right: *right,
                        // `left <= right` is false when `left > right`, which
                        // is equivalent to `left >= right` for `a - b` vs `b - a`.
                        true_when_left_ge: inverted,
                    },
                ));
            }
            _ => {}
        }
    }
    None
}

fn match_subtract_arm(
    block: &AbstractBlock,
    expected_target: semantic_vocabulary::BlockId,
    expected_param: ValueId,
    zero_values: &[ValueId],
) -> Option<(ValueId, ValueId, IntegerType, Overflow)> {
    let [
        prefix @ ..,
        Operation::IntegerArithmetic {
            result,
            scalar_type,
            arithmetic,
            left,
            right,
            ..
        },
        Operation::Jump {
            target,
            bindings,
            structural_bindings,
            cleanup_actions,
            ..
        },
    ] = block.operations.as_slice()
    else {
        return None;
    };
    if *target != expected_target
        || arithmetic.operator() != Arithmetic::Subtract
        || !matches!(arithmetic.policy(), Overflow::Exact | Overflow::Wrapping)
        || !structural_bindings.is_empty()
        || !cleanup_actions.is_empty()
    {
        return None;
    }
    let [binding] = bindings.as_slice() else {
        return None;
    };
    if binding.parameter != expected_param || binding.argument != *result {
        return None;
    }
    let mut local_zero = None;
    for op in prefix {
        if let Operation::IntegerConstant {
            result: const_id,
            observed: None,
            value: IntegerValue::Signed(0) | IntegerValue::Unsigned(0),
            ..
        } = op
        {
            local_zero = Some(*const_id);
        } else {
            return None;
        }
    }
    let left_resolved = if local_zero == Some(*left) {
        zero_values.first().copied().unwrap_or(*left)
    } else {
        *left
    };
    Some((left_resolved, *right, *scalar_type, arithmetic.policy()))
}

fn match_identity_arm(
    block: &AbstractBlock,
    expected_target: semantic_vocabulary::BlockId,
    expected_param: ValueId,
) -> Option<ValueId> {
    let [
        Operation::Jump {
            target,
            bindings,
            structural_bindings,
            cleanup_actions,
            ..
        },
    ] = block.operations.as_slice()
    else {
        return None;
    };
    if *target != expected_target || !structural_bindings.is_empty() || !cleanup_actions.is_empty()
    {
        return None;
    }
    let [binding] = bindings.as_slice() else {
        return None;
    };
    (binding.parameter == expected_param).then_some(binding.argument)
}

fn is_zero_constant(operations: &[Operation], id: ValueId) -> bool {
    operations.iter().any(|op| {
        matches!(
            op,
            Operation::IntegerConstant {
                result,
                observed: None,
                value: IntegerValue::Signed(0) | IntegerValue::Unsigned(0),
                ..
            } if *result == id
        )
    })
}

/// Match a loop body ending in a boolean `Conditional` diamond that computes
/// an ordered absolute difference or wrapped signed absolute value.
/// Returns the prefix operations to evaluate before the diamond plus the
/// matched diamond and its merge block.
pub(super) fn match_diamond<'a>(
    function: &'a AbstractFunction,
    body: &'a AbstractBlock,
) -> Option<(&'a [Operation], DiamondMatch<'a>)> {
    let (
        Operation::Conditional {
            condition,
            when_true,
            when_false,
        },
        body_ops,
    ) = body.operations.split_last()?
    else {
        return None;
    };
    if !when_true.bindings.is_empty()
        || !when_true.structural_bindings.is_empty()
        || !when_true.cleanup_actions.is_empty()
        || !when_false.bindings.is_empty()
        || !when_false.structural_bindings.is_empty()
        || !when_false.cleanup_actions.is_empty()
    {
        return None;
    }
    let true_block = function.block(when_true.target)?;
    let false_block = function.block(when_false.target)?;
    let merge_id = match true_block.operations.last()? {
        Operation::Jump { target, .. } => *target,
        _ => return None,
    };
    let merge = function.block(merge_id)?;
    let [merge_param] = merge.parameters.as_slice() else {
        return None;
    };
    if !merge.structural_parameters.is_empty() {
        return None;
    }
    let (cmp_start, cmp) = resolve_comparison(body_ops, *condition)?;
    // Ensure nothing after the comparison uses the comparison result except the Conditional.
    let prefix = &body_ops[..cmp_start];
    let (ge_block, lt_block) = if cmp.true_when_left_ge {
        (true_block, false_block)
    } else {
        (false_block, true_block)
    };

    // Pattern 1: Ordered absolute difference `if a >= b { a - b } else { b - a }`.
    if let (Some((ge_left, ge_right, ge_ty, _)), Some((lt_left, lt_right, lt_ty, _))) = (
        match_subtract_arm(ge_block, merge_id, merge_param.value, &[]),
        match_subtract_arm(lt_block, merge_id, merge_param.value, &[]),
    ) && ge_ty == lt_ty
        && matches!(ge_ty.bits(), Some(8 | 16 | 32))
        && ge_left == cmp.left
        && ge_right == cmp.right
        && lt_left == cmp.right
        && lt_right == cmp.left
    {
        return Some((
            prefix,
            DiamondMatch {
                result: merge_param.value,
                pattern: DifferencePattern::Ordered {
                    left: cmp.left,
                    right: cmp.right,
                    scalar_type: ge_ty,
                },
                merge,
            },
        ));
    }

    // Pattern 2: Wrapped signed abs `if diff < 0 { 0 -% diff } else { diff }`.
    let zero_candidates: Vec<ValueId> = body_ops
        .iter()
        .filter_map(|op| match op {
            Operation::IntegerConstant {
                result,
                observed: None,
                value: IntegerValue::Signed(0),
                ..
            } => Some(*result),
            _ => None,
        })
        .collect();
    if is_zero_constant(body_ops, cmp.right)
        && let Some((sub_left, sub_right, sub_ty, Overflow::Wrapping)) =
            match_subtract_arm(lt_block, merge_id, merge_param.value, &zero_candidates)
        && let Some(ident) = match_identity_arm(ge_block, merge_id, merge_param.value)
        && sub_ty.sign() == IntegerSign::Signed
        && matches!(sub_ty.bits(), Some(8 | 16 | 32))
        && sub_right == cmp.left
        && ident == cmp.left
        && (sub_left == cmp.right || zero_candidates.contains(&sub_left))
    {
        return Some((
            prefix,
            DiamondMatch {
                result: merge_param.value,
                pattern: DifferencePattern::WrappedAbs {
                    value: cmp.left,
                    scalar_type: sub_ty,
                },
                merge,
            },
        ));
    }
    if is_zero_constant(body_ops, cmp.left)
        && let Some((sub_left, sub_right, sub_ty, Overflow::Wrapping)) =
            match_subtract_arm(ge_block, merge_id, merge_param.value, &zero_candidates)
        && let Some(ident) = match_identity_arm(lt_block, merge_id, merge_param.value)
        && sub_ty.sign() == IntegerSign::Signed
        && matches!(sub_ty.bits(), Some(8 | 16 | 32))
        && sub_right == cmp.right
        && ident == cmp.right
        && (sub_left == cmp.left || zero_candidates.contains(&sub_left))
    {
        return Some((
            prefix,
            DiamondMatch {
                result: merge_param.value,
                pattern: DifferencePattern::WrappedAbs {
                    value: cmp.right,
                    scalar_type: sub_ty,
                },
                merge,
            },
        ));
    }

    None
}
