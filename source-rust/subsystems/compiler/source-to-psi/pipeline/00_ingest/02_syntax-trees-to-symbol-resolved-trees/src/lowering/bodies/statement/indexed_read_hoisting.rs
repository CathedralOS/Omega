/* Hoisting runtime-indexed operand reads into synthetic locals. */

use crate::lowering::expression::expression_table;
use crate::lowering::lowerer::Lowerer;
use crate::lowering::statement::hoist_temps::hoist_into_temp;
use crate::lowering::statement::match_subject_hoisting::{
    borrow_membership_subject, is_reference_struct_parameter_member,
};
use crate::lowering::statement::place_operand_capture::capture_address_operands;
use crate::source_resolved::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableCallExpression,
};
use crate::source_resolved::statement::Statement;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum OperandHoisting {
    Value,
    Guard,
    /* Checked computations retain calls at their evaluation points. */
    Computation,
}

/*
    Hoists every runtime-indexed read in OPERAND position out of `value`.

    `value` is the ROOT of an assignment value, local initializer, or return.
    A root-level `Indexed` is left in place (the existing whole-value copy path
    handles it). For every OTHER node, each child that is an `Indexed`
    (transitively) is hoisted into a fresh `let __hoist_N = <indexed>;` appended
    to `hoisted`, and the child is replaced by a name referencing that temp.
    Returns the root handle to use in the rewritten statement.
*/
pub(crate) fn hoist_operand_indexed_reads(
    lowerer: &mut Lowerer,
    value: ExpressionHandle,
    hoisted: &mut Vec<Statement>,
    mode: OperandHoisting,
) -> ExpressionHandle {
    rewrite_children(lowerer, value, hoisted, mode);
    value
}

/*
    Rewrites the CHILDREN of `expression` in place, hoisting any child that is an
    operand-position indexed read. Recurses so deeply nested cases work.
*/
fn rewrite_children(
    lowerer: &mut Lowerer,
    expression: ExpressionHandle,
    hoisted: &mut Vec<Statement>,
    mode: OperandHoisting,
) {
    match expression_table(lowerer).expression(expression) {
        ExpressionNode::Binary(binary) => {
            let orig_left = binary.left;
            let orig_right = binary.right;
            let short_circuit = matches!(binary.operator, BinaryOperator::And | BinaryOperator::Or);
            let left = hoist_child(lowerer, orig_left, hoisted, mode);
            let right = if short_circuit {
                orig_right
            } else {
                hoist_child(lowerer, orig_right, hoisted, mode)
            };
            if left != orig_left || right != orig_right {
                let ExpressionNode::Binary(binary) =
                    expression_table(lowerer).expression_mut(expression)
                else {
                    unreachable!()
                };
                binary.left = left;
                binary.right = right;
            }
        }
        ExpressionNode::Unary(unary) => {
            let orig_operand = unary.operand;
            let operand = hoist_child(lowerer, orig_operand, hoisted, mode);
            if operand != orig_operand {
                let ExpressionNode::Unary(unary) =
                    expression_table(lowerer).expression_mut(expression)
                else {
                    unreachable!()
                };
                unary.operand = operand;
            }
        }
        ExpressionNode::Cast(cast) => {
            let orig_value = cast.value;
            let is_recast = cast.form.is_recast();
            let value = if is_recast
                && matches!(
                    expression_table(lowerer).expression(orig_value),
                    ExpressionNode::Indexed(_)
                ) {
                orig_value
            } else if mode == OperandHoisting::Value
                && !is_recast
                && is_hoistable_value_cast_call(lowerer, orig_value)
            {
                hoist_into_temp(lowerer, orig_value, hoisted)
            } else {
                hoist_child(lowerer, orig_value, hoisted, mode)
            };
            if value != orig_value {
                let ExpressionNode::Cast(cast) =
                    expression_table(lowerer).expression_mut(expression)
                else {
                    unreachable!()
                };
                cast.value = value;
            }
        }
        ExpressionNode::Membership(membership) => {
            let orig_value = membership.value;
            let value = if is_runtime_indexed_read(lowerer, orig_value) {
                let observed = borrow_membership_subject(lowerer, orig_value);
                hoist_into_temp(lowerer, observed, hoisted)
            } else {
                hoist_child(lowerer, orig_value, hoisted, mode)
            };
            if value != orig_value {
                let ExpressionNode::Membership(membership) =
                    expression_table(lowerer).expression_mut(expression)
                else {
                    unreachable!()
                };
                membership.value = value;
            }
        }
        ExpressionNode::Borrow(_) => {}
        ExpressionNode::Range(range) => {
            let orig_start = range.start;
            let orig_end = range.end;
            let start = if orig_start.is_valid() {
                hoist_child(lowerer, orig_start, hoisted, mode)
            } else {
                orig_start
            };
            let end = if orig_end.is_valid() {
                hoist_child(lowerer, orig_end, hoisted, mode)
            } else {
                orig_end
            };
            if start != orig_start || end != orig_end {
                let ExpressionNode::Range(range) =
                    expression_table(lowerer).expression_mut(expression)
                else {
                    unreachable!()
                };
                range.start = start;
                range.end = end;
            }
        }
        ExpressionNode::Indexed(_) => {
            capture_address_operands(lowerer, expression, hoisted);
        }
        _ => {}
    }
}

/*
    Whether a direct call beneath a non-recast value cast can use the let-bound
    value-call result path. Proof-only integer embedding stays in its proof
    expression because it has no runtime result slot.
*/
fn is_hoistable_value_cast_call(lowerer: &Lowerer, expression: ExpressionHandle) -> bool {
    let expressions = &lowerer.symbol_resolved_trees.tables.bodies.expressions;
    let Some(call) = expressions.call_node(expression) else {
        return false;
    };
    !call.receiver.is_valid() && !is_integer_embedding_call(lowerer, call)
}

/*
    A compiler proof term has no runtime call-result slot to materialize.
    Keep its source expression intact for proof typing and ordered coercion
    checks. Calls are initially unresolved at this normalization site, so the
    reserved syntax is preserved without assigning it semantic authority. The
    later proof-only gate requires the exact builtin symbol and rejects both
    executable uses and any authored same-spelled replacement.
*/
pub(crate) fn is_integer_embedding_call(lowerer: &Lowerer, call: &TableCallExpression) -> bool {
    !call.receiver.is_valid()
        && call.target.as_str() == symbols::BuiltinFunction::IntegerEmbed.name()
        && (!call.target_symbol.is_valid()
            || lowerer
                .symbol_resolved_trees
                .symbols
                .builtin_function_for_symbol(call.target_symbol)
                == Some(symbols::BuiltinFunction::IntegerEmbed))
}

/*
    Hoists `child` if it is an `Indexed` node, otherwise recurses into it.

    Returns the handle to use in the parent: a `Name` referencing the new temp
    when hoisted, or the original handle (with its children rewritten) otherwise.
*/
pub(crate) fn hoist_child(
    lowerer: &mut Lowerer,
    child: ExpressionHandle,
    hoisted: &mut Vec<Statement>,
    mode: OperandHoisting,
) -> ExpressionHandle {
    if is_reference_struct_parameter_member(lowerer, child) {
        return hoist_into_temp(lowerer, child, hoisted);
    }

    if is_runtime_indexed_read(lowerer, child) {
        rewrite_children(lowerer, child, hoisted, mode);
        return hoist_into_temp(lowerer, child, hoisted);
    }

    if mode != OperandHoisting::Guard && is_member_of_runtime_indexed_read(lowerer, child) {
        rewrite_children(lowerer, child, hoisted, mode);
        return hoist_into_temp(lowerer, child, hoisted);
    }

    rewrite_children(lowerer, child, hoisted, mode);
    child
}

/*
    A member of a runtime-indexed machine collection, such as
    `self.cells[k].v`, gets a local whose type comes from the attached
    data. Local arrays keep their indexed place through typing.
*/
fn is_member_of_runtime_indexed_read(lowerer: &Lowerer, expression: ExpressionHandle) -> bool {
    let expressions = &lowerer.symbol_resolved_trees.tables.bodies.expressions;
    let Some(member) = expressions.member_node(expression) else {
        return false;
    };
    let mut receiver = member.receiver;
    while let Some(inner) = expressions.member_node(receiver) {
        receiver = inner.receiver;
    }
    if !is_runtime_indexed_read(lowerer, receiver) {
        return false;
    }
    let Some(indexed) = expressions.indexed_node(receiver) else {
        return false;
    };
    match expressions.expression(indexed.collection) {
        ExpressionNode::Member(collection_member) => matches!(
            expressions.expression(collection_member.receiver),
            ExpressionNode::Name(path)
                if expressions
                    .name_path_members(path.members)
                    .first()
                    .is_some_and(|name| name.is_self_receiver())
        ),
        ExpressionNode::Name(path) => {
            let members = expressions.name_path_members(path.members);
            members.len() == 2 && members[0].is_self_receiver()
        }
        _ => false,
    }
}

pub(crate) fn is_runtime_indexed_read(lowerer: &Lowerer, expression: ExpressionHandle) -> bool {
    let expressions = &lowerer.symbol_resolved_trees.tables.bodies.expressions;
    let Some(indexed) = expressions.indexed_node(expression) else {
        return false;
    };
    !matches!(
        expressions.expression(indexed.index),
        ExpressionNode::Integer(_)
    )
}
