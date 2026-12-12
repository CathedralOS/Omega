/* Capture a shared guard-call subject once without changing terminal invocation position. */

use crate::lowering::expression::expression_table;
use crate::lowering::lowerer::Lowerer;
use crate::lowering::statement::hoist_temps::mint_hoist_temp;
use crate::lowering::statement::indexed_read_hoisting::is_integer_embedding_call;
use crate::source_resolved::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use crate::source_resolved::statement::Statement;
use syntax_trees::{self as syntax, SyntaxTrees};

/*
    In an eligible guard comparison, evaluate a user call once before
    testing its result. For `self.next() == expected`, the other arm
    can reuse the saved result. Typing infers the local from the call.
*/
pub(crate) fn hoist_scalar_value_call_comparison(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    syntax_guard: syntax::statement::TransitionGuardNode,
    guard_expression: ExpressionHandle,
    hoisted: &mut Vec<Statement>,
) {
    let syntax::statement::TransitionGuardNode::When(mut syntax_cmp) = syntax_guard else {
        return;
    };
    let mut resolved_cmp = guard_expression;
    let (left, right) = loop {
        let expressions = &lowerer.symbol_resolved_trees.tables.bodies.expressions;
        let ExpressionNode::Binary(binary) = expressions.expression(resolved_cmp) else {
            return;
        };
        let (operator, left, right) = (binary.operator, binary.left, binary.right);
        if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
            && matches!(expressions.expression(right), ExpressionNode::Boolean(_))
        {
            let syntax::expression::ExpressionNode::Binary(syntax_outer) =
                syntax_trees.expressions.expression(syntax_cmp)
            else {
                return;
            };
            resolved_cmp = left;
            syntax_cmp = syntax_outer.left;
            continue;
        }
        if !matches!(
            operator,
            BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
        ) {
            return;
        }
        break (left, right);
    };
    let expressions = &lowerer.symbol_resolved_trees.tables.bodies.expressions;
    let side_is_user_call = |handle: ExpressionHandle| match expressions.expression(handle) {
        ExpressionNode::Call(call) => !is_integer_embedding_call(lowerer, call),
        _ => false,
    };
    let left_is_call = side_is_user_call(left);
    let right_is_call = side_is_user_call(right);
    if left_is_call == right_is_call {
        return;
    }
    let call_is_left = left_is_call;
    let other_side = if call_is_left { right } else { left };
    if expression_contains(lowerer, other_side, &|node| {
        matches!(node, ExpressionNode::Call(_))
    }) {
        return;
    }
    if !call_is_left
        && !matches!(
            expressions.expression(left),
            ExpressionNode::Boolean(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Integer(_)
        )
    {
        return;
    }
    let call_side = if call_is_left { left } else { right };

    let syntax_call = match syntax_trees.expressions.expression(syntax_cmp) {
        syntax::expression::ExpressionNode::Binary(syntax_binary) => {
            if call_is_left {
                syntax_binary.left
            } else {
                syntax_binary.right
            }
        }
        _ => syntax_cmp,
    };
    let subject_key = syntax_call;

    let name_reference =
        mint_hoist_temp(lowerer, hoisted, None, Some(subject_key), false, |_, _| {
            call_side
        });
    if let ExpressionNode::Binary(binary) = expression_table(lowerer).expression_mut(resolved_cmp) {
        if call_is_left {
            binary.left = name_reference;
        } else {
            binary.right = name_reference;
        }
    }
}

/*
    Whether `expression` evaluates any node `selects`, including nodes inside
    match arms that may run. The walk covers every evaluated child.
*/
pub(super) fn expression_contains(
    lowerer: &Lowerer,
    expression: ExpressionHandle,
    selects: &dyn Fn(&ExpressionNode) -> bool,
) -> bool {
    let expressions = &lowerer.symbol_resolved_trees.tables.bodies.expressions;
    let node = expressions.expression(expression);
    if selects(node) {
        return true;
    }
    let contains = |child| expression_contains(lowerer, child, selects);
    match node {
        ExpressionNode::Block(block) => {
            let statements = &lowerer
                .symbol_resolved_trees
                .tables
                .declarations
                .state_statements;
            statements
                .span_or_empty(block.statements)
                .iter()
                .any(|statement| {
                    let mut found = false;
                    statement.visit_operands(expressions, |operand| {
                        if !found && contains(operand) {
                            found = true;
                        }
                    });
                    found
                })
                || (block.tail.is_valid() && contains(block.tail))
        }
        ExpressionNode::Match(dispatch) => {
            expressions.match_subject_values(*dispatch).any(contains)
                || expressions.match_arms(dispatch.arms).iter().any(|arm| {
                    expressions.match_row_dependencies(arm).any(contains) || contains(arm.value)
                })
        }
        ExpressionNode::SavedSubject(_) => false,
        ExpressionNode::Call(call) => {
            (call.receiver.is_valid() && contains(call.receiver))
                || expressions
                    .expression_handles(call.arguments)
                    .iter()
                    .any(|argument| contains(*argument))
        }
        ExpressionNode::Atomic(atomic) => contains(atomic.value),
        ExpressionNode::ArrayLiteral(values) => expressions
            .expression_handles(*values)
            .iter()
            .any(|value| contains(*value)),
        ExpressionNode::Binary(binary) => contains(binary.left) || contains(binary.right),
        ExpressionNode::Cast(cast) => contains(cast.value),
        ExpressionNode::Indexed(indexed) => contains(indexed.collection) || contains(indexed.index),
        ExpressionNode::Member(member) => contains(member.receiver),
        ExpressionNode::Membership(membership) => contains(membership.value),
        ExpressionNode::Borrow(borrow) => contains(borrow.target),
        ExpressionNode::Range(range) => contains(range.start) || contains(range.end),
        ExpressionNode::StructLiteral(literal) => expressions
            .struct_fields(literal.fields)
            .iter()
            .any(|field| contains(field.value)),
        ExpressionNode::RequirementBinding(binding) => contains(binding.machine),
        ExpressionNode::Unary(unary) => contains(unary.operand),
        ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Name(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => false,
    }
}
