// Parses and classifies transition-arm targets, distinguishing bare successor-state calls from ordinary value expressions.

use crate::expressions::context::ExpressionContext;
use crate::expressions::operators::{UnaryPrefix, take_unary_prefix};
use crate::expressions::parse::parse_expression_handle;
use crate::patterns::bindings::{BoundField, rewrite_row_bindings};
use crate::token_input::cursor::{Input, ParseResult};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
use syntax_trees::statement::{TransitionTargetHandle, TransitionTargetNode};
use tokens::KeywordKind;

pub(crate) fn parse_transition_block_target_handle<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, TransitionTargetHandle> {
    parse_transition_block_target_with_bindings(syntax_trees, input, &[])
}

pub(crate) fn parse_transition_block_target_with_bindings<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    bindings: &[BoundField],
) -> ParseResult<'tokens, 'source, TransitionTargetHandle> {
    // Use the expression parser's decision about contextual calls such as
    // blocks(args) versus blocks (callee)(args).
    let target_shaped = match take_unary_prefix(input, ExpressionContext::Default)? {
        Some((UnaryPrefix::Acknowledge { .. }, path)) => path.at_name_like(),
        Some(_) => false,
        None => {
            input.at_name_like()
                && !input.at_keyword(KeywordKind::True)
                && !input.at_keyword(KeywordKind::False)
        }
    };
    // A name can start a larger value such as next(input) + 1. Only
    // classify a terminal call once the entire arm has been parsed.
    let (expression, rest) = parse_expression_handle(syntax_trees, input)?;

    let expression = if bindings.is_empty() {
        expression
    } else {
        rewrite_row_bindings(syntax_trees, expression, bindings)
    };

    Ok((
        classify_transition_target_handle(syntax_trees, expression, target_shaped),
        rest,
    ))
}

/// A bare machine name with arguments names the arm's successor. A call
/// qualified by a trait, an implementation parameter or a record is an
/// ordinary call whose value the arm yields: its qualifier selects a
/// requirement, which only the expression route resolves once specialization
/// closes the parameter (generics.md, "Each invocation of a static callable
/// argument becomes a direct selected call after specialization").
fn classify_transition_target_handle(
    syntax_trees: &mut SyntaxTrees,
    expression: ExpressionHandle,
    target_shaped: bool,
) -> TransitionTargetHandle {
    let target = match syntax_trees.expressions.expression(expression) {
        ExpressionNode::Call(call)
            if target_shaped
                && !call.is_runtime_invoke
                && call.target_is_static
                && call.machine_arguments.is_empty()
                && syntax_trees.has_empty_receiver_path(call.receiver) =>
        {
            TransitionTargetNode::Named(expression)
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
        | ExpressionNode::Integer(_)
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
        | ExpressionNode::ZeroValue(_) => TransitionTargetNode::Value(expression),
    };
    syntax_trees.statements.insert_transition_target(target)
}
