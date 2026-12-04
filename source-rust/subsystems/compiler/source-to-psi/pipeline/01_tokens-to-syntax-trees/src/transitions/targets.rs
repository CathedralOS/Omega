use crate::expressions::context::ExpressionContext;
use crate::expressions::operators::has_unary_expression_prefix;
use crate::expressions::parse::parse_expression_handle;
use crate::expressions::postfix::parse_postfix_expression_handle;
use crate::patterns::bindings::{DestructureBindings, rewrite_row_bindings};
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
    bindings: &[DestructureBindings],
) -> ParseResult<'tokens, 'source, TransitionTargetHandle> {
    // An acknowledgement changes the call envelope, not
    // whether a static path is a terminal machine target.
    // Keep the original parse mode for prefixes and classify
    // only the complete call afterwards.
    let acknowledged = input.at_contextual("suspends") || input.at_contextual("blocks");
    let mut acknowledged_path = input;
    if acknowledged_path.at_contextual("suspends") {
        let after = acknowledged_path.take_contextual("suspends")?;
        (_, acknowledged_path) = crate::contracts::effects::operational_modality(after)?;
    }
    if acknowledged_path.at_contextual("blocks") {
        let after = acknowledged_path.take_contextual("blocks")?;
        (_, acknowledged_path) = crate::contracts::effects::operational_modality(after)?;
    }
    let acknowledged_target = acknowledged
        && (acknowledged_path.at_name_like()
            || acknowledged_path.at_punctuation(tokens::PunctuationKind::Pipe));
    let target_shaped = !has_unary_expression_prefix(input)?
        && !input.at_keyword(KeywordKind::True)
        && !input.at_keyword(KeywordKind::False)
        && !input.at_keyword(KeywordKind::SelfValue)
        && input.at_name_like();
    let (expression, rest) = if target_shaped {
        parse_postfix_expression_handle(syntax_trees, input, ExpressionContext::Default)?
    } else {
        parse_expression_handle(syntax_trees, input)?
    };

    let expression = rewrite_row_bindings(syntax_trees, expression, bindings);

    Ok((
        classify_transition_target_handle(
            syntax_trees,
            expression,
            target_shaped || acknowledged_target,
        ),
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
                && call.target_is_static
                && call.machine_arguments.is_empty()
                && let Some(receiver) = syntax_trees.expression_identifier_path(call.receiver)
                && receiver.is_empty() =>
        {
            TransitionTargetNode::Named(expression)
        }
        _ => TransitionTargetNode::Value(expression),
    };
    syntax_trees.statements.insert_transition_target(target)
}
