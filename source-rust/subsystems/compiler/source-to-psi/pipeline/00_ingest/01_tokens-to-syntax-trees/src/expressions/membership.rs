// Parses `value in Domain & Other` membership chains for both runtime
// expressions and proof facts.

use crate::expressions::context::ExpressionContext;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression,
    TableMembershipExpression,
};
use tokens::{CompactTokenKind, PunctuationKind};

fn membership_connector(input: Input<'_, '_>) -> Option<BinaryOperator> {
    const AMPERSAND: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Ampersand);
    const PIPE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Pipe);
    match *input.compact_kinds().first()? {
        AMPERSAND => Some(BinaryOperator::And),
        PIPE => Some(BinaryOperator::Or),
        _ => None,
    }
}

/// Domain membership tests (`value in Domain & Other`) after a finished
/// arithmetic operand.
pub(crate) fn extend_membership<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut expression: ExpressionHandle,
    mut input: Input<'tokens, 'source>,
    context: ExpressionContext,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    while context.allows_membership() && input.at_contextual("in") {
        input = input.take_contextual("in")?;
        (expression, input) =
            parse_membership_chain(syntax_trees, expression, input, MembershipForm::Expression)?;
    }
    Ok((expression, input))
}

#[derive(Clone, Copy)]
pub(crate) enum MembershipForm {
    Expression, // Runtime test: requires `::<>` for domain arguments and records per-test source spans.
    Proof, // Proof fact: also accepts bare `<...>` domain arguments; span is set on the whole fact.
}

/// All tests in one connected chain share a subject. A second `in`
/// starts a new chain with the result of the previous one.
pub(crate) fn parse_membership_chain<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    subject: ExpressionHandle,
    input: Input<'tokens, 'source>,
    form: MembershipForm,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    let (mut expression, mut input) = parse_test(syntax_trees, subject, input, form)?;

    while let Some(operator) = membership_connector(input) {
        let (right, rest) = parse_test(syntax_trees, subject, input.after_raw_prefix(1), form)?;
        input = rest;
        expression =
            syntax_trees
                .expressions
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    negation: false,
                    left: expression,
                    operator,
                    right,
                }));
    }

    Ok((expression, input))
}

fn parse_test<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    value: ExpressionHandle,
    input: Input<'tokens, 'source>,
    form: MembershipForm,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    let (domain, rest) = parse_path_handle_span(input, |member| {
        syntax_trees
            .expressions
            .append_identifier_path_member(member)
    })?;
    let (domain_arguments, rest) = if rest.at_expression_arguments() {
        crate::types::references::parse_domain_argument_handles(
            syntax_trees,
            rest.take_punctuation(PunctuationKind::ColonColon, "::")?,
        )?
    } else if matches!(form, MembershipForm::Proof) {
        // Standalone proof facts also admit type-style arguments.
        crate::types::references::parse_domain_argument_handles(syntax_trees, rest)?
    } else {
        (arena::HandleSpan::empty(), rest)
    };
    let test =
        syntax_trees
            .expressions
            .insert(ExpressionNode::Membership(TableMembershipExpression {
                value,
                domain,
                domain_arguments,
            }));
    // A proof fact records one source span for the entire authored fact.
    if matches!(form, MembershipForm::Expression) {
        syntax_trees
            .expressions
            .set_source_span(test, input.source_span_until(rest));
    }
    Ok((test, rest))
}
