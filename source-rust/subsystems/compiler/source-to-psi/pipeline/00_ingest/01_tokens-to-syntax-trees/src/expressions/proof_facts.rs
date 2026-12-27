// Parses proof-fact expressions, speculatively allowing `&&`/`||` chains that
// contain type expressions before falling back to the plain fact context.

use crate::expressions::context::ExpressionContext;
use crate::expressions::parse::parse_expression_handle_in;
use crate::token_input::cursor::{Input, ParseResult};
use crate::token_input::delimiters::{
    LEFT_BRACE, LEFT_BRACKET, LEFT_PAREN, RIGHT_BRACE, RIGHT_BRACKET, RIGHT_PAREN,
};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{BinaryOperator, ExpressionHandle, ExpressionNode};
use tokens::{CompactTokenKind, KeywordKind, PunctuationKind};

/// Returns `true` if a top-level `&&` or `||` (or a `match` whose body may
/// precede one) appears before the end of the current proof-fact clause.
/// When `false`, the speculative type-expression parse in `parse` can never
/// produce a top-level logical conjunction/disjunction and would always rewind.
#[inline]
fn may_have_top_level_logical_operator(input: Input<'_, '_>) -> bool {
    const AND_AND: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::AndAnd);
    const PIPE_PIPE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::PipePipe);
    const SEMICOLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon);
    const COMMA: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Comma);
    const MATCH: u8 = CompactTokenKind::encode_keyword(KeywordKind::Match);

    let mut group_depth = 0usize;
    for (_, code, _) in input.structural_events(0) {
        group_depth = match code {
            LEFT_PAREN | LEFT_BRACKET => group_depth + 1,
            RIGHT_PAREN | RIGHT_BRACKET => {
                if group_depth == 0 {
                    return false;
                }
                group_depth - 1
            }
            AND_AND | PIPE_PIPE | MATCH if group_depth == 0 => return true,
            LEFT_BRACE | RIGHT_BRACE | SEMICOLON | COMMA if group_depth == 0 => return false,
            _ => group_depth,
        };
    }
    false
}

pub(crate) fn parse<'tokens, 'source>(
    syntax: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    fact_context: ExpressionContext,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    if !may_have_top_level_logical_operator(input) {
        return parse_expression_handle_in(syntax, input, fact_context);
    }
    let checkpoint = syntax.append_checkpoint();
    let expression_context = if fact_context.allows_logical_subject() {
        ExpressionContext::LogicalTypeExpressionNoStructLiteral
    } else {
        ExpressionContext::TypeExpressionNoStructLiteral
    };
    // Only keep the speculative type-expression parse when it produced a
    // non-empty logical conjunction/disjunction; otherwise rewind so we never
    // leak provisional type-expression nodes into the arena.
    if let Ok((expression, rest)) = parse_expression_handle_in(syntax, input, expression_context) {
        let expressions = &syntax.expressions;
        if matches!(
            expressions.expression(expression),
            ExpressionNode::Binary(binary)
                if matches!(binary.operator, BinaryOperator::And | BinaryOperator::Or)
        ) {
            let span = expressions.source_span(expression).span;
            if span.start < span.end {
                return Ok((expression, rest));
            }
        }
    }
    syntax.rewind_appended(checkpoint);
    parse_expression_handle_in(syntax, input, fact_context)
}
