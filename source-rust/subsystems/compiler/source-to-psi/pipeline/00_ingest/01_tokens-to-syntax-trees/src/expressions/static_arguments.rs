// Parses a single constant-integer expression inside a `<...>` static argument list.

use crate::expressions::parse::parse_const_integer_expression_handle;
use crate::token_input::cursor::Input;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionHandle;
use tokens::PunctuationKind;

/// A static argument written as a value: one constant integer expression
/// that ends at the `,` or `>` after it. Between `<` and `>` a `>` always
/// closes the list, so the expression is read once and never re-read with
/// its end moved; a right shift inside an argument is written in
/// parentheses. The caller owns the checkpoint so it can also discard
/// successful parses reduced to a name or a literal.
pub(crate) fn parse_static_argument_expression<'tokens, 'source>(
    scratch: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Option<(ExpressionHandle, Input<'tokens, 'source>)> {
    let (expression, rest) = parse_const_integer_expression_handle(scratch, input).ok()?;
    matches!(
        rest.first_punctuation(),
        Some(PunctuationKind::Comma | PunctuationKind::Greater)
    )
    .then_some((expression, rest))
}
