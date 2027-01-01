// Formats `expected ..., found ...` and unexpected-EOF `ParseError` messages
// directly from token views.

use crate::errors::parse_error::ParseError;
use crate::token_input::cursor::{Input, TokenView};
use diagnostics::ParseRefusalKind;
use tokens::{CommentKind, TokenKind};

#[cold]
#[inline(never)]
fn expected_at(input: Input<'_, '_>, token: Option<TokenView>, expected: &[&str]) -> ParseError {
    let prefix = match expected {
        [] => "unexpected token",
        [_] => "expected ",
        _ => "expected one of ",
    };
    let (kind, span, description) = match token {
        Some(token) => (
            ParseRefusalKind::UnexpectedToken,
            input.source_span(token),
            token_description(input, token),
        ),
        None => (
            ParseRefusalKind::UnexpectedEnd,
            input.end_of_source_span(),
            ["EOF", "", ""],
        ),
    };
    let bytes = prefix.len()
        + expected.iter().map(|item| item.len()).sum::<usize>()
        + expected.len().saturating_sub(1) * ", ".len()
        + ", found ".len()
        + description.iter().map(|part| part.len()).sum::<usize>();
    let mut message = String::with_capacity(bytes);
    message.push_str(prefix);
    for (index, item) in expected.iter().enumerate() {
        if index != 0 {
            message.push_str(", ");
        }
        message.push_str(item);
    }
    message.push_str(", found ");
    message.extend(description);
    ParseError::with_kind(kind, message, span)
}

pub(crate) fn unexpected_eof(input: Input<'_, '_>, expected: impl AsRef<str>) -> ParseError {
    expected_at(input, None, &[expected.as_ref()])
}

pub(crate) fn expected(
    input: Input<'_, '_>,
    token: TokenView,
    expected: impl AsRef<str>,
) -> ParseError {
    expected_at(input, Some(token), &[expected.as_ref()])
}

pub(crate) fn expected_one_of_here(input: Input<'_, '_>, expected: &[&str]) -> ParseError {
    expected_at(input, input.first_token(), expected)
}

#[cold]
#[inline(never)]
fn token_description<'tokens>(input: Input<'tokens, '_>, token: TokenView) -> [&'tokens str; 3] {
    match token.kind {
        TokenKind::Identifier => ["identifier `", input.spelling(token), "`"],
        TokenKind::NumericLiteral(_) => ["numeric literal `", input.spelling(token), "`"],
        TokenKind::StringLiteral => ["string literal", "", ""],
        TokenKind::Keyword(keyword) => ["keyword `", keyword.lexeme(), "`"],
        TokenKind::Punctuation(punctuation) => ["punctuation `", punctuation.lexeme(), "`"],
        TokenKind::Whitespace => ["whitespace", "", ""],
        TokenKind::Comment(CommentKind::Line) => ["line comment", "", ""],
        TokenKind::Comment(CommentKind::Block) => ["block comment", "", ""],
    }
}
