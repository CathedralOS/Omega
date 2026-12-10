use crate::errors::parse_error::ParseError;
use crate::token_input::cursor::{Input, TokenView};
use diagnostics::ParseRefusalKind;
use tokens::{CommentKind, TokenKind};

fn expected_at(input: Input<'_, '_>, token: Option<TokenView>, expected: &[&str]) -> ParseError {
    let mut message = String::with_capacity(48);
    match expected {
        [] => message.push_str("unexpected token"),
        [only] => {
            message.push_str("expected ");
            message.push_str(only);
        }
        [first, rest @ ..] => {
            message.push_str("expected one of ");
            message.push_str(first);
            for item in rest {
                message.push_str(", ");
                message.push_str(item);
            }
        }
    }

    match token {
        Some(token) => {
            message.push_str(", found ");
            push_token_description(&mut message, input, token);
            ParseError::with_kind(
                ParseRefusalKind::UnexpectedToken,
                message,
                input.source_span(token),
            )
        }
        None => {
            message.push_str(", found EOF");
            ParseError::with_kind(
                ParseRefusalKind::UnexpectedEnd,
                message,
                input.end_of_source_span(),
            )
        }
    }
}

pub(crate) fn unexpected_eof(input: Input<'_, '_>, expected: impl Into<String>) -> ParseError {
    let expected = expected.into();
    expected_at(input, None, &[expected.as_str()])
}

pub(crate) fn expected(
    input: Input<'_, '_>,
    token: TokenView,
    expected: impl Into<String>,
) -> ParseError {
    let expected = expected.into();
    expected_at(input, Some(token), &[expected.as_str()])
}

pub(crate) fn expected_one_of_here(input: Input<'_, '_>, expected: &[&str]) -> ParseError {
    expected_at(input, input.first_token(), expected)
}

fn push_token_description(out: &mut String, input: Input<'_, '_>, token: TokenView) {
    match token.kind {
        TokenKind::Identifier => {
            out.push_str("identifier `");
            out.push_str(input.spelling(token));
            out.push('`');
        }
        TokenKind::NumericLiteral(_) => {
            out.push_str("numeric literal `");
            out.push_str(input.spelling(token));
            out.push('`');
        }
        TokenKind::StringLiteral => out.push_str("string literal"),
        TokenKind::Keyword(keyword) => {
            out.push_str("keyword `");
            out.push_str(keyword.lexeme());
            out.push('`');
        }
        TokenKind::Punctuation(punctuation) => {
            out.push_str("punctuation `");
            out.push_str(punctuation.lexeme());
            out.push('`');
        }
        TokenKind::Whitespace => out.push_str("whitespace"),
        TokenKind::Comment(CommentKind::Line) => out.push_str("line comment"),
        TokenKind::Comment(CommentKind::Block) => out.push_str("block comment"),
    }
}
