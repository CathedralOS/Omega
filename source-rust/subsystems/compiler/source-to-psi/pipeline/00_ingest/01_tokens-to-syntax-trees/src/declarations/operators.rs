use crate::token_input::cursor::{Input, ParseResult};
use syntax_trees::operator_spelling::OperatorSpelling;
use tokens::PunctuationKind;

pub(crate) fn parse_operator_spelling<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, OperatorSpelling> {
    let mut inline_bytes = [0u8; 16];
    let mut inline_len = 0usize;
    let mut overflow = String::new();
    let mut previous_end: Option<usize> = None;
    let mut rest = input;
    while rest.first_token().is_some_and(|token| {
        let current = if overflow.is_empty() {
            // SAFETY: only `&str` slices from `input.spelling` are copied into `inline_bytes`.
            std::str::from_utf8(&inline_bytes[..inline_len]).unwrap_or("")
        } else {
            overflow.as_str()
        };
        token.punctuation().is_some()
            && previous_end.is_none_or(|end| token.span.start == end)
            && token.punctuation() != Some(PunctuationKind::Semicolon)
            && !(token.punctuation() == Some(PunctuationKind::LeftParen) && !current.is_empty())
            && !(token.punctuation() == Some(PunctuationKind::Pipe)
                && !current.is_empty()
                && !matches!(current, "+" | "-" | "*" | "/" | "%" | "<<" | ">>"))
    }) {
        let (token, next) = rest.expect_token()?;
        let piece = input.spelling(token);
        if overflow.is_empty() && inline_len + piece.len() <= inline_bytes.len() {
            inline_bytes[inline_len..inline_len + piece.len()].copy_from_slice(piece.as_bytes());
            inline_len += piece.len();
        } else {
            if overflow.is_empty() {
                overflow.push_str(std::str::from_utf8(&inline_bytes[..inline_len]).unwrap_or(""));
            }
            overflow.push_str(piece);
        }
        previous_end = Some(token.span.end);
        rest = next;
    }

    let symbol = if overflow.is_empty() {
        std::str::from_utf8(&inline_bytes[..inline_len]).unwrap_or("")
    } else {
        overflow.as_str()
    };
    if let Some(spelling) = OperatorSpelling::from_symbol(symbol) {
        return Ok((spelling, rest));
    }

    // A bindable arithmetic or shift token followed by a policy suffix lexes as
    // one suffixed operator (or `>>` plus suffix); name the rule instead of
    // listing spellings.
    let policy_form = symbol.len() > 1
        && symbol.ends_with(['%', '|', '!'])
        && OperatorSpelling::from_symbol(&symbol[..symbol.len() - 1])
            .is_some_and(|base| matches!(base.symbol(), "+" | "-" | "*" | "/" | "%" | "<<" | ">>"));
    if policy_form {
        return Err(input.error_here(
                "a suffixed policy operator such as `+%`, `+|` or `+!` is a compiler-owned integer primitive; a declaration cannot bind one",
            ));
    }
    Err(input.error_here(format!(
        "unknown operator spelling `{symbol}`; expected one of {}",
        OperatorSpelling::ALL
            .iter()
            .map(|spelling| spelling.symbol())
            .collect::<Vec<_>>()
            .join(" ")
    )))
}
