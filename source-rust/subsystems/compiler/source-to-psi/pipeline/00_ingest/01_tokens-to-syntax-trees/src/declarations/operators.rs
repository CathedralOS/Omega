use crate::token_input::cursor::{Input, ParseResult};
use syntax_trees::operator_spelling::OperatorSpelling;
use tokens::PunctuationKind;

pub(crate) fn parse_operator_spelling<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, OperatorSpelling> {
    let mut symbol = String::new();
    let mut previous_end: Option<usize> = None;
    let mut rest = input;
    while rest.tokens.first().is_some_and(|token| {
        token.punctuation().is_some()
            && previous_end.is_none_or(|end| token.span.start == end)
            && token.punctuation() != Some(PunctuationKind::Semicolon)
            && !(token.punctuation() == Some(PunctuationKind::LeftParen) && !symbol.is_empty())
            && !(token.punctuation() == Some(PunctuationKind::Pipe)
                && !symbol.is_empty()
                && !matches!(symbol.as_str(), "+" | "-" | "*" | "/" | "%" | "<<" | ">>"))
    }) {
        let (token, next) = rest.expect_token()?;
        symbol.push_str(input.spelling(token));
        previous_end = Some(token.span.end);
        rest = next;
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
    match OperatorSpelling::from_symbol(&symbol) {
        Some(spelling) => Ok((spelling, rest)),
        None => Err(input.error_here(format!(
            "unknown operator spelling `{symbol}`; expected one of {}",
            OperatorSpelling::ALL
                .iter()
                .map(|spelling| spelling.symbol())
                .collect::<Vec<_>>()
                .join(" ")
        ))),
    }
}
