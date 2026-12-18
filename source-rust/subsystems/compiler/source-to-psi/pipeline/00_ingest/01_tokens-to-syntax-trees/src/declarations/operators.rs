// Scans contiguous raw punctuation runs into bindable `OperatorSpelling` values
// and rejects compiler-owned policy-suffixed operators (`+%`, `+|`, `+!`).

use crate::token_input::cursor::{Input, ParseResult};
use syntax_trees::operator_spelling::OperatorSpelling;
use tokens::PunctuationKind;

pub(crate) fn parse_operator_spelling<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, OperatorSpelling> {
    // Trivia has its own compact kind, so a run of raw punctuation is
    // contiguous even when the parser normally skips comments and spaces.
    let mut count = 0;
    while let Some(punctuation) = input.punctuation_at_raw(count) {
        match punctuation {
            PunctuationKind::Semicolon => break,
            PunctuationKind::LeftParen if count != 0 => break,
            PunctuationKind::Pipe
                if count != 0 && !is_policy_base(input.raw_prefix_text(count)) =>
            {
                break;
            }
            _ => count += 1,
        }
    }

    let symbol = input.raw_prefix_text(count);
    if let Some(spelling) = OperatorSpelling::from_symbol(symbol) {
        return Ok((spelling, input.after_raw_prefix(count)));
    }

    // A bindable arithmetic or shift token followed by a policy suffix lexes as
    // one suffixed operator (or `>>` plus suffix); name the rule instead of
    // listing spellings.
    if symbol
        .strip_suffix(['%', '|', '!'])
        .is_some_and(is_policy_base)
    {
        return Err(input.error_here(
            "a suffixed policy operator such as `+%`, `+|` or `+!` is a compiler-owned integer primitive; a declaration cannot bind one",
        ));
    }
    Err(input.error_here(unknown_operator_message(symbol)))
}

#[cold]
#[inline(never)]
fn unknown_operator_message(symbol: &str) -> String {
    let prefix = "unknown operator spelling `";
    let suffix = "`; expected one of";
    let choices: usize = OperatorSpelling::ALL
        .iter()
        .map(|spelling| 1 + spelling.symbol().len())
        .sum();
    let mut message = String::with_capacity(prefix.len() + symbol.len() + suffix.len() + choices);
    message.push_str(prefix);
    message.push_str(symbol);
    message.push_str(suffix);
    for spelling in OperatorSpelling::ALL {
        message.push(' ');
        message.push_str(spelling.symbol());
    }
    message
}

fn is_policy_base(symbol: &str) -> bool {
    matches!(symbol, "+" | "-" | "*" | "/" | "%" | "<<" | ">>")
}
