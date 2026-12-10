use crate::token_input::cursor::Input;
use tokens::PunctuationKind;

pub(crate) fn find_top_level_punctuation(
    input: Input<'_, '_>,
    delimiter: PunctuationKind,
) -> Option<usize> {
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;

    for (index, token) in input.tokens.iter().enumerate() {
        let Some(punctuation) = token.punctuation() else {
            continue;
        };
        // At depth zero a closing token belongs to the caller. Check before
        // updating the depths so a close in this input stays part of it.
        if punctuation == delimiter && (paren_depth | bracket_depth | brace_depth) == 0 {
            return Some(index);
        }
        match punctuation {
            PunctuationKind::LeftParen => paren_depth += 1,
            PunctuationKind::RightParen => paren_depth = paren_depth.saturating_sub(1),
            PunctuationKind::LeftBracket => bracket_depth += 1,
            PunctuationKind::RightBracket => bracket_depth = bracket_depth.saturating_sub(1),
            PunctuationKind::LeftBrace => brace_depth += 1,
            PunctuationKind::RightBrace => brace_depth = brace_depth.saturating_sub(1),
            _ => {}
        }
    }

    None
}
