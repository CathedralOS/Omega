use crate::token_input::cursor::Input;
use tokens::{CompactTokenKind, PunctuationKind};

pub(crate) const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
pub(crate) const RIGHT_PAREN: u8 =
    CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
pub(crate) const LEFT_BRACKET: u8 =
    CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);
pub(crate) const RIGHT_BRACKET: u8 =
    CompactTokenKind::encode_punctuation(PunctuationKind::RightBracket);
pub(crate) const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
pub(crate) const RIGHT_BRACE: u8 =
    CompactTokenKind::encode_punctuation(PunctuationKind::RightBrace);

/// Returns a raw token offset from the input cursor, counting intervening trivia.
pub(crate) fn find_top_level_punctuation(
    input: Input<'_, '_>,
    delimiter: PunctuationKind,
) -> Option<usize> {
    let target = CompactTokenKind::encode_punctuation(delimiter);
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    for (offset, &code) in input.compact_kinds().iter().enumerate() {
        if code == target && (paren_depth | bracket_depth | brace_depth) == 0 {
            return Some(offset);
        }
        match code {
            LEFT_PAREN => paren_depth += 1,
            RIGHT_PAREN => paren_depth = paren_depth.saturating_sub(1),
            LEFT_BRACKET => bracket_depth += 1,
            RIGHT_BRACKET => bracket_depth = bracket_depth.saturating_sub(1),
            LEFT_BRACE => brace_depth += 1,
            RIGHT_BRACE => brace_depth = brace_depth.saturating_sub(1),
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend_fixture::Lexer;
    use source_text::SourceId;
    use syntax_trees::SyntaxTrees;

    #[test]
    fn delimiter_offsets_are_relative_to_the_bounded_input() {
        let tokens = Lexer::new(" f(a, [b; c]);").tokenize().unwrap();
        let source = SourceId(7);
        let mut syntax = SyntaxTrees::new(source);
        let input = Input::new(source, &tokens, &mut syntax);
        let semicolon = PunctuationKind::Semicolon;
        assert_eq!(find_top_level_punctuation(input, semicolon), Some(12));
        assert_eq!(
            find_top_level_punctuation(input, PunctuationKind::Comma),
            None
        );
        let inside = input.restarted_from(2);
        assert_eq!(
            find_top_level_punctuation(inside, PunctuationKind::RightParen),
            Some(9)
        );

        let (before, rest) = input
            .split_at_top_level_punctuation(semicolon, "missing ;")
            .unwrap();
        assert_eq!(find_top_level_punctuation(before, semicolon), None);
        assert_eq!(find_top_level_punctuation(rest, semicolon), Some(0));
        assert_eq!(
            find_top_level_punctuation(input.slice_before(input), semicolon),
            None
        );
    }

    #[test]
    fn unmatched_closers_leave_other_delimiter_depths_unchanged() {
        let tokens = Lexer::new(" ]{);};").tokenize().unwrap();
        let source = SourceId(7);
        let mut syntax = SyntaxTrees::new(source);
        let input = Input::new(source, &tokens, &mut syntax);
        assert_eq!(
            find_top_level_punctuation(input, PunctuationKind::Semicolon),
            Some(5)
        );
    }
}
