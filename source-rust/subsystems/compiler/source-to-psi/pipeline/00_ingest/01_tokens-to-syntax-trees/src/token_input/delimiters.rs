// Single-pass balanced-delimiter scanners over raw compact token kinds for lookahead without parsing.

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

pub(crate) enum BraceRole {
    OperandGroup,
    BodyBoundary,
}

/// Find the raw offset of the closing angle without parsing or rewinding.
/// A group can contain comparisons, shifts and array semicolons. A brace
/// groups a static argument but ends a declaration prefix outside operands.
pub(crate) fn closing_angle(kinds: &[u8], braces: BraceRole) -> Option<usize> {
    const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
    const GREATER: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Greater);
    const SEMICOLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon);

    let [LESS, body @ ..] = kinds else {
        return None;
    };
    let mut angle_depth = 1usize;
    let mut group_depth = 0usize;
    for (offset, &code) in body.iter().enumerate() {
        match code {
            LEFT_PAREN | LEFT_BRACKET => group_depth += 1,
            RIGHT_PAREN | RIGHT_BRACKET => group_depth = group_depth.checked_sub(1)?,
            LEFT_BRACE if matches!(braces, BraceRole::OperandGroup) => group_depth += 1,
            RIGHT_BRACE if matches!(braces, BraceRole::OperandGroup) => {
                group_depth = group_depth.checked_sub(1)?;
            }
            _ if group_depth != 0 => continue,
            LESS => angle_depth += 1,
            GREATER if angle_depth == 1 => return Some(offset + 1),
            GREATER => angle_depth -= 1,
            LEFT_BRACE | RIGHT_BRACE | SEMICOLON => return None,
            _ => {}
        }
    }
    None
}

/// Returns a raw token offset from the input cursor, counting intervening trivia.
pub(crate) fn find_top_level_punctuation(
    input: Input<'_, '_>,
    delimiter: PunctuationKind,
) -> Option<usize> {
    scan_top_level(input.compact_kinds(), delimiter, ScanScope::Input)
}

/// Return the raw index of the closing parenthesis of the leading group.
pub(crate) fn closing_parenthesis(kinds: &[u8]) -> Option<usize> {
    let [LEFT_PAREN, body @ ..] = kinds else {
        return None;
    };
    scan_top_level(body, PunctuationKind::RightParen, ScanScope::LeadingGroup)
        .map(|offset| offset + 1)
}

/// A contextual word followed by a single argument list can be the callee
/// itself. An acknowledged parenthesized callee needs a second opening paren.
pub(crate) fn starts_parenthesized_call(kinds: &[u8]) -> bool {
    let Some(closing) = closing_parenthesis(kinds) else {
        return false;
    };
    kinds[closing + 1..]
        .iter()
        .copied()
        .find(|&code| !CompactTokenKind(code).is_trivia())
        == Some(LEFT_PAREN)
}

/// Only the first group can be a tuple. A comma in a later call such as
/// `ready(a, b)` belongs to the expression being parsed.
pub(crate) fn leading_paren_group_has_top_level_comma(kinds: &[u8]) -> bool {
    let [LEFT_PAREN, body @ ..] = kinds else {
        return false;
    };
    scan_top_level(body, PunctuationKind::Comma, ScanScope::LeadingGroup).is_some()
}

/// A fixed array has a top-level semicolon before the leading bracket
/// closes. An unmatched closer ends this probe even on incomplete input.
pub(crate) fn starts_fixed_array_type(kinds: &[u8]) -> bool {
    let [LEFT_BRACKET, body @ ..] = kinds else {
        return false;
    };
    scan_top_level(body, PunctuationKind::Semicolon, ScanScope::LeadingGroup).is_some()
}

enum ScanScope {
    Input,        // Scan to the end of the cursor slice; unmatched closers saturate at zero depth.
    LeadingGroup, // Stop at the first unmatched closer, even on incomplete input.
}

fn scan_top_level(kinds: &[u8], delimiter: PunctuationKind, scope: ScanScope) -> Option<usize> {
    let target = CompactTokenKind::encode_punctuation(delimiter);
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    for (offset, &code) in kinds.iter().enumerate() {
        // Bitwise OR collapses the three zero-checks into one branch on every token.
        if code == target && (paren_depth | bracket_depth | brace_depth) == 0 {
            return Some(offset);
        }
        match code {
            LEFT_PAREN => paren_depth += 1,
            RIGHT_PAREN if paren_depth == 0 && matches!(scope, ScanScope::LeadingGroup) => {
                return None;
            }
            RIGHT_PAREN => paren_depth = paren_depth.saturating_sub(1),
            LEFT_BRACKET => bracket_depth += 1,
            RIGHT_BRACKET if bracket_depth == 0 && matches!(scope, ScanScope::LeadingGroup) => {
                return None;
            }
            RIGHT_BRACKET => bracket_depth = bracket_depth.saturating_sub(1),
            LEFT_BRACE => brace_depth += 1,
            RIGHT_BRACE if brace_depth == 0 && matches!(scope, ScanScope::LeadingGroup) => {
                return None;
            }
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
    fn closing_angle_stays_in_range_and_respects_the_brace_role() {
        let tokens = Lexer::new("<Outer<{ left > right; }>> next")
            .tokenize()
            .unwrap();
        let kinds = tokens.kinds_raw();
        let closing = kinds.len() - 3;
        assert_eq!(closing_angle(kinds, BraceRole::OperandGroup), Some(closing));
        assert_eq!(
            closing_angle(&kinds[..closing], BraceRole::OperandGroup),
            None
        );
        assert_eq!(closing_angle(kinds, BraceRole::BodyBoundary), None);

        for source in ["<Item; Next>", "<Item)>", "<Item]>", "<Item}>", "Item>"] {
            let tokens = Lexer::new(source).tokenize().unwrap();
            for braces in [BraceRole::OperandGroup, BraceRole::BodyBoundary] {
                assert_eq!(closing_angle(tokens.kinds_raw(), braces), None, "{source}");
            }
        }
    }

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
    fn only_a_comma_inside_the_leading_group_splits_components() {
        for (source, expected) in [
            ("", false),
            ("ready(a, b)", false),
            ("(a), (b, c)", false),
            ("(ready(a, b) && [c, d] && {e, f})", false),
            (" (ready(a, b), c)", true),
            ("(a,)", true),
            ("(a,", true),
            ("(first], later)", false),
            ("(first}, later)", false),
        ] {
            let tokens = Lexer::new(source).tokenize().unwrap();
            let source_id = SourceId(7);
            let mut syntax = SyntaxTrees::new(source_id);
            let input = Input::new(source_id, &tokens, &mut syntax);
            assert_eq!(
                input.leading_paren_group_has_top_level_comma(),
                expected,
                "{source}"
            );
        }
    }

    #[test]
    fn leading_group_stops_at_the_cursor_limit() {
        let tokens = Lexer::new(" f(a,b)").tokenize().unwrap();
        let source = SourceId(7);
        let mut syntax = SyntaxTrees::new(source);
        let input = Input::new(source, &tokens, &mut syntax).restarted_after_first();
        let comma = input.restarted_from(2);
        assert!(input.leading_paren_group_has_top_level_comma());
        assert!(
            !input
                .slice_before(comma)
                .leading_paren_group_has_top_level_comma()
        );
        assert!(
            !input
                .slice_before(input)
                .leading_paren_group_has_top_level_comma()
        );
    }
    #[test]
    fn parenthesized_call_uses_the_first_top_level_close_and_next_semantic_token() {
        for (source, expected) in [
            ("", false),
            ("()", false),
            ("(next) /* gap */ (args)", true),
            ("(pick(items[0], { make() })) // gap\n (args)", true),
            ("(next) + (later)(args)", false),
            ("([next)(args)", false),
            ("({next)(args)", false),
            ("((next)(args)", false),
            ("(next])(args)", false),
            ("(next})(args)", false),
            ("([next)] )(args)", false),
        ] {
            let tokens = Lexer::new(source).tokenize().unwrap();
            assert_eq!(
                starts_parenthesized_call(tokens.kinds_raw()),
                expected,
                "{source}"
            );
        }
        let tokens = Lexer::new("(next) /* gap */ (args)").tokenize().unwrap();
        let kinds = tokens.kinds_raw();
        let second = kinds.iter().rposition(|&code| code == LEFT_PAREN).unwrap();
        assert!(!starts_parenthesized_call(&kinds[..second]));
        assert!(starts_parenthesized_call(&kinds[..=second]));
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
