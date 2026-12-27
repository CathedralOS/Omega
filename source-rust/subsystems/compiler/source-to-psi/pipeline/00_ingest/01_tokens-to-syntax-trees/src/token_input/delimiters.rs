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

// One 64 KiB window per active type parser. An opening slot first links
// to its parent and then holds the matching closer. Only openings within
// the window need links. Deeper openings beyond it contribute to depth,
// and start a new window when the grammar reaches them.
const ANGLE_SLOTS: usize = 16 * 1024;
const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
const GREATER: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Greater);

#[derive(Default)]
pub(crate) struct AngleTile {
    links: arena::Arena<u32>,
    slots: Option<arena::HandleSpan<u32>>,
    first: u32,
    covered: usize,
}

impl AngleTile {
    pub(crate) fn reset(&mut self) {
        self.covered = 0;
    }

    pub(crate) fn closing(&mut self, input: Input<'_, '_>) -> Option<usize> {
        let kinds = input.compact_kinds();
        debug_assert_eq!(kinds.first(), Some(&LESS));
        let start = input.token_position();
        let offset = start.wrapping_sub(self.first) as usize;
        if offset < self.covered {
            let end = self.links.storage_slice()[offset] as usize;
            // Openings inside parentheses or brackets belong to a separate
            // grammar context. They were deliberately left unpaired.
            if end > offset && end - offset < kinds.len() {
                return Some(end - offset);
            }
        }

        self.first = start;
        self.reset();
        let span = *self
            .slots
            .get_or_insert_with(|| self.links.insert_many(std::iter::repeat_n(0, ANGLE_SLOTS)));
        let links = self.links.span_mut_or_empty(span);
        let closing = scan_angles(kinds, BraceRole::BodyBoundary, links)?;
        links[0] = closing as u32;
        self.covered = closing.min(links.len());
        Some(closing)
    }
}

/// Find the raw offset of the closing angle without parsing or rewinding.
/// A group can contain comparisons, shifts and array semicolons. A brace
/// groups a static argument but ends a declaration prefix outside operands.
pub(crate) fn closing_angle(kinds: &[u8], braces: BraceRole) -> Option<usize> {
    scan_angles(kinds, braces, &mut [])
}

#[inline]
fn scan_angles(kinds: &[u8], braces: BraceRole, links: &mut [u32]) -> Option<usize> {
    const SEMICOLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon);
    let [LESS, body @ ..] = kinds else {
        return None;
    };
    let mut group_depth = 0usize;
    let mut parent = 0u32;
    let mut unindexed_depth = 0usize;
    for (index, &code) in body.iter().enumerate() {
        let offset = index + 1;
        if matches!(code, LEFT_PAREN | LEFT_BRACKET)
            || (code == LEFT_BRACE && matches!(braces, BraceRole::OperandGroup))
        {
            group_depth += 1;
        } else if matches!(code, RIGHT_PAREN | RIGHT_BRACKET)
            || (code == RIGHT_BRACE && matches!(braces, BraceRole::OperandGroup))
        {
            group_depth = group_depth.checked_sub(1)?;
        } else if code == LESS {
            if let Some(slot) = links.get_mut(offset) {
                *slot = parent;
                if group_depth == 0 {
                    parent = offset as u32;
                }
            } else if group_depth == 0 {
                unindexed_depth += 1;
            }
        } else if group_depth == 0 && code == GREATER {
            if unindexed_depth != 0 {
                unindexed_depth -= 1;
            } else if parent == 0 {
                return Some(offset);
            } else {
                parent = std::mem::replace(&mut links[parent as usize], offset as u32);
            }
        } else if group_depth == 0 && matches!(code, LEFT_BRACE | RIGHT_BRACE | SEMICOLON) {
            return None;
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
        let depth = match code {
            LEFT_PAREN | RIGHT_PAREN => Some(&mut paren_depth),
            LEFT_BRACKET | RIGHT_BRACKET => Some(&mut bracket_depth),
            LEFT_BRACE | RIGHT_BRACE => Some(&mut brace_depth),
            _ => None,
        };
        if let Some(depth) = depth {
            if matches!(code, LEFT_PAREN | LEFT_BRACKET | LEFT_BRACE) {
                *depth += 1;
            } else if *depth == 0 && matches!(scope, ScanScope::LeadingGroup) {
                return None;
            } else {
                *depth = depth.saturating_sub(1);
            }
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
    fn tiled_angles_match_independent_scans_across_groups_boundaries_and_reuse() {
        let mut tile = AngleTile::default();
        let wide = format!("<Outer<{}Inner<T>>>", "name ".repeat(ANGLE_SLOTS / 2));
        for source in [
            "<A<B<C>>, D<E>>",
            "<(x < y), [T; a > b], C<D>>",
            "<A<B>;>",
            &wide,
            "<A<B>::C>",
        ] {
            let tokens = Lexer::new(source).tokenize().unwrap();
            let mut trees = SyntaxTrees::new(SourceId(1));
            let input = Input::new(SourceId(1), &tokens, &mut trees);
            tile.reset();
            for (offset, &code) in tokens.kinds_raw().iter().enumerate() {
                if code == LESS {
                    let rest = input.after_raw_prefix(offset);
                    assert_eq!(
                        tile.closing(rest),
                        closing_angle(rest.compact_kinds(), BraceRole::BodyBoundary)
                    );
                }
            }
        }
    }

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
