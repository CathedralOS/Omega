//! A positional data pattern, `(first, _, ..)`, names no field. The parser
//! cannot know which field each place selects, because that depends on the
//! subject's record. It records what was written: one row per component
//! with its place counted from zero, and one more row for a final `..` that
//! spans exactly those two bytes. Typing gives each row its field.
//!
//! `wiki/spec/language/patterns.md`, "Data and case decomposition": "A
//! positional pattern binds fields by position; binding names need not match
//! declaration names", and "An explicit `..` may waive the remaining
//! components."

use crate::token_input::cursor::{Input, ParseResult};
use crate::token_input::delimiters::{LEFT_PAREN, RIGHT_BRACE, RIGHT_BRACKET, RIGHT_PAREN};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{MatchFieldAction, TableMatchField};
use syntax_trees::identifier::Identifier;
use tokens::{CompactTokenKind, KeywordKind, PunctuationKind};

pub(crate) struct PositionalPattern {
    /// The components in written order, then the `..` row when there is one.
    pub(crate) rows: HandleSpan<TableMatchField>,
    pub(crate) has_rest: bool, // True when the final row in `rows` is the `..` rest waiver.
}

/// Whether the tokens at `input` open a positional pattern that an arm's
/// end, guard or tuple component delimiter follows, or that ends an arm already cut at its
/// `->`. `(value)` and `(low..high)` stay parenthesized expressions: only a
/// comma between components, a lone `..` or an empty group makes the
/// parentheses a pattern.
pub(crate) fn starts_positional_arm(input: Input<'_, '_>) -> bool {
    const COMMA: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Comma);
    const REST: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::DotDot);
    const ARROW: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Arrow);
    const IF: u8 = CompactTokenKind::encode_keyword(KeywordKind::If);

    let [LEFT_PAREN, ..] = input.compact_kinds() else {
        return false;
    };
    let mut depth = 0usize;
    let mut separated = false;
    let mut close = input.len();
    for (offset, code, opens) in input.structural_events(1) {
        if opens {
            depth += 1;
        } else if matches!(code, RIGHT_PAREN | RIGHT_BRACKET | RIGHT_BRACE) {
            if depth == 0 {
                close = offset;
                break;
            }
            depth -= 1;
        } else if code == COMMA && depth == 0 {
            separated = true;
        }
    }
    let group = input
        .slice_before(input.restarted_from(close))
        .restarted_after_first();
    let positional = separated
        || group.is_empty()
        || (group.first_compact_kind() == Some(CompactTokenKind(REST))
            && group.restarted_after_first().is_empty());
    positional
        && input
            .restarted_from(close.saturating_add(1))
            .first_compact_kind()
            .is_none_or(|kind| matches!(kind.0, ARROW | COMMA | RIGHT_PAREN | IF))
}

/// The components between `(` and `)`. Each is a binding name or `_`, and a
/// `..` may come last. The cursor starts at the `(`.
pub(crate) fn parse_positional_pattern<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, PositionalPattern> {
    let opened = input;
    let mut input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    let mut has_rest = false;
    let rows = syntax_trees.expressions.try_insert_match_fields(|rows| {
        let mut separated = false;
        while !input.at_punctuation(PunctuationKind::RightParen) {
            if input.at_punctuation(PunctuationKind::DotDot) {
                let (marker, rest) = input.take_rest_marker()?;
                if !rest.at_punctuation(PunctuationKind::RightParen) {
                    return Err(rest.error_here(
                        "`..` waives the remaining components, so it is the last thing in a positional pattern",
                    ));
                }
                rows.insert(TableMatchField {
                    component: language_core::PatternComponent::Fields,
                    selector: language_core::PatternSelector::Rest,
                    member: marker,
                    action: MatchFieldAction::Waive,
                });
                has_rest = true;
                input = rest;
                break;
            }
            let position = u32::try_from(rows.inserted().len())
                .map_err(|_| input.error_here("a positional pattern has too many components"))?;
            let (field, rest) = component(input, position, rows.inserted())?;
            rows.insert(field);
            input = match rest.take_comma()? {
                Some(next) => {
                    separated = true;
                    next
                }
                None => {
                    if !rest.at_punctuation(PunctuationKind::RightParen) {
                        return Err(
                            rest.error_here("expected `,` or `)` after a positional pattern component")
                        );
                    }
                    rest
                }
            };
        }
        input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
        if rows.inserted().len() == 1 && !has_rest && !separated {
            // Parentheses around one name group it elsewhere in the language,
            // so this spelling would not say whether a field is decomposed.
            return Err(opened.error_here(
                "a single name in parentheses is not a positional pattern; use `(name,)` for a 1-field record or `let name: T = ...` to bind the value",
            ));
        }
        Ok(())
    })?;
    Ok((PositionalPattern { rows, has_rest }, input))
}

/// One component: `_` waives its field and a name binds it.
fn component<'tokens, 'source>(
    input: Input<'tokens, 'source>,
    position: u32,
    earlier: &[TableMatchField],
) -> ParseResult<'tokens, 'source, TableMatchField> {
    if input.is_empty() {
        return Err(input.error_here("expected a positional pattern component or `)`"));
    }
    let refused = || {
        input.error_here(
            "positional patterns only allow bindings, `_`, or a trailing `..`; use `Type { field: value, .. }` to match a field value",
        )
    };
    if !input.at_identifier() {
        return Err(refused());
    }
    let (binding, rest) = input.take_identifier()?;
    let written = binding.source_span();
    let action = match binding.as_str(&input) {
        "_" => MatchFieldAction::Waive,
        "true" | "false" => return Err(refused()),
        name => {
            if !rest.at_punctuation(PunctuationKind::Comma)
                && !rest.at_punctuation(PunctuationKind::RightParen)
            {
                return Err(refused());
            }
            if !earlier.is_empty() {
                crate::patterns::fields::check_pattern_binding(input, earlier, name)?;
            }
            MatchFieldAction::Bind(binding)
        }
    };
    Ok((
        TableMatchField {
            component: language_core::PatternComponent::Fields,
            selector: language_core::PatternSelector::Position(position),
            // The position keeps the written extent without taking the binding's name.
            member: Identifier::new("", written),
            action,
        },
        rest,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend_fixture::Lexer;
    use source_text::SourceId;

    #[test]
    fn positional_rows_roll_back_only_the_refused_pattern() {
        let tokens = Lexer::new("(item,)(item,item)(item,)").tokenize().unwrap();
        let source_id = SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let mut structure = tokens::TokenStructure::default();
        structure.index_lossless(&tokens);
        let input = Input::new(source_id, &tokens, &structure, &mut syntax);
        let (first, duplicate) = parse_positional_pattern(&mut syntax, input).unwrap();
        let Err(error) = parse_positional_pattern(&mut syntax, duplicate) else {
            panic!("a repeated binding must reject the pattern");
        };
        assert!(error.message.contains("introduced more than once"));
        assert_eq!(error.source_span.span.start, 13);
        let (last, _) = parse_positional_pattern(&mut syntax, duplicate.restarted_from(5)).unwrap();
        assert_eq!(
            first.rows.start().arena_index() + 1,
            last.rows.start().arena_index()
        );
        let first_row = syntax.expressions.match_field(first.rows.start());
        let last_row = syntax.expressions.match_field(last.rows.start());
        assert_eq!(first_row.member.source_span().span.start, 1);
        assert_eq!(last_row.member.source_span().span.start, 19);
        assert_eq!(first_row.member.as_str(&syntax), "");
        let MatchFieldAction::Bind(binding) = &first_row.action else {
            panic!("expected a positional binding");
        };
        assert_eq!(binding.as_str(&syntax), "item");
        assert_eq!(binding.source_span(), first_row.member.source_span());
    }

    #[test]
    fn positional_rows_keep_long_source_offsets_and_resume_after_trivia() {
        let source = format!("{}({}..) /* gap */ ->", " ".repeat(520), "_,".repeat(16));
        let tokens = Lexer::new(&source).tokenize().unwrap();
        let source_id = SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let mut structure = tokens::TokenStructure::default();
        structure.index_lossless(&tokens);
        let input = Input::new(source_id, &tokens, &structure, &mut syntax);
        let (pattern, rest) = parse_positional_pattern(&mut syntax, input).unwrap();
        assert!(pattern.has_rest);
        let rows = syntax.expressions.match_fields(pattern.rows);
        assert_eq!(rows.len(), 17);
        assert_eq!(rows[16].member.source_span().span.start, 553);
        assert!(rest.at_punctuation(PunctuationKind::Arrow));
    }

    #[test]
    fn positional_lookahead_respects_outer_separators_and_arm_boundaries() {
        for (source, expected) in [
            ("(a, b) ->", true),
            ("(..)", true),
            (" /* lead */ () /* guard */ if", true),
            ("(value) ->", false),
            ("(low..high) ->", false),
            ("(a, b) + c", false),
            ("([a, b]) ->", false),
            ("(a, [b, c]),", true),
            ("( /* gap */ .. ) )", true),
            ("(.. ..)", false),
            ("(a,", true),
            ("(a", false),
        ] {
            let tokens = Lexer::new(source).tokenize().unwrap();
            let source_id = SourceId(7);
            let mut syntax = SyntaxTrees::new(source_id);
            let mut structure = tokens::TokenStructure::default();
            structure.index_lossless(&tokens);
            let input = Input::new(source_id, &tokens, &structure, &mut syntax);
            assert_eq!(starts_positional_arm(input), expected, "{source}");
        }

        let tokens = Lexer::new("(a,b)+c").tokenize().unwrap();
        let source_id = SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let mut structure = tokens::TokenStructure::default();
        structure.index_lossless(&tokens);
        let input = Input::new(source_id, &tokens, &structure, &mut syntax);
        assert!(!starts_positional_arm(input));
        assert!(starts_positional_arm(
            input.slice_before(input.restarted_from(5))
        ));
        assert!(!starts_positional_arm(input.slice_before(input)));
    }
}
