// Parses irrefutable `let` destructuring patterns (named, typed-named,
// positional) and `let (value; out: local) = call();` proof-output bindings,
// desugaring them into synthetic locals and member reads.

use crate::errors::parse_error::ParseError;
use crate::expressions::parse::parse_expression_handle;
use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionNode, MatchFieldAction, TableMatchField, TableMemberExpression,
};
use syntax_trees::identifier::Identifier;
use syntax_trees::statement::{StatementHandle, StatementNode, TableLocalData};
use tokens::{CompactTokenKind, KeywordKind, PunctuationKind};

/// `let Pattern = expression;`, the binding of `wiki/spec/language/patterns.md`,
/// "Irrefutable data bindings". The pattern is one of the data patterns a
/// dispatch arm takes: named fields in braces, the same behind the record's
/// name, or positional components in parentheses.
///
/// A semicolon inside the opening parenthesis selects a proof-output binding.
/// Ordinary locals fall through to the local declaration parser.
#[cfg(test)]
pub(crate) fn parse_data_pattern_let<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> Result<Option<(HandleSpan<StatementHandle>, Input<'tokens, 'source>)>, ParseError> {
    if !input.at_keyword(KeywordKind::Let) {
        return Ok(None);
    }
    let after_let = input.after_raw_prefix(1);
    parse_data_pattern_let_after_let(syntax_trees, input, after_let)
}

pub(crate) fn parse_data_pattern_let_after_let<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    after_let: Input<'tokens, 'source>,
) -> Result<Option<(HandleSpan<StatementHandle>, Input<'tokens, 'source>)>, ParseError> {
    const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
    const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
    const COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Colon);
    const LEFT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBracket);

    let Some(first_code) = after_let.first_compact_kind() else {
        return Ok(None);
    };
    let (head, fields, after_pattern) = if first_code.0 == LEFT_BRACE {
        reject_retired_proof_output_binding(input, after_let)?;
        let (rows, rest) = named_rows(syntax_trees, after_let)?;
        (
            syntax_trees::types::TypeReferenceHandle::invalid(),
            rows,
            rest,
        )
    } else if first_code.0 == LEFT_PAREN {
        if opens_proof_output_binding(after_let) {
            // The selectors precede the call. A non-call or a missing terminator
            // must discard both before the ordinary local parser takes over.
            let checkpoint = syntax_trees.append_checkpoint();
            let binding = try_parse_proof_output_binding(syntax_trees, after_let);
            if binding.is_none() {
                syntax_trees.rewind_appended(checkpoint);
            }
            return Ok(binding);
        }
        let (pattern, rest) =
            crate::patterns::positional::parse_positional_pattern(syntax_trees, after_let)?;
        (
            syntax_trees::types::TypeReferenceHandle::invalid(),
            pattern.rows,
            rest,
        )
    } else if first_code.is_identifier_for_parser()
        && matches!(
            after_let
                .restarted_after_first()
                .first_compact_kind()
                .map(|code| code.0),
            Some(COLON | LEFT_BRACKET)
        )
    {
        return Ok(None);
    } else if names_pattern_head(after_let) {
        // The head is the record's type as a local's annotation would write
        // it. Typing compares it with the subject's own record.
        let (head, rest) = crate::types::references::parse_cast_target_type_reference_handle(
            syntax_trees,
            after_let,
        )?;
        if !rest.at_punctuation(PunctuationKind::LeftBrace) {
            return Err(rest.error_here("expected `{` to open the fields of this data pattern"));
        }
        let (rows, rest) = named_rows(syntax_trees, rest)?;
        (head, rows, rest)
    } else {
        return Ok(None);
    };
    let initializer_start = after_pattern.take_punctuation(PunctuationKind::Equal, "=")?;
    let (value, after_value) = parse_expression_handle(syntax_trees, initializer_start)?;
    // If the initializer is already a name or member chain rooted at a name,
    // project fields directly from it; otherwise bind a synthetic local so a
    // computed expression is evaluated once before reading each field.
    let mut base = syntax_trees.expressions.expression(value);
    while let ExpressionNode::Member(member_handle) = base {
        let receiver = syntax_trees.expressions.member(*member_handle).receiver;
        base = syntax_trees.expressions.expression(receiver);
    }
    let mut statements = HandleSpan::empty();
    let value = if matches!(base, ExpressionNode::Name { .. }) {
        value
    } else {
        // Keep a computed record alive while its fields are bound. The
        // generated name cannot be written by source and is local to this let.
        let subject_span = initializer_start.source_span_until(after_value);
        let name = Identifier::generated(format!("__pattern_subject#{}", subject_span.span.start));
        let capture = syntax_trees
            .statements
            .insert_local_data_statement(TableLocalData {
                name: name.clone(),
                initial_value: value,
                ..Default::default()
            });
        statements.push_contiguous(syntax_trees.items.append_statement_handle(capture));
        let member = syntax_trees.expressions.append_identifier_path_member(name);
        let subject = syntax_trees.expressions.insert(ExpressionNode::Name {
            members: HandleSpan::from_parts(member, 1),
            application: None,
        });
        syntax_trees
            .expressions
            .set_source_span(subject, subject_span);
        subject
    };
    let after_statement = after_value.take_punctuation(PunctuationKind::Semicolon, ";")?;

    // The marker local carries the pattern itself: every row the author
    // wrote, bound or waived, in authored order. Its name says nothing, so
    // coverage is decided on this roster once the subject's type has given
    // each entry its field.
    let marker = syntax_trees
        .statements
        .insert_local_data_statement(TableLocalData {
            role: language_core::LocalBindingRole::RecordPattern,
            name: Identifier::generated("__destructure"),
            type_reference: head,
            initial_value: value,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
            pattern_fields: fields,
        });
    let marker = syntax_trees.items.append_statement_handle(marker);
    statements.push_contiguous(marker);

    for field in fields.handles() {
        let row = syntax_trees.expressions.match_field(field);
        let MatchFieldAction::Bind(binding) = &row.action else {
            continue;
        };
        let position = match row.selector {
            language_core::PatternSelector::Name => None,
            language_core::PatternSelector::Position(position) => Some(position),
            language_core::PatternSelector::Rest => continue,
        };
        let binding = binding.clone();
        let member = row.member.clone();
        let written = member.source_span();
        let read = syntax_trees.expressions.insert_member_expression(
            TableMemberExpression {
                receiver: value,
                access_source_span: Default::default(),
                qualifier: None,
                member,
                position,
                case_variant: None,
            },
            if position.is_some() {
                // A positional read has no field name to point at. Its place in
                // the pattern is where a wrong arity or subject is reported.
                written
            } else {
                Default::default()
            },
        );
        let statement = syntax_trees
            .statements
            .insert_local_data_statement(TableLocalData {
                role: language_core::LocalBindingRole::Value,
                name: binding,
                type_reference: syntax_trees::types::TypeReferenceHandle::invalid(),
                initial_value: read,
                is_mutable: false,
                relevance: language_core::BindingRelevance::Relevant,
                pattern_fields: Default::default(),
            });
        statements.push_contiguous(syntax_trees.items.append_statement_handle(statement));
    }

    Ok(Some((statements, after_statement)))
}

// Lookahead only reads compact codes. Parsing the chosen branch owns
// identifier construction, file qualifier tracking and diagnostics.
fn semantic_kinds(kinds: &[u8]) -> impl Iterator<Item = CompactTokenKind> + '_ {
    kinds
        .iter()
        .copied()
        .map(CompactTokenKind)
        .filter(|kind| !kind.is_trivia())
}

/// Only `(;` and `(name;` start proof outputs.
fn opens_proof_output_binding(input: Input<'_, '_>) -> bool {
    const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
    let [LEFT_PAREN, body @ ..] = input.compact_kinds() else {
        return false;
    };
    let mut kinds = semantic_kinds(body);
    let mut separator = kinds.next();
    if separator.is_some_and(CompactTokenKind::is_identifier_for_parser) {
        separator = kinds.next();
    }
    separator.is_some_and(|kind| {
        kind.0 == CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon)
    })
}

/// A type path followed by `{` or `<`, including `|env|::Envelope<u32>`.
fn names_pattern_head(input: Input<'_, '_>) -> bool {
    const PIPE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Pipe);
    const SEPARATOR: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
    const OPEN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
    const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);

    let mut kinds = semantic_kinds(input.compact_kinds());
    let mut member = kinds.next();
    if member == Some(CompactTokenKind(PIPE)) {
        if !kinds
            .next()
            .is_some_and(CompactTokenKind::is_identifier_for_parser)
            || kinds.next() != Some(CompactTokenKind(PIPE))
            || kinds.next() != Some(CompactTokenKind(SEPARATOR))
        {
            return false;
        }
        member = kinds.next();
    }
    while member.is_some_and(CompactTokenKind::is_identifier_for_parser) {
        match kinds.next().map(|kind| kind.0) {
            Some(SEPARATOR) => member = kinds.next(),
            Some(OPEN | LESS) => return true,
            _ => return false,
        }
    }
    false
}

/// The rows between `{` and `}` of a named `let` pattern: `field` binds the
/// field, `field as name` renames it, `field as _` waives it, and a final
/// `..` waives every field the pattern does not mention.
fn named_rows<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<TableMatchField>> {
    let mut rest = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
    let rows = syntax_trees.expressions.try_insert_match_fields(|rows| {
        while !rest.at_punctuation(PunctuationKind::RightBrace) {
            if rest.at_punctuation(PunctuationKind::DotDot) {
                let (marker, after_marker) = rest.take_rest_marker()?;
                let after_marker = match after_marker.take_comma()? {
                    Some(next) => next,
                    None => after_marker,
                };
                if !after_marker.at_punctuation(PunctuationKind::RightBrace) {
                    return Err(after_marker.error_here(
                        "`..` waives the fields this pattern does not mention, so it is the last \
                         thing in the pattern",
                    ));
                }
                rows.insert(TableMatchField {
                    component: language_core::PatternComponent::Fields,
                    selector: language_core::PatternSelector::Rest,
                    member: marker,
                    action: MatchFieldAction::Waive,
                });
                rest = after_marker;
                break;
            }
            let row_start = rest;
            let (field, after_field) = rest.take_identifier()?;
            let (action, after_action) = if after_field.at_keyword(KeywordKind::As) {
                let after_as = after_field.take_keyword(KeywordKind::As, "as")?;
                if after_as.at_contextual("_") {
                    (MatchFieldAction::Waive, after_as.take_contextual("_")?)
                } else {
                    let (renamed, after_renamed) = after_as.take_identifier()?;
                    (MatchFieldAction::Bind(renamed), after_renamed)
                }
            } else if after_field.at_punctuation(PunctuationKind::Colon) {
                // patterns.md, "Irrefutable data bindings": "A pattern that can
                // fail rejects".
                return Err(after_field.error_here(
                    "a `let` pattern binds or waives each field and cannot test its value; \
                     use a `match` arm for a pattern that can fail",
                ));
            } else {
                (MatchFieldAction::Bind(field.clone()), after_field)
            };
            if let MatchFieldAction::Bind(binding) = &action
                && !rows.inserted().is_empty()
            {
                crate::patterns::fields::check_pattern_binding(
                    row_start,
                    rows.inserted(),
                    binding.as_str(&row_start),
                )?;
            }
            rows.insert(TableMatchField {
                component: language_core::PatternComponent::Fields,
                selector: language_core::PatternSelector::Name,
                member: field,
                action,
            });
            rest = match after_action.take_comma()? {
                Some(next) => next,
                None => {
                    if !after_action.at_punctuation(PunctuationKind::RightBrace) {
                        return Err(after_action
                            .error_here("expected `,` or `}` after a field of this data pattern"));
                    }
                    after_action
                }
            };
        }
        rest = rest.take_punctuation(PunctuationKind::RightBrace, "}")?;
        Ok(())
    })?;
    Ok((rows, rest))
}

fn try_parse_proof_output_binding<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    after_let: Input<'tokens, 'source>,
) -> Option<(HandleSpan<StatementHandle>, Input<'tokens, 'source>)> {
    use syntax_trees::statement::{TableProofOutputBindingStatement, TableProofOutputSelector};

    let mut rest = after_let
        .take_punctuation(PunctuationKind::LeftParen, "(")
        .ok()?;
    let mut bindings = HandleSpan::empty();

    if !rest.at_punctuation(PunctuationKind::Semicolon) {
        let (binding, next) = rest.take_identifier().ok()?;
        bindings.push_contiguous(syntax_trees.statements.insert_proof_output_selector(
            TableProofOutputSelector {
                output_field: Identifier::generated("value"),
                binding,
            },
        ));
        rest = next;
    }
    if !rest.at_punctuation(PunctuationKind::Semicolon) {
        return None;
    }
    rest = rest
        .take_punctuation(PunctuationKind::Semicolon, ";")
        .ok()?;

    while !rest.at_punctuation(PunctuationKind::RightParen) {
        let (output_field, next) = rest.take_identifier().ok()?;
        if !next.at_punctuation(PunctuationKind::Colon) {
            return None;
        }
        rest = next.take_punctuation(PunctuationKind::Colon, ":").ok()?;
        let (binding, next) = rest.take_identifier().ok()?;
        bindings.push_contiguous(syntax_trees.statements.insert_proof_output_selector(
            TableProofOutputSelector {
                output_field,
                binding,
            },
        ));
        if next.at_punctuation(PunctuationKind::Comma) {
            rest = next.take_punctuation(PunctuationKind::Comma, ",").ok()?;
        } else if next.at_punctuation(PunctuationKind::RightParen) {
            rest = next;
        } else {
            return None;
        }
    }
    rest = rest
        .take_punctuation(PunctuationKind::RightParen, ")")
        .ok()?;
    if bindings.is_empty() || !rest.at_punctuation(PunctuationKind::Equal) {
        return None;
    }
    rest = rest.take_punctuation(PunctuationKind::Equal, "=").ok()?;
    let (call, next) = parse_expression_handle(syntax_trees, rest).ok()?;
    if !matches!(
        syntax_trees.expressions.expression(call),
        ExpressionNode::Call(_)
    ) {
        return None;
    }
    if !next.at_punctuation(PunctuationKind::Semicolon) {
        return None;
    }
    rest = next
        .take_punctuation(PunctuationKind::Semicolon, ";")
        .ok()?;
    let statement = syntax_trees
        .statements
        .insert(StatementNode::ProofOutputBindingStatement(
            TableProofOutputBindingStatement { bindings, call },
        ));
    let statement = syntax_trees.items.append_statement_handle(statement);
    Some((HandleSpan::from_parts(statement, 1), rest))
}

fn reject_retired_proof_output_binding(
    input: Input<'_, '_>,
    after_let: Input<'_, '_>,
) -> Result<(), ParseError> {
    let mut kinds = semantic_kinds(after_let.compact_kinds());
    if kinds
        .nth(1)
        .is_some_and(CompactTokenKind::is_identifier_for_parser)
        && kinds.next().is_some_and(|kind| {
            kind.0 == CompactTokenKind::encode_punctuation(PunctuationKind::Colon)
        })
    {
        return Err(input.error_here(
            "generated proof-output packages were removed; bind results and proofs with `let (value; out: local) = call();` or `let (; out: local) = call();`",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend_fixture::Lexer;
    use source_text::SourceId;

    #[test]
    fn rejected_proof_outputs_leave_no_selector_or_call_rows() {
        let source_id = SourceId::default();
        let mut trees = SyntaxTrees::new(source_id);
        let mut parse = |source: &str| {
            let tokens = Lexer::new(source).tokenize().unwrap();
            let mut structure = tokens::TokenStructure::default();
            structure.index_lossless(&tokens);
            let input = Input::new(source_id, &tokens, &structure, &mut trees);
            let before = trees.expressions.expression_count();
            let Some((statements, _)) = parse_data_pattern_let(&mut trees, input).unwrap() else {
                assert_eq!(trees.expressions.expression_count(), before);
                return None;
            };
            let [statement] = trees.items.statements(statements) else {
                panic!("expected one proof output statement");
            };
            let StatementNode::ProofOutputBindingStatement(output) =
                trees.statements.statement(*statement)
            else {
                panic!("expected proof outputs");
            };
            Some(output.bindings)
        };
        let first = parse("let (result;) = produce();").unwrap();
        assert!(parse("let (ignored; proof: ) = produce();").is_none());
        assert!(parse("let (ignored;) = produce().field;").is_none());
        assert!(parse("let (; proof: ignored) = produce()").is_none());
        assert!(parse("let (result;) = produce()").is_none());
        let next = parse("let (; proof: checked) = produce();").unwrap();
        assert_eq!(next.start().arena_index(), first.start().arena_index() + 1);
        assert_eq!(
            trees.statements.proof_output_selectors(first)[0]
                .binding
                .as_str(&trees),
            "result"
        );
        assert_eq!(
            trees.statements.proof_output_selectors(next)[0]
                .binding
                .as_str(&trees),
            "checked"
        );
    }

    #[test]
    fn named_patterns_compare_only_bound_names_in_the_current_pattern() {
        crate::tests::parse_source(
            "machine inspect() { let { item } = first; let { item as _, ignored as _, items, entry as item } = second; }",
        );
        let error = crate::tests::parse_error(
            "machine inspect() { let { item, ignored as _, items, entry as item } = packet; }",
        );
        assert_eq!(
            error.message.as_ref(),
            "pattern binding `item` is introduced more than once in this pattern",
        );
        assert_eq!(error.source_span.span, source_text::Span::new(53, 58));
    }

    #[test]
    fn named_rows_limit_duplicate_checks_to_the_current_pattern() {
        let tokens = Lexer::new("{item}{item,item}{entry as item}")
            .tokenize()
            .unwrap();
        let source_id = SourceId(7);
        let mut syntax = SyntaxTrees::new(source_id);
        let mut structure = tokens::TokenStructure::default();
        structure.index_lossless(&tokens);
        let input = Input::new(source_id, &tokens, &structure, &mut syntax);
        let (first, duplicate) = named_rows(&mut syntax, input).unwrap();
        let Err(error) = named_rows(&mut syntax, duplicate) else {
            panic!("a repeated binding must reject the pattern");
        };
        assert_eq!(error.source_span.span.start, 12);
        let (last, _) = named_rows(&mut syntax, duplicate.restarted_from(5)).unwrap();
        assert_eq!(first.start().arena_index() + 1, last.start().arena_index());
        let renamed = syntax.expressions.match_field(last.start());
        assert_eq!(renamed.member.as_str(&syntax), "entry");
        assert!(
            matches!(&renamed.action, MatchFieldAction::Bind(binding) if binding.as_str(&syntax) == "item")
        );
    }

    #[test]
    fn typed_pattern_lookahead_accepts_only_complete_paths() {
        for (source, expected) in [
            ("Pair {", true),
            ("|env| /* gap */ ::Envelope<u32>", true),
            ("|env|::Pair::Item {", true),
            ("module::data {", true),
            ("|env|:: {", false),
            ("|env::Pair {", false),
            ("Pair::<", false),
            ("self {", false),
            ("name: Type", false),
        ] {
            let tokens = Lexer::new(source).tokenize().unwrap();
            let source_id = SourceId::default();
            let mut trees = SyntaxTrees::new(source_id);
            let mut structure = tokens::TokenStructure::default();
            structure.index_lossless(&tokens);
            let input = Input::new(source_id, &tokens, &structure, &mut trees);
            assert_eq!(names_pattern_head(input), expected, "{source}");
        }
    }

    #[test]
    fn let_heads_keep_their_statement_diagnostics() {
        crate::tests::parse_source(
            "machine inspect() { let mutable: u8 = 1; let (first, second) = pair; let (; proof: bound) = produce(); }",
        );
        for (source, expected) in [
            (
                "machine inspect() { let mutable name: u8 = 1; }",
                "declare a writable local",
            ),
            (
                "machine inspect() { let { value /* gap */ : first } = produce(); }",
                "generated proof-output packages were removed",
            ),
        ] {
            let error = crate::tests::parse_error(source);
            assert!(
                error.message.contains(expected),
                "{source}: {}",
                error.message
            );
        }
    }

    #[test]
    fn only_a_semicolon_after_an_optional_name_opens_proof_outputs() {
        for (source, expected) in [
            ("(; proof: bound)", true),
            ("(value /* gap */ ; proof: bound)", true),
            ("(data; proof: bound)", true),
            ("(self; proof: bound)", false),
            ("(value, other)", false),
            ("value;", false),
            ("(value", false),
            ("(", false),
        ] {
            let tokens = Lexer::new(source).tokenize().unwrap();
            let source_id = SourceId::default();
            let mut trees = SyntaxTrees::new(source_id);
            let mut structure = tokens::TokenStructure::default();
            structure.index_lossless(&tokens);
            let input = Input::new(source_id, &tokens, &structure, &mut trees);
            assert_eq!(opens_proof_output_binding(input), expected, "{source}");
        }
    }
}
