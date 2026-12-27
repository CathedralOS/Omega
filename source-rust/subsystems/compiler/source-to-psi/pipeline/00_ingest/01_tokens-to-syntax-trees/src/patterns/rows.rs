// Parses dispatch subjects, single and tuple pattern rows, row guards, and
// duplicate-binding checks using an inline-first flat lookup set.

use crate::errors::parse_error::ParseError;
use crate::expressions::parse::parse_expression_handle_without_struct_literals;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use arena::{Handle, HandleSpan};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, MatchPattern, MatchSubjectCapture, TableDestructurePattern,
};
use syntax_trees::statement::DispatchPattern;
use tokens::{CompactTokenKind, KeywordKind, PunctuationKind};

use crate::patterns::bindings::{BoundField, rewrite_row_bindings};

struct Decomposition {
    capture: Handle<MatchSubjectCapture>,
    pattern: TableDestructurePattern,
    subject: ExpressionHandle,
}

impl Decomposition {
    fn capture(
        trees: &mut SyntaxTrees,
        capture: Handle<MatchSubjectCapture>,
        pattern: TableDestructurePattern,
    ) -> Self {
        let saved = trees.expressions.insert(ExpressionNode::SavedSubject(
            syntax_trees::expression::TableSavedSubject {
                component: Default::default(),
                capture,
                pattern_head: pattern.head,
            },
        ));
        let subject = trees.expressions.match_subject(capture).subject;
        let span = trees.expressions.source_span(subject);
        trees.expressions.set_source_span(saved, span);
        Self {
            capture,
            pattern,
            subject: saved,
        }
    }

    fn into_pattern(
        self,
        trees: &SyntaxTrees,
        input: Input<'_, '_>,
        fields: &[BoundField],
    ) -> Result<DispatchPattern, ParseError> {
        if !fields.is_empty() {
            let selectors = trees
                .statements
                .outcome_proof_selectors(self.pattern.proof_selectors);
            if fields.len() > 1 || !selectors.is_empty() {
                // The last field has no later reader. Nine fields only need
                // eight inline entries, even when the last name is distinct.
                let prefix_count = fields.len() - 1;
                let mut names = FlatBindingSubjectSet::new(prefix_count);
                for (index, field) in fields.iter().enumerate() {
                    let name = field.name(trees);
                    let previous = if index < prefix_count {
                        names.record(name, field.subject)
                    } else {
                        names.lookup(name)
                    };
                    if previous.is_valid()
                        || selectors
                            .iter()
                            .any(|selector| selector.binding.as_str(trees) == name)
                    {
                        return Err(input.error_here(format!(
                            "pattern binding `{name}` is introduced more than once in this arm"
                        )));
                    }
                }
            }
        }
        Ok(DispatchPattern {
            capture: self.capture,
            pattern: MatchPattern::Destructure(self.pattern),
        })
    }
}

// A fresh transition row becomes a boxed slice. Match scratch can
// grow geometrically for wider or nested rows.
fn reserve_row(patterns: &mut Vec<DispatchPattern>, count: usize) {
    if patterns.capacity() == 0 {
        patterns.reserve_exact(count);
    } else {
        patterns.reserve(count);
    }
}

// Append this row's patterns and bindings. The caller keeps its binding
// suffix through the target, then restores the enclosing scope.
pub(crate) fn parse_dispatch_row<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mut subjects: impl ExactSizeIterator<Item = Handle<MatchSubjectCapture>>,
    patterns: &mut Vec<DispatchPattern>,
    bindings: &mut Vec<BoundField>,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    let (pattern_input, rest) =
        input.split_at_top_level_punctuation(PunctuationKind::Arrow, "expected `->`")?;

    let subject_count = subjects.len();
    if subject_count == 1
        && let Some(subject) = subjects.next()
        && let (Some(decomposition), tail) =
            parse_decomposition(syntax_trees, pattern_input, subject)?
    {
        let binding_base = bindings.len();
        bindings.extend(BoundField::for_pattern(
            syntax_trees,
            decomposition.subject,
            &decomposition.pattern,
        ));
        let fields = &bindings[binding_base..];
        let guard = parse_row_guard(syntax_trees, tail, fields)?;
        let pattern = decomposition.into_pattern(syntax_trees, pattern_input, fields)?;
        reserve_row(patterns, 1);
        patterns.push(pattern);
        return Ok((guard, rest));
    }

    if subject_count >= 2 && pattern_input.at_punctuation(PunctuationKind::LeftParen) {
        let condition =
            parse_tuple_pattern_arm(syntax_trees, pattern_input, subjects, patterns, bindings)?;
        return Ok((condition, rest));
    }

    // Tuple patterns were handled above. The remaining rows can keep only
    // one component. Parse the entire list to preserve syntax and arity errors.
    // A subjectless guard such as (used + needed) > capacity is one expression.
    let component_list = if subject_count == 0 {
        pattern_input.leading_paren_group_has_top_level_comma()
    } else {
        pattern_input.at_punctuation(PunctuationKind::LeftParen)
    };
    let (component, count, pattern_rest) = if component_list {
        let mut component = ExpressionHandle::invalid();
        let mut count = 0;
        let tail = parse_component_list(syntax_trees, pattern_input, true, |value| {
            component = value;
            count += 1;
        })?;
        (component, count, tail)
    } else {
        let (value, tail) = parse_component(syntax_trees, pattern_input, true)?;
        (value, 1, tail)
    };

    if subject_count == 0 {
        if !pattern_rest.is_empty() {
            return Err(pattern_rest.error_here("expected transition pattern"));
        }
        if count != 1 {
            return Err(
                input.error_here("anonymous transition blocks do not support tuple patterns")
            );
        }
        return Ok((component, rest));
    }

    let guard = parse_row_guard(syntax_trees, pattern_rest, &[])?;
    if count == 1 && !component.is_valid() {
        return Ok((guard, rest));
    }
    if count != subject_count {
        return Err(input.error_here(format!(
            "pattern arity {count} does not match subject arity {subject_count}"
        )));
    }

    reserve_row(patterns, 1);
    patterns.push(value_pattern(component));
    Ok((guard, rest))
}

fn parse_tuple_pattern_arm<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mut subjects: impl ExactSizeIterator<Item = Handle<MatchSubjectCapture>>,
    patterns: &mut Vec<DispatchPattern>,
    bindings: &mut Vec<BoundField>,
) -> Result<ExpressionHandle, ParseError> {
    let mut cursor = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    let subject_count = subjects.len();
    let pattern_base = patterns.len();
    reserve_row(patterns, subject_count);
    let binding_base = bindings.len();
    let mut last_subject_start = binding_base;
    while !cursor.at_punctuation(PunctuationKind::RightParen) {
        let Some(subject) = subjects.next() else {
            return Err(cursor.error_here(format!(
                "pattern has more than the {subject_count} components its subjects require"
            )));
        };
        let (decomposition, tail) = parse_decomposition(syntax_trees, cursor, subject)?;
        if let Some(decomposition) = decomposition {
            let start = bindings.len();
            bindings.extend(BoundField::for_pattern(
                syntax_trees,
                decomposition.subject,
                &decomposition.pattern,
            ));
            let pattern = decomposition.into_pattern(syntax_trees, cursor, &bindings[start..])?;
            if bindings.len() > start {
                last_subject_start = start;
            }
            if !pattern.proof_selectors().is_empty() {
                return Err(cursor.error_here(
                    "outcome proof selectors are only allowed on a single exact result-case arm",
                ));
            }
            patterns.push(pattern);
            cursor = tail;
        } else {
            let (value, tail) = parse_component(syntax_trees, cursor, true)?;
            patterns.push(value_pattern(value));
            cursor = tail;
        }
        if !cursor.at_punctuation(PunctuationKind::Comma) {
            break;
        }
        cursor = cursor.take_punctuation(PunctuationKind::Comma, ",")?;
    }
    let cursor = cursor.take_punctuation(PunctuationKind::RightParen, ")")?;
    let count = patterns.len() - pattern_base;
    if count != subject_count {
        return Err(input.error_here(format!(
            "pattern arity {count} does not match subject arity {subject_count}"
        )));
    }

    // Each subject already checked its own run. The last run only needs
    // to look up earlier names, even when a wildcard follows it.
    let fields = &bindings[binding_base..];
    let prefix_count = last_subject_start - binding_base;
    if prefix_count != 0 {
        let mut binding_subjects = FlatBindingSubjectSet::new(prefix_count);
        for (index, field) in fields.iter().enumerate() {
            let name = field.name(syntax_trees);
            let existing = if index < prefix_count {
                binding_subjects.record(name, field.subject)
            } else {
                binding_subjects.lookup(name)
            };
            if existing.is_valid() && existing != field.subject {
                return Err(input.error_here(format!(
                    "tuple destructure binding `{name}` is introduced by more than one subject; rename one binding with `as`"
                )));
            }
        }
    }

    parse_row_guard(syntax_trees, cursor, fields)
}

const INLINE_BINDING_CAPACITY: usize = 8;

#[derive(Clone, Copy, Default)]
struct BindingSubjectSlot<'a> {
    name: &'a str,
    subject: ExpressionHandle, // Invalid handle marks an unoccupied slot.
}

enum FlatBindingSubjectSet<'a> {
    Inline([BindingSubjectSlot<'a>; INLINE_BINDING_CAPACITY]), // Linear scan for <= 8 bindings; zero heap allocation.
    Hashed(std::sync::Arc<[BindingSubjectSlot<'a>]>), // Open-addressed power-of-two table sized for <= 2/3 occupancy.
}

impl<'a> FlatBindingSubjectSet<'a> {
    fn new(binding_count: usize) -> Self {
        if binding_count <= INLINE_BINDING_CAPACITY {
            Self::Inline([BindingSubjectSlot::default(); INLINE_BINDING_CAPACITY])
        } else {
            // The row is already parsed. Reserve once for at most two-thirds occupancy.
            let capacity = (binding_count + binding_count.div_ceil(2)).next_power_of_two();
            Self::Hashed(std::sync::Arc::from(vec![
                BindingSubjectSlot::default();
                capacity
            ]))
        }
    }

    // 64-bit FNV-1a folded into the low bits so `& (slots.len() - 1)` mixes upper entropy.
    fn hash_name(name: &str) -> usize {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for &byte in name.as_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        (hash ^ (hash >> 32)) as usize
    }

    fn lookup(&self, name: &str) -> ExpressionHandle {
        self.probe(name).1
    }

    fn record(&mut self, name: &'a str, subject: ExpressionHandle) -> ExpressionHandle {
        debug_assert!(subject.is_valid());
        let (index, previous) = self.probe(name);
        if !previous.is_valid() {
            let slots = match self {
                Self::Inline(slots) => slots.as_mut_slice(),
                Self::Hashed(slots) => {
                    std::sync::Arc::get_mut(slots).expect("unique FlatBindingSubjectSet table")
                }
            };
            slots[index] = BindingSubjectSlot { name, subject };
        }
        previous
    }

    // A default subject marks a free slot. Only a read can miss when
    // every inline slot is occupied, in which case the index is one past it.
    fn probe(&self, name: &str) -> (usize, ExpressionHandle) {
        let (slots, start) = match self {
            Self::Inline(slots) => (slots.as_slice(), 0),
            Self::Hashed(slots) => {
                let start = Self::hash_name(name) & (slots.len() - 1);
                (slots.as_ref(), start)
            }
        };
        for index in (start..slots.len()).chain(0..start) {
            let slot = &slots[index];
            if !slot.subject.is_valid() || slot.name == name {
                return (index, slot.subject);
            }
        }
        (slots.len(), ExpressionHandle::invalid())
    }
}

fn parse_row_guard(
    syntax_trees: &mut SyntaxTrees,
    tail: Input<'_, '_>,
    bindings: &[BoundField],
) -> Result<ExpressionHandle, ParseError> {
    if tail.is_empty() {
        return Ok(ExpressionHandle::invalid());
    }
    if !tail.at_keyword(KeywordKind::If) {
        return Err(tail.error_here("expected `if` or `->` after this pattern"));
    }
    let input = tail.take_keyword(KeywordKind::If, "if")?;
    let (guard, rest) = parse_expression_handle_without_struct_literals(syntax_trees, input)?;
    if !rest.is_empty() {
        return Err(rest.error_here("expected the end of the row guard"));
    }
    Ok(rewrite_row_bindings(syntax_trees, guard, bindings))
}

fn value_pattern(value: ExpressionHandle) -> DispatchPattern {
    DispatchPattern {
        pattern: if value.is_valid() {
            MatchPattern::Value(value)
        } else {
            MatchPattern::Wildcard
        },
        capture: Default::default(),
    }
}

pub(crate) fn parse_dispatch_subjects(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'_, '_>,
) -> Result<HandleSpan<MatchSubjectCapture>, ParseError> {
    let require_end = |rest: Input<'_, '_>| {
        if rest.is_empty() {
            Ok(())
        } else {
            Err(rest.error_here("expected transition subject expression"))
        }
    };
    if !input.leading_paren_group_has_top_level_comma() {
        let (subject, rest) = parse_expression_handle_without_struct_literals(syntax_trees, input)?;
        require_end(rest)?;
        return Ok(syntax_trees
            .expressions
            .insert_transition_subjects([subject]));
    }
    let mut subjects = input
        .file
        .map(|file| file.transition_subjects.take())
        .unwrap_or_default();
    let rest = parse_component_list(syntax_trees, input, false, |subject| subjects.push(subject))?;
    require_end(rest)?;
    let captures = syntax_trees
        .expressions
        .insert_transition_subjects(subjects.drain(..));
    if let Some(file) = input.file {
        file.transition_subjects.set(subjects);
    }
    Ok(captures)
}

fn parse_component_list<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    allow_wildcard: bool,
    mut accept: impl FnMut(ExpressionHandle),
) -> Result<Input<'tokens, 'source>, ParseError> {
    let mut input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    while !input.at_punctuation(PunctuationKind::RightParen) {
        let (value, rest) = parse_component(syntax_trees, input, allow_wildcard)?;
        accept(value);
        input = rest;
        if !input.at_punctuation(PunctuationKind::Comma) {
            break;
        }
        input = input.take_punctuation(PunctuationKind::Comma, ",")?;
    }
    input.take_punctuation(PunctuationKind::RightParen, ")")
}

fn parse_component<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    allow_wildcard: bool,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    if allow_wildcard && input.at_contextual("_") {
        return Ok((ExpressionHandle::invalid(), input.take_contextual("_")?));
    }
    parse_expression_handle_without_struct_literals(syntax_trees, input)
}

#[inline]
fn next_semantic_code(codes: &[u8], index: &mut usize) -> Option<u8> {
    while *index < codes.len() {
        let code = codes[*index];
        *index += 1;
        if !CompactTokenKind(code).is_trivia() {
            return Some(code);
        }
    }
    None
}

#[inline]
fn path_head_may_start_decomposition(input: Input<'_, '_>) -> bool {
    const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
    const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
    const LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Less);
    const PIPE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Pipe);

    let codes = input.compact_kinds();
    let mut index = 0usize;
    let Some(first) = next_semantic_code(codes, &mut index) else {
        return false;
    };
    if first == PIPE {
        let _alias = next_semantic_code(codes, &mut index);
        if next_semantic_code(codes, &mut index) != Some(PIPE)
            || next_semantic_code(codes, &mut index) != Some(COLON_COLON)
        {
            return false;
        }
        let Some(seg) = next_semantic_code(codes, &mut index) else {
            return false;
        };
        if !CompactTokenKind(seg).is_identifier_for_parser() {
            return false;
        }
    } else if !CompactTokenKind(first).is_identifier_for_parser() {
        return false;
    }
    while let Some(sep) = next_semantic_code(codes, &mut index) {
        if sep == LEFT_BRACE {
            return true;
        }
        if sep != COLON_COLON {
            return false;
        }
        let Some(next) = next_semantic_code(codes, &mut index) else {
            return false;
        };
        if next == LESS {
            return true;
        }
        if !CompactTokenKind(next).is_identifier_for_parser() {
            return false;
        }
    }
    false
}

fn parse_decomposition<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    pattern_input: Input<'tokens, 'source>,
    subject: Handle<MatchSubjectCapture>,
) -> ParseResult<'tokens, 'source, Option<Decomposition>> {
    const COLON_COLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
    const LEFT_BRACE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
    const LEFT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LeftParen);
    const RIGHT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
    const COMMA: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Comma);
    const IF: u8 = CompactTokenKind::encode_keyword(KeywordKind::If);
    const PIPE: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Pipe);

    let Some(first_code) = pattern_input.first_compact_kind() else {
        return Ok((None, pattern_input));
    };
    if first_code.0 == LEFT_PAREN
        && crate::patterns::positional::starts_positional_arm(pattern_input)
    {
        // A positional pattern has no head: its subject's record gives each
        // place its field once the subject is typed.
        let (written, pattern_rest) =
            crate::patterns::positional::parse_positional_pattern(syntax_trees, pattern_input)?;
        let pattern = TableDestructurePattern {
            fields: written.rows,
            has_rest: written.has_rest,
            ..Default::default()
        };
        return Ok((
            Some(Decomposition::capture(syntax_trees, subject, pattern)),
            pattern_rest,
        ));
    }

    let is_name_like = first_code.is_identifier_for_parser();
    if !is_name_like && first_code.0 != PIPE {
        return Ok((None, pattern_input));
    }

    let head_bytes = if first_code.0 == CompactTokenKind::IDENTIFIER {
        let bytes = pattern_input.first_spelling_bytes();
        if bytes == Some(b"_") {
            return Ok((None, pattern_input));
        }
        bytes
    } else {
        None
    };

    let single_code_next = if is_name_like {
        pattern_input
            .restarted_after_first()
            .first_compact_kind()
            .map(|kind| kind.0)
    } else {
        Some(COLON_COLON)
    };
    let (path, application_type, after_path) =
        if is_name_like && single_code_next != Some(COLON_COLON) {
            let is_bare_binding = first_code.0 == CompactTokenKind::IDENTIFIER
                && matches!(single_code_next, None | Some(IF | COMMA | RIGHT_PAREN))
                && !matches!(head_bytes, Some(b"true" | b"false"));
            if !is_bare_binding && single_code_next != Some(LEFT_BRACE) {
                return Ok((None, pattern_input));
            }
            let (first, rest) = pattern_input.take_identifier()?;
            let span = first.source_span();
            let member = syntax_trees
                .expressions
                .append_identifier_path_member(first);
            let members = HandleSpan::from_parts(member, 1);
            if is_bare_binding {
                let name = crate::expressions::primary::spanned(
                    syntax_trees,
                    ExpressionNode::Name {
                        members,
                        application: None,
                    },
                    span,
                );
                let pattern = TableDestructurePattern {
                    subject_binding: name,
                    has_rest: true,
                    ..Default::default()
                };
                return Ok((
                    Some(Decomposition::capture(syntax_trees, subject, pattern)),
                    rest,
                ));
            }
            (members, Default::default(), rest)
        } else if !path_head_may_start_decomposition(pattern_input) {
            return Ok((None, pattern_input));
        } else {
            let checkpoint = syntax_trees.append_checkpoint();
            if pattern_input.after_uninvoked_application().is_some()
                && let Some((path, rest)) = crate::expressions::primary::try_uninvoked_application(
                    syntax_trees,
                    pattern_input,
                    Some(PunctuationKind::LeftBrace),
                )
            {
                let (members, carrier) =
                    crate::patterns::bindings::retain_applied_head(syntax_trees, path);
                (members, carrier, rest)
            } else {
                let (members, rest) = parse_path_handle_span(pattern_input, |member| {
                    syntax_trees
                        .expressions
                        .append_identifier_path_member(member)
                })?;
                if !rest.at_punctuation(PunctuationKind::LeftBrace) {
                    syntax_trees.rewind_appended(checkpoint);
                    return Ok((None, pattern_input));
                }
                (members, Default::default(), rest)
            }
        };

    let (parsed_fields, pattern_rest) =
        crate::patterns::fields::parse_destructure_fields(syntax_trees, after_path)?;
    let head = crate::expressions::primary::spanned(
        syntax_trees,
        ExpressionNode::Name {
            members: path,
            application: None,
        },
        pattern_input.source_span_until(after_path),
    );
    let pattern = TableDestructurePattern {
        application_type,
        head,
        fields: parsed_fields.fields,
        has_rest: parsed_fields.has_rest,
        proof_selectors: parsed_fields.proof_selectors,
        ..Default::default()
    };
    Ok((
        Some(Decomposition::capture(syntax_trees, subject, pattern)),
        pattern_rest,
    ))
}

#[cfg(test)]
mod tests {
    use super::{ExpressionHandle, FlatBindingSubjectSet, INLINE_BINDING_CAPACITY};

    fn subject(index: usize) -> ExpressionHandle {
        ExpressionHandle::from_parts(3, index as u32 + 1)
    }

    #[test]
    fn inline_bindings_keep_the_first_subject_even_when_full() {
        let names = [
            "packet_count",
            "packet_limit",
            "packet",
            "left",
            "right",
            "top",
            "bottom",
            "center",
        ];
        assert_eq!(names.len(), INLINE_BINDING_CAPACITY);
        let mut subjects = FlatBindingSubjectSet::new(names.len());
        assert!(matches!(subjects, FlatBindingSubjectSet::Inline(_)));
        for (index, name) in names.into_iter().enumerate() {
            assert!(!subjects.record(name, subject(index)).is_valid());
        }
        assert_eq!(subjects.record("packet_count", subject(2)), subject(0));
        assert_eq!(subjects.record("center", subject(0)), subject(7));
        assert!(!subjects.lookup("missing").is_valid());
        assert_eq!(subjects.lookup("packet_count"), subject(0));
        assert_eq!(subjects.lookup("center"), subject(7));
    }

    #[test]
    fn nested_arm_checks_the_last_field_and_each_proof_alias_in_field_order() {
        crate::tests::parse_source(
            "machine inspect() { match packet { original -> match result { Outcome::Success { source, destination, sequence, priority, length, checksum, version, timestamp, payload; selected: original, checked: verified } if original -> verified, _ -> original } }; }",
        );
        for (source, name) in [
            (
                "machine inspect() { match packet { original -> match result { Outcome::Success { source, destination, sequence, priority, length, checksum, version, timestamp, payload as source; selected: original, checked: verified } if original -> verified, _ -> original } } }",
                "source",
            ),
            (
                "machine inspect() { match packet { original -> match result { Outcome::Success { source, destination, sequence, priority, length, checksum, version, timestamp, payload; selected: original, checked: payload } if original -> verified, _ -> original } } }",
                "payload",
            ),
            (
                "machine inspect() { match packet { original -> match result { Outcome::Success { source, destination, sequence, priority, length, checksum, version, timestamp, payload; selected: payload, checked: source } if original -> verified, _ -> original } } }",
                "source",
            ),
        ] {
            let error = crate::tests::parse_error(source);
            assert_eq!(
                error.message.as_ref(),
                format!("pattern binding `{name}` is introduced more than once in this arm")
            );
        }
    }

    #[test]
    fn tuple_conflicts_keep_subject_and_field_order() {
        crate::tests::parse_source(
            "machine choose() { transition (packet, metadata, flag) { (Packet { source, destination, sequence, priority, length, checksum, version, payload }, Metadata { timestamp, owner, label }, _) -> payload, _ -> 0 } }",
        );
        for (source, name) in [
            (
                "machine choose() { transition (packet, metadata, flag) { (Packet { source, destination, sequence, priority, length, checksum, version, payload }, Metadata { timestamp, payload, source }, _) -> 0 } }",
                "payload",
            ),
            (
                "machine choose() { transition (packet, metadata, route) { (Packet { source, payload }, Metadata { timestamp, payload }, Route { source }) -> 0 } }",
                "payload",
            ),
            (
                "machine choose() { transition (packet, metadata) { (Packet { source, destination, sequence, priority, length, checksum, version, payload, signature }, Metadata { timestamp, signature }) -> 0 } }",
                "signature",
            ),
        ] {
            let error = crate::tests::parse_error(source);
            assert_eq!(
                error.message.as_ref(),
                format!(
                    "tuple destructure binding `{name}` is introduced by more than one subject; rename one binding with `as`"
                )
            );
        }
    }

    #[test]
    fn distinct_bindings_can_probe_across_the_end_of_the_table() {
        let mut subjects = FlatBindingSubjectSet::new(INLINE_BINDING_CAPACITY + 1);
        let FlatBindingSubjectSet::Hashed(slots) = &subjects else {
            panic!("large rows require a lookup table");
        };
        let mask = slots.len() - 1;
        for (index, name) in ["field32", "field58", "field94"].into_iter().enumerate() {
            assert_eq!(FlatBindingSubjectSet::hash_name(name) & mask, mask);
            assert!(!subjects.record(name, subject(index)).is_valid());
        }
        assert_eq!(subjects.record("field94", subject(0)), subject(2));
        assert_eq!(subjects.record("field32", subject(1)), subject(0));
        assert!(!subjects.lookup("missing").is_valid());
        assert_eq!(subjects.lookup("field94"), subject(2));
        assert!(!subjects.record("missing", subject(3)).is_valid());
    }
}
