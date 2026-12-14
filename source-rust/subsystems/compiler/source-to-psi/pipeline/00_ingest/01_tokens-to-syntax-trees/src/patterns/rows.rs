use crate::errors::parse_error::ParseError;
use crate::expressions::parse::parse_expression_handle_without_struct_literals;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use arena::{Handle, HandleSpan};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, MatchPattern, MatchSubjectCapture, TableDestructurePattern,
};
use syntax_trees::statement::DispatchPattern;
use tokens::{KeywordKind, PunctuationKind};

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
                let mut names = FlatBindingSubjectSet::new(fields.len());
                for field in fields {
                    let name = field.name(trees);
                    if names.record(name, field.subject).is_valid()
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

pub(crate) struct ParsedRow {
    pub(crate) guard: ExpressionHandle,
    pub(crate) bindings: Vec<BoundField>,
}

impl ParsedRow {
    pub(crate) fn guard(guard: ExpressionHandle) -> Self {
        Self {
            guard,
            bindings: Vec::new(),
        }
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

// Append only this row's components. Matches reuse the buffer across arms
// and transitions take ownership of the row, including its captures.
pub(crate) fn parse_dispatch_row<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mut subjects: impl ExactSizeIterator<Item = Handle<MatchSubjectCapture>>,
    patterns: &mut Vec<DispatchPattern>,
) -> ParseResult<'tokens, 'source, ParsedRow> {
    let (pattern_input, rest) =
        input.split_at_top_level_punctuation(PunctuationKind::Arrow, "expected `->`")?;

    let subject_count = subjects.len();
    if subject_count == 1
        && let Some(subject) = subjects.next()
        && let (Some(decomposition), tail) =
            parse_decomposition(syntax_trees, pattern_input, subject)?
    {
        let bindings =
            BoundField::for_pattern(syntax_trees, decomposition.subject, &decomposition.pattern)
                .collect::<Vec<_>>();
        let guard = parse_row_guard(syntax_trees, tail, &bindings)?;
        let pattern = decomposition.into_pattern(syntax_trees, pattern_input, &bindings)?;
        reserve_row(patterns, 1);
        patterns.push(pattern);
        return Ok((ParsedRow { guard, bindings }, rest));
    }

    if subject_count >= 2 && pattern_input.at_punctuation(PunctuationKind::LeftParen) {
        let condition = parse_tuple_pattern_arm(syntax_trees, pattern_input, subjects, patterns)?;
        return Ok((condition, rest));
    }

    // Tuple patterns were handled above. The remaining rows can keep only
    // one component. Parse the entire list to preserve syntax and arity errors.
    // A subjectless guard such as (a + b) > a is one ordinary expression.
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
        return Ok((ParsedRow::guard(component), rest));
    }

    let guard = parse_row_guard(syntax_trees, pattern_rest, &[])?;
    if count == 1 && !component.is_valid() {
        return Ok((ParsedRow::guard(guard), rest));
    }
    if count != subject_count {
        return Err(input.error_here(format!(
            "pattern arity {count} does not match subject arity {subject_count}"
        )));
    }

    reserve_row(patterns, 1);
    patterns.push(value_pattern(component));
    Ok((
        ParsedRow {
            guard,
            bindings: Vec::new(),
        },
        rest,
    ))
}

fn parse_tuple_pattern_arm<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mut subjects: impl ExactSizeIterator<Item = Handle<MatchSubjectCapture>>,
    patterns: &mut Vec<DispatchPattern>,
) -> Result<ParsedRow, ParseError> {
    let mut cursor = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    let subject_count = subjects.len();
    let pattern_base = patterns.len();
    reserve_row(patterns, subject_count);
    let mut all_bindings = Vec::new();
    while !cursor.at_punctuation(PunctuationKind::RightParen) {
        let Some(subject) = subjects.next() else {
            return Err(cursor.error_here(format!(
                "pattern has more than the {subject_count} components its subjects require"
            )));
        };
        let (decomposition, tail) = parse_decomposition(syntax_trees, cursor, subject)?;
        if let Some(decomposition) = decomposition {
            let start = all_bindings.len();
            all_bindings.extend(BoundField::for_pattern(
                syntax_trees,
                decomposition.subject,
                &decomposition.pattern,
            ));
            let pattern =
                decomposition.into_pattern(syntax_trees, cursor, &all_bindings[start..])?;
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

    // Each subject appended its bindings as one run.
    if let [first, .., last] = all_bindings.as_slice()
        && first.subject != last.subject
    {
        let mut binding_subjects = FlatBindingSubjectSet::new(all_bindings.len());
        for field in &all_bindings {
            let name = field.name(syntax_trees);
            let existing = binding_subjects.record(name, field.subject);
            if existing.is_valid() && existing != field.subject {
                return Err(input.error_here(format!(
                    "tuple destructure binding `{name}` is introduced by more than one subject; rename one binding with `as`"
                )));
            }
        }
    }

    Ok(ParsedRow {
        guard: parse_row_guard(syntax_trees, cursor, &all_bindings)?,
        bindings: all_bindings,
    })
}

const INLINE_BINDING_CAPACITY: usize = 8;

type BindingSubjectSlot<'a> = Option<(&'a str, ExpressionHandle)>;

enum FlatBindingSubjectSet<'a> {
    Inline([BindingSubjectSlot<'a>; INLINE_BINDING_CAPACITY]),
    Hashed(Box<[BindingSubjectSlot<'a>]>),
}

impl<'a> FlatBindingSubjectSet<'a> {
    fn new(binding_count: usize) -> Self {
        if binding_count <= INLINE_BINDING_CAPACITY {
            Self::Inline([None; INLINE_BINDING_CAPACITY])
        } else {
            // The row is already parsed. Reserve once for at most two-thirds occupancy.
            let capacity = (binding_count + binding_count.div_ceil(2)).next_power_of_two();
            Self::Hashed(vec![None; capacity].into_boxed_slice())
        }
    }

    fn hash_name(name: &str) -> usize {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for &byte in name.as_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        (hash ^ (hash >> 32)) as usize
    }

    fn record(&mut self, name: &'a str, subject: ExpressionHandle) -> ExpressionHandle {
        let (slots, start) = match self {
            Self::Inline(slots) => (slots.as_mut_slice(), 0),
            Self::Hashed(slots) => {
                let start = Self::hash_name(name) & (slots.len() - 1);
                (slots.as_mut(), start)
            }
        };
        let (before, after) = slots.split_at_mut(start);
        for slot in after.iter_mut().chain(before) {
            match slot {
                Some((existing, previous)) if *existing == name => return *previous,
                Some(_) => {}
                None => {
                    *slot = Some((name, subject));
                    return ExpressionHandle::invalid();
                }
            }
        }
        unreachable!("the row's field count bounds the number of distinct bindings")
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

fn parse_decomposition<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    pattern_input: Input<'tokens, 'source>,
    subject: Handle<MatchSubjectCapture>,
) -> ParseResult<'tokens, 'source, Option<Decomposition>> {
    if crate::patterns::positional::starts_positional_arm(pattern_input) {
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

    let head_word = pattern_input.current_word_spelling();
    if !pattern_input.at_path_head() || head_word == Some("_") {
        return Ok((None, pattern_input));
    }

    // Leave file-qualified heads to the path parser so this probe never
    // constructs a qualified spelling or records a file use.
    let single_name = if pattern_input.at_name_like() {
        let (name, rest) = pattern_input.take_identifier()?;
        (!rest.at_punctuation(PunctuationKind::ColonColon)).then_some((name, rest))
    } else {
        None
    };
    let (path, application_type, after_path) = if let Some((first, rest)) = single_name {
        // The arm is already bounded by its arrow. Only an unqualified
        // identifier before a guard, component boundary or end binds.
        let bare_binding = pattern_input.at_identifier()
            && (rest.is_empty()
                || rest.at_keyword(KeywordKind::If)
                || rest.at_punctuation(PunctuationKind::Comma)
                || rest.at_punctuation(PunctuationKind::RightParen))
            && !matches!(head_word, Some("true" | "false"));
        if !bare_binding && !rest.at_punctuation(PunctuationKind::LeftBrace) {
            return Ok((None, pattern_input));
        }

        let span = first.source_span();
        let member = syntax_trees
            .expressions
            .append_identifier_path_member(first);
        let members = HandleSpan::from_parts(member, 1);
        if bare_binding {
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
        fields: syntax_trees
            .expressions
            .insert_match_fields(parsed_fields.fields),
        has_rest: parsed_fields.has_rest,
        proof_selectors: syntax_trees
            .statements
            .insert_outcome_proof_selectors(parsed_fields.proof_selectors),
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
            "nameX", "nameY", "name", "left", "right", "top", "bottom", "center",
        ];
        assert_eq!(names.len(), INLINE_BINDING_CAPACITY);
        let mut subjects = FlatBindingSubjectSet::new(names.len());
        assert!(matches!(subjects, FlatBindingSubjectSet::Inline(_)));
        for (index, name) in names.into_iter().enumerate() {
            assert!(!subjects.record(name, subject(index)).is_valid());
        }
        assert_eq!(subjects.record("nameX", subject(2)), subject(0));
        assert_eq!(subjects.record("center", subject(0)), subject(7));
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
    }
}
