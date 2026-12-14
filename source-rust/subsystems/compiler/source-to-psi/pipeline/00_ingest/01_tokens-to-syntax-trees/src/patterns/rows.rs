use crate::errors::parse_error::ParseError;
use crate::expressions::parse::parse_expression_handle_without_struct_literals;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use arena::{Handle, HandleSpan};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, MatchSubjectCapture,
    TableDestructurePattern,
};
use syntax_trees::statement::DispatchPattern;
use tokens::{KeywordKind, PunctuationKind};

use crate::patterns::bindings::{DestructureBinding, DestructureBindings, rewrite_row_bindings};

struct Decomposition {
    capture: Handle<MatchSubjectCapture>,
    pattern: TableDestructurePattern,
    bindings: DestructureBindings,
}

impl Decomposition {
    fn capture(
        trees: &mut SyntaxTrees,
        capture: Handle<MatchSubjectCapture>,
        pattern: TableDestructurePattern,
        fields: Vec<DestructureBinding>,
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
            bindings: DestructureBindings {
                subject: saved,
                fields,
            },
        }
    }

    fn into_parts(
        self,
        trees: &SyntaxTrees,
        input: Input<'_, '_>,
    ) -> Result<(DispatchPattern, DestructureBindings), ParseError> {
        let fields = &self.bindings.fields;
        if !fields.is_empty() {
            let selectors = trees
                .statements
                .outcome_proof_selectors(self.pattern.proof_selectors);
            if fields.len() > 1 || !selectors.is_empty() {
                let mut names = FlatBindingSubjectSet::new(fields.len());
                for field in fields {
                    let name = field.binding.as_str(trees);
                    if names.record(name, 0).is_some()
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
        Ok((
            DispatchPattern {
                capture: self.capture,
                pattern: MatchPattern::Destructure(self.pattern),
            },
            self.bindings,
        ))
    }
}

pub(crate) struct ParsedRow {
    pub(crate) guard: ExpressionHandle,
    pub(crate) patterns: Box<[DispatchPattern]>,
    pub(crate) bindings: Vec<DestructureBindings>,
}

impl ParsedRow {
    pub(crate) fn guard(guard: ExpressionHandle) -> Self {
        Self {
            guard,
            patterns: Box::default(),
            bindings: Vec::new(),
        }
    }
}

pub(crate) fn parse_dispatch_row<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mut subjects: impl ExactSizeIterator<Item = Handle<MatchSubjectCapture>>,
) -> ParseResult<'tokens, 'source, ParsedRow> {
    let (pattern_input, rest) =
        input.split_at_top_level_punctuation(PunctuationKind::Arrow, "expected `->`")?;

    let subject_count = subjects.len();
    if subject_count == 1
        && let Some(subject) = subjects.next()
        && let (Some(decomposition), tail) =
            parse_decomposition(syntax_trees, pattern_input, subject)?
    {
        let guard = parse_row_guard(
            syntax_trees,
            tail,
            std::slice::from_ref(&decomposition.bindings),
        )?;
        let (pattern, bindings) = decomposition.into_parts(syntax_trees, pattern_input)?;
        return Ok((
            ParsedRow {
                guard,
                patterns: Box::new([pattern]),
                bindings: vec![bindings],
            },
            rest,
        ));
    }

    if subject_count >= 2 && pattern_input.at_punctuation(PunctuationKind::LeftParen) {
        let condition = parse_tuple_pattern_arm(syntax_trees, pattern_input, subjects)?;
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

    Ok((
        ParsedRow {
            guard,
            patterns: Box::new([value_pattern(component)]),
            bindings: Vec::new(),
        },
        rest,
    ))
}

fn parse_tuple_pattern_arm<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    mut subjects: impl ExactSizeIterator<Item = Handle<MatchSubjectCapture>>,
) -> Result<ParsedRow, ParseError> {
    let mut cursor = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    let subject_count = subjects.len();
    let mut patterns = Vec::with_capacity(subject_count);
    let mut all_bindings = Vec::new();
    while !cursor.at_punctuation(PunctuationKind::RightParen) {
        let Some(subject) = subjects.next() else {
            return Err(cursor.error_here(format!(
                "pattern has more than the {subject_count} components its subjects require"
            )));
        };
        let (decomposition, tail) = parse_decomposition(syntax_trees, cursor, subject)?;
        if let Some(decomposition) = decomposition {
            let (pattern, bindings) = decomposition.into_parts(syntax_trees, cursor)?;
            if !pattern.proof_selectors().is_empty() {
                return Err(cursor.error_here(
                    "outcome proof selectors are only allowed on a single exact result-case arm",
                ));
            }
            patterns.push(pattern);
            all_bindings.push(bindings);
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
    if patterns.len() != subject_count {
        return Err(input.error_here(format!(
            "pattern arity {} does not match subject arity {subject_count}",
            patterns.len()
        )));
    }

    if all_bindings.len() > 1 {
        let binding_count = all_bindings.iter().map(|group| group.fields.len()).sum();
        let mut binding_subjects = FlatBindingSubjectSet::new(binding_count);
        for (subject_index, bindings) in all_bindings.iter().enumerate() {
            for field in &bindings.fields {
                let name = field.binding.as_str(syntax_trees);
                if let Some(existing_subject) = binding_subjects.record(name, subject_index)
                    && existing_subject != subject_index
                {
                    return Err(input.error_here(format!(
                        "tuple destructure binding `{name}` is introduced by more than one subject; rename one binding with `as`"
                    )));
                }
            }
        }
    }

    Ok(ParsedRow {
        guard: parse_row_guard(syntax_trees, cursor, &all_bindings)?,
        patterns: patterns.into_boxed_slice(),
        bindings: all_bindings,
    })
}

const INLINE_BINDING_CAPACITY: usize = 8;

type BindingSubjectSlot<'a> = Option<(&'a str, usize)>;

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

    fn record(&mut self, name: &'a str, subject_index: usize) -> Option<usize> {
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
                Some((existing, subject)) if *existing == name => return Some(*subject),
                Some(_) => {}
                None => {
                    *slot = Some((name, subject_index));
                    return None;
                }
            }
        }
        unreachable!("the row's field count bounds the number of distinct bindings")
    }
}

fn parse_row_guard(
    syntax_trees: &mut SyntaxTrees,
    tail: Input<'_, '_>,
    bindings: &[DestructureBindings],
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
    let positional = crate::patterns::positional::starts_positional_arm(pattern_input);
    if !positional && (!pattern_input.at_path_head() || pattern_input.at_contextual("_")) {
        return Ok((None, pattern_input));
    }
    if positional {
        // A positional pattern has no head: its subject's record gives each
        // place its field once the subject is typed.
        let (written, pattern_rest) =
            crate::patterns::positional::parse_positional_pattern(syntax_trees, pattern_input)?;
        let fields = syntax_trees
            .expressions
            .match_fields(written.rows)
            .iter()
            .filter_map(|row| match (&row.action, row.selector) {
                (
                    MatchFieldAction::Bind(binding),
                    language_core::PatternSelector::Position(position),
                ) => Some(DestructureBinding {
                    component: row.component,
                    binding: binding.clone(),
                    member: Some(row.member.clone()),
                    position: Some(position),
                    case_variant: None,
                }),
                _ => None,
            })
            .collect::<Vec<_>>();
        let pattern = TableDestructurePattern {
            fields: written.rows,
            has_rest: written.has_rest,
            ..Default::default()
        };
        return Ok((
            Some(Decomposition::capture(
                syntax_trees,
                subject,
                pattern,
                fields,
            )),
            pattern_rest,
        ));
    }

    let checkpoint = syntax_trees.append_checkpoint();
    let applied = crate::expressions::primary::try_uninvoked_application(
        syntax_trees,
        pattern_input,
        Some(PunctuationKind::LeftBrace),
    );
    let (path, application_type, after_path) = if let Some((path, rest)) = applied {
        let (members, carrier) = crate::patterns::bindings::retain_applied_head(syntax_trees, path);
        (members, carrier, rest)
    } else {
        let (members, rest) = parse_path_handle_span(pattern_input, |member| {
            syntax_trees
                .expressions
                .append_identifier_path_member(member)
        })?;
        (members, Default::default(), rest)
    };
    if path.count() == 1
        && (after_path.is_empty()
            || after_path.at_keyword(KeywordKind::If)
            || matches!(
                after_path.first_punctuation(),
                Some(PunctuationKind::Comma | PunctuationKind::RightParen)
            ))
        && pattern_input.at_identifier()
        && !matches!(
            pattern_input.current_word_spelling(),
            Some("_" | "true" | "false")
        )
    {
        let binding = syntax_trees.expressions.identifier_path_members(path)[0].clone();
        let name = syntax_trees.expressions.insert(ExpressionNode::Name {
            members: path,
            application: None,
        });
        syntax_trees
            .expressions
            .set_source_span(name, binding.source_span());
        let fields = vec![DestructureBinding {
            binding,
            member: None,
            position: None,
            component: Default::default(),
            case_variant: None,
        }];
        let pattern = TableDestructurePattern {
            subject_binding: name,
            has_rest: true,
            ..Default::default()
        };
        return Ok((
            Some(Decomposition::capture(
                syntax_trees,
                subject,
                pattern,
                fields,
            )),
            after_path,
        ));
    }
    if !after_path.at_punctuation(PunctuationKind::LeftBrace) {
        syntax_trees.rewind_appended(checkpoint);
        return Ok((None, pattern_input));
    }

    let (parsed_fields, pattern_rest) =
        crate::patterns::fields::parse_destructure_fields(syntax_trees, after_path)?;
    let fields = parsed_fields
        .fields
        .iter()
        .filter_map(|field| {
            let MatchFieldAction::Bind(binding) = &field.action else {
                return None;
            };
            Some(DestructureBinding {
                component: field.component,
                binding: binding.clone(),
                member: Some(field.member.clone()),
                position: None,
                case_variant: None,
            })
        })
        .collect();
    let head = syntax_trees.expressions.insert(ExpressionNode::Name {
        members: path,
        application: None,
    });
    syntax_trees
        .expressions
        .set_source_span(head, pattern_input.source_span_until(after_path));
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
        Some(Decomposition::capture(
            syntax_trees,
            subject,
            pattern,
            fields,
        )),
        pattern_rest,
    ))
}

#[cfg(test)]
mod tests {
    use super::{FlatBindingSubjectSet, INLINE_BINDING_CAPACITY};

    #[test]
    fn inline_bindings_keep_the_first_subject_even_when_full() {
        let names = [
            "nameX", "nameY", "name", "left", "right", "top", "bottom", "center",
        ];
        assert_eq!(names.len(), INLINE_BINDING_CAPACITY);
        let mut subjects = FlatBindingSubjectSet::new(names.len());
        assert!(matches!(subjects, FlatBindingSubjectSet::Inline(_)));
        for (index, name) in names.into_iter().enumerate() {
            assert_eq!(subjects.record(name, index), None);
        }
        assert_eq!(subjects.record("nameX", 2), Some(0));
        assert_eq!(subjects.record("center", 0), Some(7));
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
            assert_eq!(subjects.record(name, index), None);
        }
        assert_eq!(subjects.record("field94", 0), Some(2));
        assert_eq!(subjects.record("field32", 1), Some(0));
    }
}
