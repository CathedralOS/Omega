use crate::errors::parse_error::ParseError;
use crate::expressions::parse::parse_expression_handle_without_struct_literals;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use arena::Handle;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, MatchSubjectCapture,
    TableDestructurePattern,
};
use syntax_trees::statement::DispatchPattern;
use tokens::{KeywordKind, PunctuationKind};

use crate::patterns::bindings::{DestructureBinding, DestructureBindings, rewrite_row_bindings};

struct Decomposition {
    capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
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
    pub(crate) guard: Option<ExpressionHandle>,
    pub(crate) patterns: Box<[DispatchPattern]>,
    pub(crate) bindings: Vec<DestructureBindings>,
}

impl ParsedRow {
    pub(crate) fn guard(guard: Option<ExpressionHandle>) -> Self {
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
    subject: &[Handle<MatchSubjectCapture>],
) -> ParseResult<'tokens, 'source, ParsedRow> {
    let (pattern_input, rest) =
        input.split_at_top_level_punctuation(PunctuationKind::Arrow, "expected `->`")?;

    if let [subject] = subject
        && let (Some(decomposition), tail) =
            parse_decomposition(syntax_trees, pattern_input, *subject)?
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

    if subject.len() >= 2 && pattern_input.at_punctuation(PunctuationKind::LeftParen) {
        let condition = parse_tuple_pattern_arm(syntax_trees, pattern_input, subject)?;
        return Ok((condition, rest));
    }

    // Without a subject an arm is one guard, which may itself start with a
    // parenthesis, as in `(a + b) > a -> grow()`. Only a parenthesized list
    // with a top-level comma is read as a tuple pattern, which is refused
    // below with its own message.
    if subject.is_empty() {
        if !pattern_input.leading_paren_group_has_top_level_comma() {
            let (guard, pattern_rest) =
                parse_component::<Option<ExpressionHandle>>(syntax_trees, pattern_input, true)?;
            if !pattern_rest.is_empty() {
                return Err(pattern_rest.error_here("expected transition pattern"));
            }
            return Ok((ParsedRow::guard(guard), rest));
        }
        let (patterns, pattern_rest) = parse_components(syntax_trees, pattern_input, true)?;
        if !pattern_rest.is_empty() {
            return Err(pattern_rest.error_here("expected transition pattern"));
        }
        if patterns.len() == 1 {
            let guard = patterns.into_iter().next().flatten();
            return Ok((ParsedRow::guard(guard), rest));
        }
        return Err(input.error_here("anonymous transition blocks do not support tuple patterns"));
    }

    if subject.len() == 1 && !pattern_input.at_punctuation(PunctuationKind::LeftParen) {
        let (pattern, pattern_rest) =
            parse_component::<Option<ExpressionHandle>>(syntax_trees, pattern_input, true)?;
        let guard = parse_row_guard(syntax_trees, pattern_rest, &[])?;
        if pattern.is_none() {
            return Ok((ParsedRow::guard(guard), rest));
        }
        return Ok((
            ParsedRow {
                guard,
                patterns: Box::new([value_pattern(pattern)]),
                bindings: Vec::new(),
            },
            rest,
        ));
    }

    let (patterns, pattern_rest) =
        parse_components::<Option<ExpressionHandle>>(syntax_trees, pattern_input, true)?;
    let guard = parse_row_guard(syntax_trees, pattern_rest, &[])?;
    if patterns.len() == 1 && patterns[0].is_none() {
        return Ok((ParsedRow::guard(guard), rest));
    }

    if subject.len() != patterns.len() {
        return Err(input.error_here(format!(
            "pattern arity {} does not match subject arity {}",
            patterns.len(),
            subject.len()
        )));
    }

    Ok((
        ParsedRow {
            guard,
            patterns: patterns.into_iter().map(value_pattern).collect(),
            bindings: Vec::new(),
        },
        rest,
    ))
}

fn parse_tuple_pattern_arm<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    subjects: &[Handle<MatchSubjectCapture>],
) -> Result<ParsedRow, ParseError> {
    let mut cursor = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    let mut patterns = Vec::with_capacity(subjects.len());
    let mut all_bindings = Vec::new();
    while !cursor.at_punctuation(PunctuationKind::RightParen) {
        let Some(&subject) = subjects.get(patterns.len()) else {
            return Err(cursor.error_here(format!(
                "pattern has more than the {} components its subjects require",
                subjects.len()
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
    if patterns.len() != subjects.len() {
        return Err(input.error_here(format!(
            "pattern arity {} does not match subject arity {}",
            patterns.len(),
            subjects.len()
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
) -> Result<Option<ExpressionHandle>, ParseError> {
    if tail.is_empty() {
        return Ok(None);
    }
    if !tail.at_keyword(KeywordKind::If) {
        return Err(tail.error_here("expected `if` or `->` after this pattern"));
    }
    let input = tail.take_keyword(KeywordKind::If, "if")?;
    let (guard, rest) = parse_expression_handle_without_struct_literals(syntax_trees, input)?;
    if !rest.is_empty() {
        return Err(rest.error_here("expected the end of the row guard"));
    }
    Ok(Some(rewrite_row_bindings(syntax_trees, guard, bindings)))
}

fn value_pattern(value: Option<ExpressionHandle>) -> DispatchPattern {
    DispatchPattern {
        pattern: value.map_or(MatchPattern::Wildcard, MatchPattern::Value),
        capture: Default::default(),
    }
}

pub(crate) fn parse_dispatch_subjects<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Vec<ExpressionHandle>> {
    parse_components(syntax_trees, input, false)
}

fn parse_components<'tokens, 'source, T>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    allow_wildcard: bool,
) -> ParseResult<'tokens, 'source, Vec<T>>
where
    T: FromDispatchComponent,
{
    let parenthesized = if allow_wildcard {
        input.at_punctuation(PunctuationKind::LeftParen)
    } else {
        input.leading_paren_group_has_top_level_comma()
    };
    if parenthesized {
        let input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
        let (values, input) =
            parse_components_after_open_paren(syntax_trees, input, allow_wildcard)?;
        let input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
        Ok((values, input))
    } else {
        let (value, input) = parse_component(syntax_trees, input, allow_wildcard)?;
        Ok((vec![value], input))
    }
}

fn parse_components_after_open_paren<'tokens, 'source, T>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    allow_wildcard: bool,
) -> ParseResult<'tokens, 'source, Vec<T>>
where
    T: FromDispatchComponent,
{
    let mut values = Vec::new();
    while !input.at_punctuation(PunctuationKind::RightParen) {
        let (value, rest) = parse_component(syntax_trees, input, allow_wildcard)?;
        values.push(value);
        input = rest;
        if input.at_punctuation(PunctuationKind::Comma) {
            input = input.take_punctuation(PunctuationKind::Comma, ",")?;
        } else {
            break;
        }
    }
    Ok((values, input))
}

fn parse_component<'tokens, 'source, T>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    allow_wildcard: bool,
) -> ParseResult<'tokens, 'source, T>
where
    T: FromDispatchComponent,
{
    if allow_wildcard && input.at_contextual("_") {
        let input = input.take_contextual("_")?;
        return Ok((T::from_wildcard(), input));
    }

    let (expression, input) = parse_expression_handle_without_struct_literals(syntax_trees, input)?;
    Ok((T::from_expression(expression), input))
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

trait FromDispatchComponent {
    fn from_expression(expression: ExpressionHandle) -> Self;
    fn from_wildcard() -> Self;
}

impl FromDispatchComponent for ExpressionHandle {
    fn from_expression(expression: ExpressionHandle) -> Self {
        expression
    }

    fn from_wildcard() -> Self {
        ExpressionHandle::invalid()
    }
}

impl FromDispatchComponent for Option<ExpressionHandle> {
    fn from_expression(expression: ExpressionHandle) -> Self {
        Some(expression)
    }

    fn from_wildcard() -> Self {
        None
    }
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
