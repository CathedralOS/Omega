use crate::errors::parse_error::ParseError;
use crate::expressions::parse::parse_expression_handle_without_struct_literals;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, TableDestructurePattern,
};
use syntax_trees::statement::{DispatchPattern, TransitionGuardNode};
use tokens::{KeywordKind, PunctuationKind};

pub(crate) use crate::patterns::bindings::{
    DestructureBinding, rewrite_destructure_guard_expression,
};

pub(crate) struct DestructureBindings {
    pub(crate) subject: ExpressionHandle,
    pub(crate) fields: Vec<DestructureBinding>,
}

struct Decomposition {
    capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
    pattern: TableDestructurePattern,
    bindings: DestructureBindings,
}

impl Decomposition {
    fn capture(
        trees: &mut SyntaxTrees,
        subject: ExpressionHandle,
        pattern: TableDestructurePattern,
        fields: Vec<DestructureBinding>,
    ) -> Self {
        let capture = trees.expressions.insert_transition_subject(subject);
        let saved = trees.expressions.insert(ExpressionNode::SavedSubject(
            syntax_trees::expression::TableSavedSubject {
                component: Default::default(),
                capture,
                pattern_head: pattern.head,
            },
        ));
        Self {
            capture,
            pattern,
            bindings: DestructureBindings {
                subject: saved,
                fields,
            },
        }
    }

    fn into_parts(self) -> (DispatchPattern, DestructureBindings) {
        (
            DispatchPattern {
                capture: self.capture,
                pattern: MatchPattern::Destructure(self.pattern),
            },
            self.bindings,
        )
    }
}

pub(crate) struct ArmCondition {
    pub(crate) guard: TransitionGuardNode,
    pub(crate) patterns: Box<[DispatchPattern]>,
    pub(crate) bindings: Vec<DestructureBindings>,
}

pub(crate) fn parse_transition_guard_node<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    subject: &[ExpressionHandle],
) -> ParseResult<'tokens, 'source, ArmCondition> {
    let (pattern_input, rest) =
        input.split_at_top_level_punctuation(PunctuationKind::Arrow, "expected `->`")?;

    if let [subject] = subject
        && let (Some(mut decomposition), tail) =
            parse_decomposition(syntax_trees, pattern_input, *subject)?
    {
        if let TransitionGuardNode::When(guard) = parse_row_guard(
            syntax_trees,
            tail,
            std::slice::from_ref(&decomposition.bindings),
        )? {
            decomposition.pattern.guard = guard;
        }
        let (pattern, bindings) = decomposition.into_parts();
        return Ok((
            ArmCondition {
                guard: TransitionGuardNode::Always,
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
    let (patterns, pattern_rest) =
        if subject.is_empty() && !pattern_input.leading_paren_group_has_top_level_comma() {
            let (pattern, rest) = parse_transition_match_component::<Option<ExpressionHandle>>(
                syntax_trees,
                pattern_input,
                true,
            )?;
            (vec![pattern], rest)
        } else {
            parse_transition_match_list(syntax_trees, pattern_input, true)?
        };
    if !pattern_rest.tokens.is_empty() {
        return Err(pattern_rest.error_here("expected transition pattern"));
    }

    if subject.is_empty() {
        if patterns.len() == 1 {
            let guard = match patterns.into_iter().next().flatten() {
                Some(expression) => TransitionGuardNode::When(expression),
                None => TransitionGuardNode::Always,
            };
            return Ok((
                ArmCondition {
                    guard,
                    patterns: Box::default(),
                    bindings: Vec::new(),
                },
                rest,
            ));
        }
        return Err(input.error_here("anonymous transition blocks do not support tuple patterns"));
    }

    if patterns.len() == 1 && patterns[0].is_none() {
        return Ok((
            ArmCondition {
                guard: TransitionGuardNode::Always,
                patterns: Box::default(),
                bindings: Vec::new(),
            },
            rest,
        ));
    }

    if subject.len() != patterns.len() {
        return Err(input.error_here(format!(
            "transition pattern arity {} does not match subject arity {}",
            patterns.len(),
            subject.len()
        )));
    }

    Ok((
        ArmCondition {
            guard: TransitionGuardNode::Always,
            patterns: patterns.into_iter().map(value_pattern).collect(),
            bindings: Vec::new(),
        },
        rest,
    ))
}

fn parse_tuple_pattern_arm<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    subjects: &[ExpressionHandle],
) -> Result<ArmCondition, ParseError> {
    let mut cursor = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    let mut patterns = Vec::with_capacity(subjects.len());
    let mut all_bindings = Vec::new();
    while !cursor.at_punctuation(PunctuationKind::RightParen) {
        let Some(&subject) = subjects.get(patterns.len()) else {
            return Err(cursor.error_here(format!(
                "transition pattern has more than the {} components its subjects require",
                subjects.len()
            )));
        };
        let (decomposition, tail) = parse_decomposition(syntax_trees, cursor, subject)?;
        if let Some(decomposition) = decomposition {
            let (pattern, bindings) = decomposition.into_parts();
            if !pattern.proof_selectors().is_empty() {
                return Err(cursor.error_here(
                    "outcome proof selectors are admitted only on a single exact result-case arm",
                ));
            }
            patterns.push(pattern);
            all_bindings.push(bindings);
            cursor = tail;
        } else {
            let (value, tail) = parse_transition_match_component(syntax_trees, cursor, true)?;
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
            "transition pattern arity {} does not match subject arity {}",
            patterns.len(),
            subjects.len()
        )));
    }

    let mut binding_subjects = std::collections::HashMap::new();
    for (subject, bindings) in all_bindings.iter().enumerate() {
        for field in &bindings.fields {
            let name = field.binding.as_str(syntax_trees);
            if binding_subjects
                .insert(name, subject)
                .is_some_and(|prior| prior != subject)
            {
                return Err(input.error_here(format!(
                    "tuple destructure binding `{name}` is introduced by more than one subject; rename one binding with `as`"
                )));
            }
        }
    }

    Ok(ArmCondition {
        guard: parse_row_guard(syntax_trees, cursor, &all_bindings)?,
        patterns: patterns.into_boxed_slice(),
        bindings: all_bindings,
    })
}

fn parse_row_guard(
    syntax_trees: &mut SyntaxTrees,
    tail: Input<'_, '_>,
    bindings: &[DestructureBindings],
) -> Result<TransitionGuardNode, ParseError> {
    if tail.tokens.is_empty() {
        return Ok(TransitionGuardNode::Always);
    }
    if !tail.at_keyword(KeywordKind::If) {
        return Err(tail.error_here("expected `if` or `->` after this pattern"));
    }
    let input = tail.take_keyword(KeywordKind::If, "if")?;
    let (guard, rest) = parse_expression_handle_without_struct_literals(syntax_trees, input)?;
    if !rest.tokens.is_empty() {
        return Err(rest.error_here("expected transition pattern guard"));
    }
    Ok(TransitionGuardNode::When(bindings.iter().fold(
        guard,
        |guard, binding| {
            rewrite_destructure_guard_expression(
                syntax_trees,
                guard,
                binding.subject,
                &binding.fields,
            )
        },
    )))
}

fn value_pattern(value: Option<ExpressionHandle>) -> DispatchPattern {
    DispatchPattern {
        pattern: value.map_or(MatchPattern::Wildcard, MatchPattern::Value),
        capture: Default::default(),
    }
}

pub(crate) fn parse_transition_expression_list<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Vec<ExpressionHandle>> {
    parse_transition_match_list(syntax_trees, input, false)
}

fn parse_transition_match_list<'tokens, 'source, T>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    allow_wildcard: bool,
) -> ParseResult<'tokens, 'source, Vec<T>>
where
    T: FromTransitionMatchComponent,
{
    if input.at_punctuation(PunctuationKind::LeftParen)
        && (allow_wildcard || input.leading_paren_group_has_top_level_comma())
    {
        let input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
        let (values, input) =
            parse_transition_match_list_after_open_paren(syntax_trees, input, allow_wildcard)?;
        let input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
        Ok((values, input))
    } else {
        let (value, input) = parse_transition_match_component(syntax_trees, input, allow_wildcard)?;
        Ok((vec![value], input))
    }
}

fn parse_transition_match_list_after_open_paren<'tokens, 'source, T>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    allow_wildcard: bool,
) -> ParseResult<'tokens, 'source, Vec<T>>
where
    T: FromTransitionMatchComponent,
{
    let mut values = Vec::new();
    while !input.at_punctuation(PunctuationKind::RightParen) {
        let (value, rest) = parse_transition_match_component(syntax_trees, input, allow_wildcard)?;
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

fn parse_transition_match_component<'tokens, 'source, T>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    allow_wildcard: bool,
) -> ParseResult<'tokens, 'source, T>
where
    T: FromTransitionMatchComponent,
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
    subject: ExpressionHandle,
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
        let fields = written
            .rows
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
            fields: syntax_trees.expressions.insert_match_fields(written.rows),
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
        && (after_path.tokens.is_empty()
            || after_path.at_keyword(KeywordKind::If)
            || after_path.at_punctuation(PunctuationKind::Comma)
            || after_path.at_punctuation(PunctuationKind::RightParen))
        && pattern_input
            .tokens
            .first()
            .is_some_and(|token| token.kind == tokens::TokenKind::Identifier)
        && !pattern_input.at_contextual("_")
        && !pattern_input.at_contextual("true")
        && !pattern_input.at_contextual("false")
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

trait FromTransitionMatchComponent {
    fn from_expression(expression: ExpressionHandle) -> Self;
    fn from_wildcard() -> Self;
}

impl FromTransitionMatchComponent for ExpressionHandle {
    fn from_expression(expression: ExpressionHandle) -> Self {
        expression
    }

    fn from_wildcard() -> Self {
        ExpressionHandle::invalid()
    }
}

impl FromTransitionMatchComponent for Option<ExpressionHandle> {
    fn from_expression(expression: ExpressionHandle) -> Self {
        Some(expression)
    }

    fn from_wildcard() -> Self {
        None
    }
}
