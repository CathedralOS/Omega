use crate::errors::parse_error::ParseError;
use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, MatchPattern};
use syntax_trees::statement::{
    DispatchArm, StatementHandle, StatementNode, TableDispatch, TransitionGuardNode,
    TransitionTargetNode,
};
use tokens::{KeywordKind, PunctuationKind};

use crate::patterns::rows::{parse_dispatch_row, parse_dispatch_subjects};
use crate::transitions::targets::parse_transition_block_target_with_bindings;

pub(crate) fn parse_transition_block_handles<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<StatementHandle>> {
    let transition_start_cursor = input;
    let input = input.take_keyword(KeywordKind::Transition, "transition")?;
    let (subjects, after_subjects) = if input.at_punctuation(PunctuationKind::LeftBrace) {
        (Vec::new(), input)
    } else {
        let (expressions, rest) = parse_expression_list_until_punctuation(
            syntax_trees,
            input,
            PunctuationKind::LeftBrace,
        )?;
        (expressions, rest)
    };

    const INLINE_CAPTURE_CAPACITY: usize = 4;
    type SubjectCapture = arena::Handle<syntax_trees::expression::MatchSubjectCapture>;
    let subjects_span = (!subjects.is_empty()).then(|| input.source_span_until(after_subjects));
    let mut inline_captures = [SubjectCapture::invalid(); INLINE_CAPTURE_CAPACITY];
    let mut overflow_captures: Vec<SubjectCapture> = Vec::new();
    let captures: &[SubjectCapture] = if subjects.len() <= INLINE_CAPTURE_CAPACITY {
        for (slot_index, &subject) in subjects.iter().enumerate() {
            inline_captures[slot_index] =
                syntax_trees.expressions.insert_transition_subject(subject);
        }
        &inline_captures[..subjects.len()]
    } else {
        overflow_captures.reserve(subjects.len());
        for &subject in &subjects {
            overflow_captures.push(syntax_trees.expressions.insert_transition_subject(subject));
        }
        &overflow_captures
    };
    let mut input = after_subjects.take_punctuation(PunctuationKind::LeftBrace, "{")?;
    let mut arms = Vec::new();
    while !input.at_punctuation(PunctuationKind::RightBrace) {
        let (mut condition, rest) = parse_dispatch_row(syntax_trees, input, captures)?;
        let source_span = rest
            .first_source_span()
            .expect("recognized transition arrow has a source token");
        input = rest.take_punctuation(PunctuationKind::Arrow, "->")?;

        let (target, rest) = if input.at_punctuation(PunctuationKind::LeftBrace) {
            let after_open = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
            if after_open.at_punctuation(PunctuationKind::RightBrace) {
                let rest = after_open.take_punctuation(PunctuationKind::RightBrace, "}")?;
                (
                    syntax_trees
                        .statements
                        .insert_transition_target(TransitionTargetNode::Terminal),
                    rest,
                )
            } else {
                // A block arm runs its statements, then completes the machine
                // with its final value or terminal call, as `{}` completes it
                // with Unit.
                let (block, rest) =
                    crate::statements::sequence::parse_block_value(syntax_trees, input)?;
                let block = if condition.bindings.is_empty() {
                    block
                } else {
                    crate::patterns::bindings::rewrite_row_bindings(
                        syntax_trees,
                        block,
                        &condition.bindings,
                    )
                };
                (
                    syntax_trees
                        .statements
                        .insert_transition_target(TransitionTargetNode::Value(block)),
                    rest,
                )
            }
        } else {
            parse_transition_block_target_with_bindings(syntax_trees, input, &condition.bindings)?
        };
        input = rest.after_dispatch_arm()?;

        // Single-case transitions retain their guard on the case selector.
        // Tuple transitions evaluate the row guard after all component tests.
        let guard = if !condition.guard.is_valid() {
            TransitionGuardNode::Always
        } else if let [slot] = &mut *condition.patterns
            && let MatchPattern::Destructure(pattern) = &mut slot.pattern
        {
            pattern.guard = condition.guard;
            TransitionGuardNode::Always
        } else {
            TransitionGuardNode::When(condition.guard)
        };
        arms.push(DispatchArm {
            patterns: condition.patterns,
            guard,
            target,
            source_span,
        });
    }
    if arms.is_empty() {
        return Err(input.error_here(
            "a transition block must carry at least one arm; an empty dispatch can never proceed",
        ));
    }
    let input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
    let subjects = if subjects.is_empty() {
        HandleSpan::empty()
    } else {
        syntax_trees.statements.insert_expression_handles(subjects)
    };
    let dispatch = syntax_trees.statements.insert_dispatch(TableDispatch {
        subjects,
        subjects_span,
        arms: arms.into_boxed_slice(),
        source_span: transition_start_cursor.source_span_until(input),
    });
    let statement = syntax_trees
        .statements
        .insert(StatementNode::Dispatch(dispatch));
    Ok((
        HandleSpan::from_parts(syntax_trees.items.append_statement_handle(statement), 1),
        input,
    ))
}

fn parse_expression_list_until_punctuation<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    delimiter: PunctuationKind,
) -> Result<(Vec<ExpressionHandle>, Input<'tokens, 'source>), ParseError> {
    let (expression_input, rest) =
        input.split_at_top_level_punctuation(delimiter, "expected transition block delimiter")?;
    let (expressions, rest_after_expression) =
        parse_dispatch_subjects(syntax_trees, expression_input)?;

    if !rest_after_expression.is_empty() {
        return Err(rest_after_expression.error_here("expected transition subject expression"));
    }

    Ok((expressions, rest))
}
