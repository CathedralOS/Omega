// Parses `transition` dispatch blocks, their subject tuples, arm patterns/guards, and terminal exits into a `TableDispatch` statement.

use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::MatchPattern;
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
    let outer_call_depth = input.call_depth();
    let input = input
        .take_keyword(KeywordKind::Transition, "transition")?
        .deepen_call()?;
    let (captures, after_subjects) = if input.at_punctuation(PunctuationKind::LeftBrace) {
        (HandleSpan::empty(), input)
    } else {
        let (subject_input, rest) = input.split_at_top_level_punctuation(
            PunctuationKind::LeftBrace,
            "expected transition block delimiter",
        )?;
        (parse_dispatch_subjects(syntax_trees, subject_input)?, rest)
    };
    let subjects_span = (!captures.is_empty()).then(|| input.source_span_until(after_subjects));
    let mut input = after_subjects.take_punctuation(PunctuationKind::LeftBrace, "{")?;
    let mut arms = Vec::new();
    let mut bindings = Vec::new();
    while !input.at_punctuation(PunctuationKind::RightBrace) {
        bindings.clear();
        let mut patterns = Vec::new();
        let (condition, rest) = parse_dispatch_row(
            syntax_trees,
            input,
            captures.handles(),
            &mut patterns,
            &mut bindings,
        )?;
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
                // The only nonempty braced exit is a standalone crash.
                // Preserve its normal block node for the lowering stages.
                if !after_open.at_contextual("crash") {
                    let issue = syntax_trees::dispatch::Violation {
                        rule: syntax_trees::dispatch::Rule::ArmBlock,
                        span: input.first_source_span().unwrap_or_default(),
                    };
                    return Err(crate::ParseError::dispatch_issue(issue));
                }
                let (block, rest) =
                    crate::statements::sequence::parse_block_value(syntax_trees, input)?;
                (
                    syntax_trees
                        .statements
                        .insert_transition_target(TransitionTargetNode::Value(block)),
                    rest,
                )
            }
        } else {
            parse_transition_block_target_with_bindings(syntax_trees, input, &bindings)?
        };
        input = rest.after_dispatch_arm()?;

        // Single-case transitions retain their guard on the case selector.
        // Tuple transitions evaluate the row guard after all component tests.
        let guard = if !condition.is_valid() {
            TransitionGuardNode::Always
        } else if let [slot] = patterns.as_mut_slice()
            && let MatchPattern::Destructure(pattern) = &mut slot.pattern
        {
            pattern.guard = condition;
            TransitionGuardNode::Always
        } else {
            TransitionGuardNode::When(condition)
        };
        arms.push(DispatchArm {
            patterns: patterns.into(),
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
    let input = input
        .take_punctuation(PunctuationKind::RightBrace, "}")?
        .with_call_depth(outer_call_depth);
    let subjects = if captures.is_empty() {
        HandleSpan::empty()
    } else {
        let tables = &mut syntax_trees.tables;
        tables
            .statements
            .insert_expression_handles(tables.expressions.transition_subject_values(captures))
    };
    let dispatch = syntax_trees.statements.insert_dispatch(TableDispatch {
        subjects,
        subjects_span,
        arms: arms.into(),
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
