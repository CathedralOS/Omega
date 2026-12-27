// Parses contiguous statement sequences for machine entry bodies and `{ ... }` dispatch-arm block values.

use crate::statements::parse::parse_statement_handles;
use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode, TableBlockExpression};
use syntax_trees::statement::{
    StatementHandle, StatementNode, TransitionExit, TransitionGuardNode, TransitionTargetNode,
};
use tokens::PunctuationKind;

pub(crate) fn parse_statements<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    requires_result: bool,
) -> ParseResult<'tokens, 'source, HandleSpan<StatementHandle>> {
    let mut statements = arena::HandleSpan::empty();
    // When a body requires a result, an identifier immediately followed by `machine`
    // (e.g. `42 machine helper() {}` or `x machine helper() {}`) is a bare tail
    // value before a nested machine declaration, not a machine member header.
    while (requires_result && input.at_identifier_then_keyword(tokens::KeywordKind::Machine))
        || !crate::declarations::machine_bodies::starts_machine_member(input)
    {
        if input.at_punctuation(PunctuationKind::Arrow) {
            return Err(input.error_here(
                "machine entry bodies must use the `transition` keyword; bare `->` transitions are not supported",
            ));
        }
        let (parsed_statements, remaining_input) = parse_statement_handles(syntax_trees, input)?;
        let completes_body = syntax_trees
            .items
            .statements(parsed_statements)
            .last()
            .is_some_and(|statement| {
                matches!(
                    syntax_trees.statements.statement(*statement),
                    syntax_trees::statement::StatementNode::Dispatch(_)
                        | syntax_trees::statement::StatementNode::Transition(_)
                        | syntax_trees::statement::StatementNode::Expression(_)
                )
            })
            && crate::declarations::items::starts_machine_declaration(remaining_input);
        statements.extend_contiguous(parsed_statements);
        input = remaining_input;
        if completes_body {
            break;
        }
    }
    Ok((statements, input))
}

/// The block value of a dispatch arm, `{ let port: u32 = 1; port }`, from
/// its `{` through its `}`. Each statement uses the ordinary body grammar,
/// and an expression the `}` closes is the block's value, as it is a
/// machine body's. A block with no final expression has the Unit value.
///
/// A local match block may contain bindings, assignments, calls and crashes.
/// Its value rejoins the match. No arm can dispatch out of the machine.
/// Only a direct crash may form a nonempty braced transition exit.
pub(crate) fn parse_block_value<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ExpressionHandle> {
    let block_start_cursor = input;
    let block_start_depth = input.depth();
    let block_start_call_depth = input.call_depth();
    let mut input = input
        .take_punctuation(PunctuationKind::LeftBrace, "{")?
        .deepen()?
        .deepen_call()?;
    // `parse_statement_handles` appends into `items.statements`, so we record the
    // frontier here and drain those handles into the block's own table at `}`.
    let statement_handle_frontier = syntax_trees.items.statement_handle_frontier();
    let mut tail_expression = ExpressionHandle::invalid();
    while !input.at_punctuation(PunctuationKind::RightBrace) {
        let statement_start = input;
        if input
            .first_compact_kind()
            .is_some_and(|code| code.0 == tokens::CompactTokenKind::IDENTIFIER)
            && input.first_spelling_bytes() == Some(b"asm")
        {
            return Err(statement_start
                .error_here(syntax_trees::root_bindings::BLOCK_VALUE_STATEMENT_ERROR));
        }
        let (parsed_statements, remaining_input) = parse_statement_handles(syntax_trees, input)?;
        for &statement in syntax_trees.items.statements(parsed_statements) {
            match syntax_trees.statements.statement(statement) {
                // The ordinary grammar reads an expression the `}` closes as
                // a bare-value transition; inside a block it is the value.
                StatementNode::Transition(transition_handle)
                    if {
                        let transition = syntax_trees.statements.transition(*transition_handle);
                        remaining_input.at_punctuation(PunctuationKind::RightBrace)
                            && transition.patterns.is_empty()
                            && transition.guard == TransitionGuardNode::Always
                            && transition.exit == TransitionExit::Ordinary
                    } && let TransitionTargetNode::Value(value) =
                        syntax_trees.statements.transition_target(
                            syntax_trees
                                .statements
                                .transition(*transition_handle)
                                .target,
                        ) =>
                {
                    tail_expression = *value;
                }
                StatementNode::Transition(transition_handle)
                    if matches!(
                        syntax_trees.statements.transition(*transition_handle).exit,
                        TransitionExit::Crash(_)
                    ) => {}
                StatementNode::Dispatch(handle) => {
                    let issue = syntax_trees::dispatch::Violation {
                        rule: syntax_trees::dispatch::Rule::TransitionInMatch,
                        span: syntax_trees.statements.dispatch(*handle).source_span,
                    };
                    return Err(crate::ParseError::dispatch_issue(issue));
                }
                StatementNode::Transition(_)
                | StatementNode::Assembly(_)
                | StatementNode::AuthoredAssembly(_)
                | StatementNode::AssemblyFact(_)
                | StatementNode::RootBinding(_)
                | StatementNode::ProofOutputBindingStatement(_) => {
                    return Err(statement_start
                        .error_here(syntax_trees::root_bindings::BLOCK_VALUE_STATEMENT_ERROR));
                }
                StatementNode::Assignment(_)
                | StatementNode::Call(_)
                | StatementNode::Expression(_)
                | StatementNode::LocalData(_) => {}
            }
        }
        input = remaining_input;
    }
    let input = input
        .take_punctuation(PunctuationKind::RightBrace, "}")?
        .with_depth(block_start_depth)
        .with_call_depth(block_start_call_depth);
    let tables = &mut syntax_trees.tables;
    let finish_block_value = |pending: &[StatementHandle]| {
        // A bare value is one transition immediately before the closing brace.
        // Keep its expression as the tail so it runs only once.
        let count = pending.len() - usize::from(tail_expression.is_valid());
        let statements = if count == 0 {
            HandleSpan::empty()
        } else {
            tables
                .statements
                .insert_block_statements(pending[..count].iter().copied())
        };
        TableBlockExpression {
            statements,
            tail: tail_expression,
        }
    };
    let value = tables
        .items
        .drain_statement_handles_since(statement_handle_frontier, finish_block_value);
    let block = tables.expressions.insert(ExpressionNode::Block(value));
    syntax_trees
        .expressions
        .set_source_span(block, block_start_cursor.source_span_until(input));
    Ok((block, input))
}
